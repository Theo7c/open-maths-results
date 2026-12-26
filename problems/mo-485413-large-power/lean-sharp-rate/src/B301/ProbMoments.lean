/- B3-01 probability half: Parts 7 and 8 and the output statement -/
import B301.ProbGap

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Matrix MatrixOrder

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

/-! ## Part 7 (g). Permutation average and the 45-degree identity. ELEMENTARY ROUTE -/

/-- Relabelling columns preserves the law. -/
theorem measurePreserving_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun x : Cols d => x ∘ σ) (gaussCols d) (gaussCols d) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin d => E d)
    (fun _ => stdGaussian (E d)) σ.symm
  convert h using 1
  ext x j : 2
  obtain ⟨k, rfl⟩ := σ.symm.surjective j
  · rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  · rfl
  · rfl

/-- `s_ab = sgn(a - b)`. -/
def sg {d : ℕ} (a b : Fin d) : ℝ := if b < a then 1 else if a < b then -1 else 0

/-- Off-diagonal part of `W`. -/
def Uoff {d : ℕ} (x : Cols d) (a b : Fin d) : ℝ := if a = b then 0 else ⟪x a, x b⟫ / d

/-- `‖E‖_F²` in terms of `W`: `l₁(W) = lamMin/d`, `W⁻¹ = d R`. The deterministic half must prove
that this equals the squared Frobenius norm of its matrix `E`. -/
def etaSq {d : ℕ} (x : Cols d) : ℝ :=
  (lamMin x / d) ^ 2 * ∑ a, ∑ b, ∑ c, ∑ e,
    (d * invM x a b) * (sg b c * Uoff x b c) * (d * invM x c e) * (sg a e * Uoff x a e)

private theorem pm_sg_neg {d : ℕ} (a b : Fin d) : sg a b = -sg b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [sg, h, not_lt_of_gt h]
  · simp [sg]
  · simp [sg, h, not_lt_of_gt h]

private theorem pm_sg_sq {d : ℕ} {a b : Fin d} (h : a ≠ b) : sg a b * sg a b = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> norm_num [sg, h, not_lt_of_gt h]

private def pmSignSum {d : ℕ} (b c a e : Fin d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d), sg (σ b) (σ c) * sg (σ a) (σ e)

private theorem pm_sign_relabel {d : ℕ} (τ : Equiv.Perm (Fin d)) (b c a e : Fin d) :
    pmSignSum b c a e = pmSignSum (τ b) (τ c) (τ a) (τ e) := by
  unfold pmSignSum
  symm
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

private theorem pm_sign_reverse_left {d : ℕ} (b c a e : Fin d) :
    pmSignSum c b a e = -pmSignSum b c a e := by
  unfold pmSignSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [pm_sg_neg (σ c) (σ b), neg_mul]

private theorem pm_sign_reverse_right {d : ℕ} (b c a e : Fin d) :
    pmSignSum b c e a = -pmSignSum b c a e := by
  unfold pmSignSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [pm_sg_neg (σ e) (σ a), mul_neg]

private theorem pm_sign_same {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    pmSignSum a b a b = (Nat.factorial d : ℝ) := by
  unfold pmSignSum
  calc
    _ = ∑ _σ : Equiv.Perm (Fin d), (1 : ℝ) :=
      Finset.sum_congr rfl fun σ _ => pm_sg_sq (fun h => hab (σ.injective h))
    _ = _ := by simp [Fintype.card_perm]

private theorem pm_sign_three {d : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 * pmSignSum a b a c = (Nat.factorial d : ℝ) := by
  have hb : pmSignSum a b a c = pmSignSum b a b c := by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] using
      pm_sign_relabel (Equiv.swap a b) a b a c
  have hc : pmSignSum a b a c = pmSignSum c b c a := by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab.symm hbc] using
      pm_sign_relabel (Equiv.swap a c) a b a c
  have hsum : pmSignSum a b a c + pmSignSum b a b c + pmSignSum c b c a =
      (Nat.factorial d : ℝ) := by
    unfold pmSignSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _σ : Equiv.Perm (Fin d), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro σ _
        have hab' : σ a ≠ σ b := fun h => hab (σ.injective h)
        have hac' : σ a ≠ σ c := fun h => hac (σ.injective h)
        have hbc' : σ b ≠ σ c := fun h => hbc (σ.injective h)
        rcases lt_or_gt_of_ne hab' with h₁ | h₁ <;>
          rcases lt_or_gt_of_ne hac' with h₂ | h₂ <;>
          rcases lt_or_gt_of_ne hbc' with h₃ | h₃ <;>
          first
          | (exfalso; omega)
          | norm_num [sg, h₁, h₂, h₃,
              not_lt_of_gt h₁, not_lt_of_gt h₂, not_lt_of_gt h₃]
      _ = _ := by simp [Fintype.card_perm]
  linarith only [hb, hc, hsum]

/-- Sign average over all orders, [E] section E.1. Stated with counts, not probabilities. -/
theorem sum_perm_signs {d : ℕ} {a b c e : Fin d} (hbc : b ≠ c) (hae : a ≠ e) :
    3 * ∑ σ : Equiv.Perm (Fin d), sg (σ b) (σ c) * sg (σ a) (σ e)
      = (Nat.factorial d : ℝ) *
        ((if a = b then 1 else 0) + (if c = e then 1 else 0)
          - (if b = e then 1 else 0) - (if c = a then 1 else 0)
          + (if a = b ∧ c = e then 1 else 0) - (if b = e ∧ c = a then 1 else 0)) := by
  change 3 * pmSignSum b c a e = _
  by_cases hab : a = b
  · subst a
    by_cases hce : c = e
    · subst e
      rw [pm_sign_same hbc]
      simp [hbc, hbc.symm] <;> ring
    · simpa [hbc, hae, hbc.symm, hce] using pm_sign_three hbc hae hce
  by_cases hce : c = e
  · subst e
    rw [pm_sign_reverse_left c b a c, pm_sign_reverse_right c b c a, neg_neg]
    simpa [hab, hbc, hae, hae.symm] using pm_sign_three hbc.symm hae.symm (Ne.symm hab)
  by_cases hbe : b = e
  · subst e
    rw [pm_sign_reverse_right b c b a]
    by_cases hca : c = a
    · subst a
      rw [pm_sign_same hbc]
      simp [hab, hce] <;> ring
    · simp [hab, hce, hca]
      linarith only [pm_sign_three hbc (Ne.symm hab) hca]
  by_cases hca : c = a
  · subst a
    rw [pm_sign_reverse_left c b c e]
    simp [hab, hce, hbe]
    linarith only [pm_sign_three hbc.symm hce hbe]
  · have hrelabel := pm_sign_relabel (Equiv.swap b c) b c a e
    have hneg : pmSignSum b c a e = -pmSignSum b c a e := by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hca),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hbe) (Ne.symm hce)] at hrelabel
      have hrev := pm_sign_reverse_left c b a e
      linarith only [hrelabel, hrev]
    simp [hab, hce, hbe, hca]
    linarith only [hneg]

/-- Permuting the columns conjugates `R` and leaves `lamMin`, `Sig` unchanged. -/
theorem perm_equivariance {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Cols d) :
    (∀ a b, invM (x ∘ σ) a b = invM x (σ a) (σ b)) ∧ lamMin (x ∘ σ) = lamMin x ∧
      Sig (x ∘ σ) = Sig x := by
  have hGram : gramM (x ∘ σ) = (gramM x).submatrix σ σ := by
    ext i j
    rfl
  have hInv : invM (x ∘ σ) = (invM x).submatrix σ σ := by
    unfold invM
    rw [hGram, Matrix.inv_submatrix_equiv]
  let p : E d ≃ₗᵢ[ℝ] E d := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have hp (c : E d) (j : Fin d) : p c (σ j) = c j := by
    change c (σ.symm (σ j)) = c j
    rw [σ.symm_apply_apply]
  have hsum (c : E d) : (∑ j, c j • (x ∘ σ) j) = ∑ j, p c j • x j := by
    exact Fintype.sum_equiv σ _ _ (fun j => by simp only [Function.comp_apply, hp])
  have hSphere (c : E d) :
      p c ∈ Metric.sphere (0 : E d) 1 ↔ c ∈ Metric.sphere (0 : E d) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, p.norm_map]
  have hImage :
      (fun c : E d => ‖∑ j, c j • (x ∘ σ) j‖ ^ 2) '' Metric.sphere 0 1 =
      (fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1 := by
    ext t
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨p c, (hSphere c).2 hc, (congrArg (fun v : E d => ‖v‖ ^ 2) (hsum c)).symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨b, rfl⟩ := p.surjective c
      exact ⟨b, (hSphere b).1 hc, congrArg (fun v : E d => ‖v‖ ^ 2) (hsum b)⟩
  have hMin : lamMin (x ∘ σ) = lamMin x := by
    unfold lamMin
    rw [hImage]
  refine ⟨fun a b => congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A a b) hInv,
    hMin, ?_⟩
  unfold Sig
  rw [hMin, hInv]
  apply congrArg (lamMin x * ·)
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

private def pmSumFour {d : ℕ} (f : Fin d → Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, f a b c e

private theorem pm_sumFour_reindex {d : ℕ} (σ : Equiv.Perm (Fin d))
    (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    pmSumFour (fun a b c e => f (σ a) (σ b) (σ c) (σ e)) = pmSumFour f := by
  unfold pmSumFour
  exact Fintype.sum_equiv σ _ _ fun a =>
    Fintype.sum_equiv σ _ _ fun b =>
      Fintype.sum_equiv σ _ _ fun c =>
        Fintype.sum_equiv σ _ _ fun e => rfl

private theorem pm_sumFour_comm {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Fin d → Fin d → Fin d → Fin d → ℝ) :
    (∑ i, pmSumFour (f i)) = pmSumFour (fun a b c e => ∑ i, f i a b c e) := by
  unfold pmSumFour
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm

private def pmEtaWeight {d : ℕ} (x : Cols d) (a b c e : Fin d) : ℝ :=
  invM x a b * Uoff x b c * invM x c e * Uoff x a e

private def pmEtaCoef {d : ℕ} (a b c e : Fin d) : ℝ :=
  (if a = b then 1 else 0) + (if c = e then 1 else 0)
    - (if b = e then 1 else 0) - (if c = a then 1 else 0)
    + (if a = b ∧ c = e then 1 else 0) - (if b = e ∧ c = a then 1 else 0)

private theorem pm_eta_relabel {d : ℕ} (hd : 0 < d) (x : Cols d) (σ : Equiv.Perm (Fin d)) :
    etaSq (x ∘ σ) = pmSumFour (fun a b c e =>
      lamMin x ^ 2 * pmEtaWeight x a b c e * (sg (σ.symm b) (σ.symm c) * sg (σ.symm a) (σ.symm e))) := by
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨hR, hMin, _⟩ := perm_equivariance σ x
  have hU (a b : Fin d) : Uoff (x ∘ σ) a b = Uoff x (σ a) (σ b) := by
    by_cases h : a = b
    · subst b
      simp [Uoff]
    · have h' : σ a ≠ σ b := fun h' => h (σ.injective h')
      simp only [Uoff, h, h', if_false, Function.comp_apply]
  rw [← pm_sumFour_reindex σ]
  unfold etaSq pmSumFour pmEtaWeight
  rw [hMin]
  simp_rw [hR, hU, σ.symm_apply_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  field_simp [hd₀] <;> ring

private theorem pm_eta_average_eq {d : ℕ} (hd : 0 < d) (x : Cols d) :
    (∑ σ : Equiv.Perm (Fin d), etaSq (x ∘ σ)) / (Nat.factorial d : ℝ) =
      lamMin x ^ 2 / 3 * pmSumFour (fun a b c e => pmEtaWeight x a b c e * pmEtaCoef a b c e) := by
  have hn : (Nat.factorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hs (a b c e : Fin d) :
      (∑ σ : Equiv.Perm (Fin d),
        lamMin x ^ 2 * pmEtaWeight x a b c e * (sg (σ.symm b) (σ.symm c) * sg (σ.symm a) (σ.symm e))) =
      ((Nat.factorial d : ℝ) * (lamMin x ^ 2 / 3)) * (pmEtaWeight x a b c e * pmEtaCoef a b c e) := by
    by_cases hbc : b = c
    · subst c
      simp [pmEtaWeight, Uoff]
    · by_cases hae : a = e
      · subst e
        have hz : pmEtaWeight x a b c a = 0 := by simp [pmEtaWeight, Uoff]
        simp [hz]
      · have hsign := sum_perm_signs hbc hae
        change 3 * (∑ σ : Equiv.Perm (Fin d), sg (σ b) (σ c) * sg (σ a) (σ e)) =
          (Nat.factorial d : ℝ) * pmEtaCoef a b c e at hsign
        have hsign' : (∑ σ : Equiv.Perm (Fin d), sg (σ.symm b) (σ.symm c) * sg (σ.symm a) (σ.symm e)) =
            (Nat.factorial d : ℝ) * pmEtaCoef a b c e / 3 := by
          have hr : (∑ σ : Equiv.Perm (Fin d), sg (σ.symm b) (σ.symm c) * sg (σ.symm a) (σ.symm e)) =
              ∑ σ : Equiv.Perm (Fin d), sg (σ b) (σ c) * sg (σ a) (σ e) := by
            let τ : Equiv.Perm (Equiv.Perm (Fin d)) :=
              ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
            exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
          rw [hr]
          linarith only [hsign]
        rw [← Finset.mul_sum, hsign']
        ring
  simp_rw [pm_eta_relabel hd x]
  rw [pm_sumFour_comm]
  simp_rw [hs]
  unfold pmSumFour
  simp_rw [← Finset.mul_sum]
  field_simp [hn] <;> ring

@[reducible] private def pfU {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := Uoff x

private theorem pf_Uoff_symm {d : ℕ} (x : Cols d) (a b : Fin d) :
    Uoff x a b = Uoff x b a := by
  by_cases h : a = b
  · subst b
    rfl
  · simp [Uoff, h, Ne.symm h, real_inner_comm (x a) (x b)]

private theorem pf_inv_symm {d : ℕ} (x : Cols d) (a b : Fin d) :
    invM x a b = invM x b a := by
  have ht : (invM x).transpose = invM x := by
    rw [invM, Matrix.transpose_nonsing_inv, gramM_eq, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  exact (congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A a b) ht).symm

private theorem pf_inv_psd {d : ℕ} (x : Cols d) : (invM x).PosSemidef :=
  (Matrix.posSemidef_gram ℝ x).inv

private theorem pf_contract_tests {d : ℕ} (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    pmSumFour (fun a b c e => f a b c e * pmEtaCoef a b c e) =
      (∑ a, ∑ c, ∑ e, f a a c e) + (∑ a, ∑ b, ∑ c, f a b c c) -
      (∑ a, ∑ b, ∑ c, f a b c b) - (∑ a, ∑ b, ∑ e, f a b a e) +
      (∑ a, ∑ c, f a a c c) - (∑ a, ∑ b, f a b a b) := by
  have h (a b c e : Fin d) :
      (if b = e ∧ c = a then f a b c e else 0) =
        if c = a then (if b = e then f a b c e else 0) else 0 := by
    by_cases h₁ : b = e <;> by_cases h₂ : c = a <;> simp [h₁, h₂]
  simp only [pmSumFour, pmEtaCoef, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp only [h, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem pf_contract_weight {d : ℕ} (x : Cols d) :
    pmSumFour (fun a b c e => pmEtaWeight x a b c e * pmEtaCoef a b c e) =
      2 * (∑ a : Fin d, invM x a a * ((pfU x * invM x * pfU x :
        Matrix (Fin d) (Fin d) ℝ) a a)) -
      2 * (∑ a : Fin d, ((invM x * pfU x : Matrix (Fin d) (Fin d) ℝ) a a) ^ 2) +
      (∑ a, ∑ c, invM x a a * invM x c c * Uoff x a c ^ 2) -
      (∑ a, ∑ b, invM x a b ^ 2 * Uoff x a b ^ 2) := by
  let R := invM x
  let U : Matrix (Fin d) (Fin d) ℝ := Uoff x
  let f := pmEtaWeight x
  let A : ℝ := ∑ a : Fin d, R a a * ((U * R * U : Matrix (Fin d) (Fin d) ℝ) a a)
  let B : ℝ := ∑ a : Fin d, ((R * U : Matrix (Fin d) (Fin d) ℝ) a a) ^ 2
  have hA : A = ∑ a, ∑ e, ∑ c, f a a c e := by
    simp only [A, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro c _
    change R a a * (U a c * R c e * U e a) = R a a * U a c * R c e * U a e
    rw [show U e a = U a e from pf_Uoff_symm x e a]
    ring
  have h₁ : (∑ a, ∑ c, ∑ e, f a a c e) = A := by
    rw [hA]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h₂ : (∑ a, ∑ b, ∑ c, f a b c c) = A := by
    rw [hA]
    trans ∑ c, ∑ a, ∑ b, f a b c c
    · exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change R a b * U b c * R c c * U a c = R c c * U c b * R b a * U c a
    rw [show U c b = U b c from pf_Uoff_symm x c b,
      show R b a = R a b from pf_inv_symm x b a,
      show U c a = U a c from pf_Uoff_symm x c a]
    ring
  have hB : B = ∑ a, ∑ b, ∑ c, (R a b * U b a) * (R a c * U c a) := by
    simp only [B, Matrix.mul_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h₃ : (∑ a, ∑ b, ∑ c, f a b c b) = B := by
    rw [hB, Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    change R a b * U b c * R c b * U a b = (R b a * U a b) * (R b c * U c b)
    rw [show R b a = R a b from pf_inv_symm x b a,
      show R b c = R c b from pf_inv_symm x b c,
      show U c b = U b c from pf_Uoff_symm x c b]
    ring
  have h₄ : (∑ a, ∑ b, ∑ e, f a b a e) = B := by
    rw [hB]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro e _
    change R a b * U b a * R a e * U a e = (R a b * U b a) * (R a e * U e a)
    rw [show U e a = U a e from pf_Uoff_symm x e a]
    ring
  have h₅ : (∑ a, ∑ c, f a a c c) = ∑ a, ∑ c, R a a * R c c * U a c ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    change R a a * U a c * R c c * U a c = _
    ring
  have h₆ : (∑ a, ∑ b, f a b a b) = ∑ a, ∑ b, R a b ^ 2 * U a b ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change R a b * U b a * R a b * U a b = _
    rw [show U b a = U a b from pf_Uoff_symm x b a]
    ring
  rw [pf_contract_tests]
  change (∑ a, ∑ c, ∑ e, f a a c e) + (∑ a, ∑ b, ∑ c, f a b c c) -
      (∑ a, ∑ b, ∑ c, f a b c b) - (∑ a, ∑ b, ∑ e, f a b a e) +
      (∑ a, ∑ c, f a a c c) - (∑ a, ∑ b, f a b a b) = _
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  change A + A - B - B + _ - _ = 2 * A - 2 * B + _ - _
  ring

private theorem pf_URU_diag {d : ℕ} (x : Cols d) (hx : LinearIndependent ℝ x) (a : Fin d) :
    ((pfU x * invM x * pfU x : Matrix (Fin d) (Fin d) ℝ) a a) ≤
      (‖x a‖ ^ 2 / d) ^ 2 * invM x a a := by
  let R := invM x
  let W : Matrix (Fin d) (Fin d) ℝ := (d : ℝ)⁻¹ • gramM x
  let D := Matrix.diagonal (fun a : Fin d => ‖x a‖ ^ 2 / d)
  have hU : pfU x = W - D := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [W, D, pfU, Uoff, Matrix.gram_apply, real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm]
    · simp [W, D, pfU, Uoff, h, Matrix.gram_apply, div_eq_mul_inv, mul_comm]
  have hWR : W * R = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp only [W, R]
    rw [Matrix.smul_mul, pg_gram_mul_inv hx]
  have hRW : R * W = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp only [W, R]
    rw [Matrix.mul_smul, pg_inv_mul_gram hx]
  have heq : (W - D) * R * (W - D) =
      D * R * D + ((d : ℝ)⁻¹ • W - (d : ℝ)⁻¹ • D - (d : ℝ)⁻¹ • D) := by
    calc
      _ = (W * R) * W - (W * R) * D - D * (R * W) + D * R * D := by noncomm_ring
      _ = _ := by
        simp only [hWR, hRW, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
        abel
  have hdW : W a a = ‖x a‖ ^ 2 / d := by
    simp [W, Matrix.gram_apply, real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm]
  have hdD : D a a = ‖x a‖ ^ 2 / d := Matrix.diagonal_apply_eq _ _
  have hdRD : (D * R * D) a a = (‖x a‖ ^ 2 / d) ^ 2 * R a a := by
    dsimp only [D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have h : (pfU x * invM x * pfU x) a a =
      (D * R * D) a a + ((d : ℝ)⁻¹ * W a a - (d : ℝ)⁻¹ * D a a - (d : ℝ)⁻¹ * D a a) := by
    rw [hU]
    exact congrFun (congrFun heq a) a
  rw [h, hdW, hdD, hdRD]
  have hn : 0 ≤ (d : ℝ)⁻¹ * (‖x a‖ ^ 2 / d) := by positivity
  linarith only [hn]

/-- Deterministic bound for the permutation average, [E] section E.1. -/
theorem etaSq_perm_average {d : ℕ} (hd : 0 < d) (x : Cols d) (hx : LinearIndependent ℝ x)
    {D₀ u₀ : ℝ} (hD₀ : 0 ≤ D₀) (hD : ∀ a, ‖x a‖ ^ 2 / d ≤ D₀) (hU : ∀ a b, Uoff x a b ^ 2 ≤ u₀) :
    (∑ σ : Equiv.Perm (Fin d), etaSq (x ∘ σ)) / (Nat.factorial d : ℝ)
      ≤ 2 / 3 * D₀ ^ 2 * (lamMin x ^ 2 * ∑ a, invM x a a ^ 2) + u₀ / 3 * Sig x ^ 2 := by
  rw [pm_eta_average_eq hd x, pf_contract_weight]
  let R := invM x
  let U : Matrix (Fin d) (Fin d) ℝ := Uoff x
  have hR (a : Fin d) : 0 ≤ R a a := (pf_inv_psd x).diag_nonneg
  have hA : (∑ a : Fin d, R a a * ((U * R * U : Matrix (Fin d) (Fin d) ℝ) a a)) ≤
      D₀ ^ 2 * ∑ a, R a a ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ R a a * ((‖x a‖ ^ 2 / d) ^ 2 * R a a) :=
        mul_le_mul_of_nonneg_left (pf_URU_diag x hx a) (hR a)
      _ = (‖x a‖ ^ 2 / d) ^ 2 * R a a ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hD a) 2) (sq_nonneg _)
  have hC : (∑ a, ∑ c, R a a * R c c * U a c ^ 2) ≤ u₀ * R.trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => by
      calc
        _ = R a a * R c c * Uoff x a c ^ 2 := by dsimp only [U]; ring
        _ ≤ R a a * R c c * u₀ := mul_le_mul_of_nonneg_left (hU a c) (mul_nonneg (hR a) (hR c))
        _ = _ := by ring
  have hB : 0 ≤ ∑ a : Fin d, ((R * U : Matrix (Fin d) (Fin d) ℝ) a a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ ∑ a, ∑ b, R a b ^ 2 * U a b ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum :
      2 * (∑ a : Fin d, R a a * ((U * R * U : Matrix (Fin d) (Fin d) ℝ) a a)) -
        2 * (∑ a : Fin d, ((R * U : Matrix (Fin d) (Fin d) ℝ) a a) ^ 2) +
        (∑ a, ∑ c, R a a * R c c * U a c ^ 2) -
        (∑ a, ∑ b, R a b ^ 2 * U a b ^ 2) ≤
      2 * (D₀ ^ 2 * ∑ a, R a a ^ 2) + u₀ * R.trace ^ 2 := by
    linarith only [hA, hB, hC, hE]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ lamMin x ^ 2 / 3)).trans ?_
  change lamMin x ^ 2 / 3 * (2 * (D₀ ^ 2 * ∑ a, R a a ^ 2) + u₀ * R.trace ^ 2) ≤ _
  change _ ≤ 2 / 3 * D₀ ^ 2 * (lamMin x ^ 2 * ∑ a, R a a ^ 2) +
    u₀ / 3 * (lamMin x * R.trace) ^ 2
  apply le_of_eq
  ring

/-- Averaging a nonnegative function over relabellings does not change its integral. -/
theorem lintegral_perm_average {d : ℕ} {f : Cols d → ℝ≥0∞} (hf : Measurable f) :
    (Nat.factorial d : ℝ≥0∞) * ∫⁻ x, f x ∂gaussCols d
      = ∫⁻ x, ∑ σ : Equiv.Perm (Fin d), f (x ∘ σ) ∂gaussCols d := by
  have h : ∫⁻ x, ∑ σ : Equiv.Perm (Fin d), f (x ∘ σ) ∂gaussCols d =
      ∑ σ : Equiv.Perm (Fin d), ∫⁻ x, f (x ∘ σ) ∂gaussCols d :=
    lintegral_finsetSum _ fun σ _ => hf.comp (measurePreserving_perm σ).measurable
  rw [h]
  simp_rw [(measurePreserving_perm _).lintegral_comp hf]
  simp [Fintype.card_perm]

/-- Orthogonal mixing of columns `i, j`: `(x_i, x_j) ↦ ((x_i+x_j)/√2, (x_i-x_j)/√2)`. -/
def mix {d : ℕ} (i j : Fin d) (x : Cols d) : Cols d :=
  Function.update (Function.update x i ((√2)⁻¹ • (x i + x j))) j ((√2)⁻¹ • (x i - x j))

def flipCol {d : ℕ} (i : Fin d) (x : Cols d) : Cols d := Function.update x i (-x i)

private theorem pm_mix_left {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Cols d) :
    mix i j x i = (√2)⁻¹ • (x i + x j) := by
  rw [mix, Function.update_of_ne hij, Function.update_self]

private theorem pm_mix_right {d : ℕ} (i j : Fin d) (x : Cols d) :
    mix i j x j = (√2)⁻¹ • (x i - x j) := by rw [mix, Function.update_self]

private theorem pm_mix_other {d : ℕ} {i j a : Fin d} (ha : a ≠ i) (hb : a ≠ j) (x : Cols d) :
    mix i j x a = x a := by rw [mix, Function.update_of_ne hb, Function.update_of_ne ha]

private theorem pm_mix_factor_sq : ((√(2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num

private theorem pm_mix_involutive {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Function.Involutive (mix i j) := by
  intro x
  funext a
  by_cases ha : a = i
  · subst a
    rw [pm_mix_left hij, pm_mix_left hij, pm_mix_right]
    match_scalars <;> nlinarith only [pm_mix_factor_sq]
  · by_cases hb : a = j
    · subst a
      rw [pm_mix_right, pm_mix_left hij, pm_mix_right]
      match_scalars <;> nlinarith only [pm_mix_factor_sq]
    · rw [pm_mix_other ha hb, pm_mix_other ha hb]

private theorem pm_mix_sumsq {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Cols d) :
    (∑ a, ‖mix i j x a‖ ^ 2) = ∑ a, ‖x a‖ ^ 2 := by
  let S := (Finset.univ.erase i).erase j
  have hsum (f : Fin d → ℝ) : (∑ a, f a) = (∑ a ∈ S, f a) + f j + f i := by
    unfold S
    rw [Finset.sum_erase_add _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.sum_erase_add _ f (Finset.mem_univ i)]
  have hrest : (∑ a ∈ S, ‖mix i j x a‖ ^ 2) = ∑ a ∈ S, ‖x a‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a ha
    have hae := Finset.mem_erase.mp ha
    rw [pm_mix_other (Finset.mem_erase.mp hae.2).1 hae.1]
  have hpair : ‖mix i j x i‖ ^ 2 + ‖mix i j x j‖ ^ 2 = ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
    rw [pm_mix_left hij, pm_mix_right]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, pm_mix_factor_sq]
    linarith only [parallelogram_law_with_norm ℝ (x i) (x j)]
  rw [hsum (fun a => ‖mix i j x a‖ ^ 2), hsum (fun a => ‖x a‖ ^ 2), hrest]
  linarith only [hpair]

private abbrev PmHilbert (d : ℕ) := PiLp 2 (fun _ : Fin d => E d)

private def pmMixIso {d : ℕ} {i j : Fin d} (hij : i ≠ j) : PmHilbert d ≃ₗᵢ[ℝ] PmHilbert d where
  toFun x := WithLp.toLp 2 (mix i j (WithLp.ofLp x))
  invFun x := WithLp.toLp 2 (mix i j (WithLp.ofLp x))
  left_inv x := congrArg (WithLp.toLp 2) (pm_mix_involutive hij (WithLp.ofLp x))
  right_inv x := congrArg (WithLp.toLp 2) (pm_mix_involutive hij (WithLp.ofLp x))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext a
    change mix i j (WithLp.ofLp x + WithLp.ofLp y) a =
      mix i j (WithLp.ofLp x) a + mix i j (WithLp.ofLp y) a
    by_cases ha : a = i
    · subst a
      simp only [pm_mix_left hij, Pi.add_apply]
      module
    · by_cases hb : a = j
      · subst a
        simp only [pm_mix_right, Pi.add_apply]
        module
      · simp only [pm_mix_other ha hb, Pi.add_apply]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext a
    change mix i j (c • WithLp.ofLp x) a = c • mix i j (WithLp.ofLp x) a
    by_cases ha : a = i
    · subst a
      simp only [pm_mix_left hij, Pi.smul_apply]
      module
    · by_cases hb : a = j
      · subst a
        simp only [pm_mix_right, Pi.smul_apply]
        module
      · simp only [pm_mix_other ha hb, Pi.smul_apply]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(WithLp.toLp 2 (mix i j (WithLp.ofLp x)) : PmHilbert d)‖ ^ 2 = ‖x‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 (mix i j (WithLp.ofLp x))),
      PiLp.norm_sq_eq_of_L2 _ x]
    exact pm_mix_sumsq hij (WithLp.ofLp x)

private theorem pm_gaussian_ofLp (d : ℕ) :
    MeasurePreserving (WithLp.ofLp : PmHilbert d → Cols d) (stdGaussian (PmHilbert d))
      (gaussCols d) := by
  let I := Sigma (fun _ : Fin d => Fin d)
  let c : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] PmHilbert d :=
    LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ _ : Fin d) => ℝ)
  let e : (I → ℝ) ≃ᵐ (Fin d → Fin d → ℝ) := MeasurableEquiv.piCurry (fun _ _ => ℝ)
  let μ := Measure.pi fun _ : I => γ
  let ν := Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => γ
  let f (z : Fin d → Fin d → ℝ) : Cols d := fun j => WithLp.toLp 2 (z j)
  let v : (I → ℝ) → EuclideanSpace ℝ I := WithLp.toLp 2
  have hv : Measurable v := WithLp.measurable_toLp 2 _
  have ho : Measurable (WithLp.ofLp : PmHilbert d → Cols d) := WithLp.measurable_ofLp 2 _
  have hf : Measurable f :=
    measurable_pi_lambda _ fun j => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
  have hCurry : μ.map e = ν := by
    simpa only [μ, ν, e, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun (_ _ : Fin d) => γ))
  refine ⟨ho, ?_⟩
  calc
    _ = ((μ.map v).map c).map WithLp.ofLp := by
      rw [show μ.map v = stdGaussian (EuclideanSpace ℝ I) from map_pi_eq_stdGaussian,
        stdGaussian_map c]
    _ = μ.map (f ∘ e) := by
      rw [Measure.map_map ho c.continuous.measurable,
        Measure.map_map (ho.comp c.continuous.measurable) hv]
      rfl
    _ = _ := by
      rw [← Measure.map_map hf e.measurable, hCurry]
      exact (gaussCols_eq_map_entries d).symm

theorem measurePreserving_mix {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    MeasurePreserving (mix i j) (gaussCols d) (gaussCols d) := by
  let A := pmMixIso hij
  let o : PmHilbert d → Cols d := WithLp.ofLp
  have ho : MeasurePreserving o (stdGaussian (PmHilbert d)) (gaussCols d) := pm_gaussian_ofLp d
  have hm : Measurable (mix i j : Cols d → Cols d) :=
    (ho.measurable.comp A.continuous.measurable).comp (WithLp.measurable_toLp 2 _)
  have hcomp : mix i j ∘ o = o ∘ A := rfl
  refine ⟨hm, ?_⟩
  calc
    _ = ((stdGaussian (PmHilbert d)).map o).map (mix i j) := by rw [ho.map_eq]
    _ = ((stdGaussian (PmHilbert d)).map A).map o := by
      rw [Measure.map_map hm ho.measurable, Measure.map_map ho.measurable A.continuous.measurable,
        hcomp]
    _ = _ := by rw [stdGaussian_map A, ho.map_eq]

theorem measurePreserving_flipCol {d : ℕ} (i : Fin d) :
    MeasurePreserving (flipCol i) (gaussCols d) (gaussCols d) := by
  let ν := stdGaussian (E d)
  let f (j : Fin d) (y : E d) := if j = i then -y else y
  have hNeg : MeasurePreserving (fun y : E d => -y) ν ν := by
    let n : E d ≃ₗᵢ[ℝ] E d := LinearIsometryEquiv.neg ℝ
    change MeasurePreserving n ν ν
    exact ⟨n.continuous.measurable, stdGaussian_map n⟩
  have h (j : Fin d) : MeasurePreserving (f j) ν ν := by
    by_cases hj : j = i
    · simpa [f, hj] using hNeg
    · have hid : f j = id := by
        funext y
        simp [f, hj]
      rw [hid]
      exact MeasurePreserving.id ν
  have heq : (fun x : Cols d => fun j => f j (x j)) = flipCol i := by
    funext x j
    by_cases hj : j = i
    · subst j
      simp [f, flipCol]
    · simp [f, flipCol, Function.update_of_ne hj, hj]
  rw [← heq]
  exact measurePreserving_pi (fun _ : Fin d => ν) (fun _ : Fin d => ν) h

private def pmDelta {d : ℕ} (a b : Fin d) : ℝ := if a = b then 1 else 0

private def pmMixQ {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    if b = i then (√2)⁻¹ * (pmDelta a i + pmDelta a j)
    else if b = j then (√2)⁻¹ * (pmDelta a i - pmDelta a j)
    else pmDelta a b

private theorem pm_mul_mixQ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j a b : Fin d) :
    (A * pmMixQ i j) a b =
      if b = i then (√2)⁻¹ * (A a i + A a j)
      else if b = j then (√2)⁻¹ * (A a i - A a j) else A a b := by
  have hsum (k : Fin d) : (∑ l, A a l * pmDelta l k) = A a k := rsv_sum_delta _ _
  rw [Matrix.mul_apply]
  by_cases hb : b = i
  · simp only [pmMixQ, Matrix.of_apply, hb, if_true]
    calc
      _ = (√2)⁻¹ * (∑ l, (A a l * pmDelta l i + A a l * pmDelta l j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, hsum, hsum]
  · by_cases hc : b = j
    · have hji : ¬ j = i := fun h => hb (hc.trans h)
      simp only [pmMixQ, Matrix.of_apply, hc, hji, if_false, if_true]
      calc
        _ = (√2)⁻¹ * (∑ l, (A a l * pmDelta l i - A a l * pmDelta l j)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_sub_distrib, hsum, hsum]
    · simpa only [pmMixQ, Matrix.of_apply, hb, hc, if_false] using hsum b

private theorem pm_mixQ_transpose {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (pmMixQ i j).transpose = pmMixQ i j := by
  ext a b
  by_cases ha : a = i <;> by_cases ha' : a = j <;>
    by_cases hb : b = i <;> by_cases hb' : b = j <;>
    simp_all [pmMixQ, pmDelta, Matrix.transpose_apply, eq_comm]

private theorem pm_mixQ_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    pmMixQ i j * pmMixQ i j = 1 := by
  ext a b
  rw [pm_mul_mixQ]
  have hji : ¬ j = i := fun h => hij h.symm
  by_cases ha : a = i <;> by_cases ha' : a = j <;>
    by_cases hb : b = i <;> by_cases hb' : b = j <;>
    simp_all [pmMixQ, pmDelta, Matrix.one_apply] <;> nlinarith only [pm_mix_factor_sq]

private theorem pm_colMat_mix {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Cols d) :
    colMat (mix i j x) = colMat x * pmMixQ i j := by
  ext a b
  rw [pm_mul_mixQ]
  by_cases hb : b = i
  · subst b
    have h := congrArg (fun y : E d => y a) (pm_mix_left hij x)
    rw [if_pos rfl]
    exact h
  · by_cases hc : b = j
    · subst b
      have h := congrArg (fun y : E d => y a) (pm_mix_right i j x)
      rw [if_neg hb, if_pos rfl]
      exact h
    · rw [if_neg hb, if_neg hc]
      exact congrArg (fun y : E d => y a) (pm_mix_other hb hc x)

private theorem pm_inv_transform {d : ℕ} (x y : Cols d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hX : colMat y = colMat x * Q) (hT : Q.transpose = Q) (hQ : Q * Q = 1) :
    invM y = Q * invM x * Q := by
  have hGram : gramM y = Q * gramM x * Q := by
    rw [gramM_eq y, hX, Matrix.transpose_mul, hT, gramM_eq x]
    noncomm_ring
  have hInv : Q⁻¹ = Q := Matrix.inv_eq_right_inv hQ
  unfold invM
  rw [hGram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hInv, Matrix.mul_assoc]

private theorem pm_inv_symm {d : ℕ} (x : Cols d) (a b : Fin d) :
    invM x a b = invM x b a := by
  have ht : (invM x).transpose = invM x := by
    rw [invM, Matrix.transpose_nonsing_inv, gramM_eq, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  exact (congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A a b) ht).symm

private theorem pm_inv_mix_diag {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Cols d) :
    invM (mix i j x) i i = (invM x i i + invM x j j + 2 * invM x i j) / 2 := by
  let Q := pmMixQ i j
  have hT : Q.transpose = Q := pm_mixQ_transpose hij
  rw [pm_inv_transform x _ Q (pm_colMat_mix hij x) hT (pm_mixQ_sq hij)]
  have hRow (A : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
      (Q * A) i a = (√2)⁻¹ * (A i a + A j a) := by
    have h := pm_mul_mixQ A.transpose i j a i
    rw [if_pos rfl] at h
    have hEq : (A.transpose * pmMixQ i j) a i = (Q * A) i a := by
      have hProd : (A.transpose * Q).transpose = Q * A := by
        rw [Matrix.transpose_mul, hT, Matrix.transpose_transpose]
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i a) hProd
    rw [hEq] at h
    simpa only [Matrix.transpose_apply] using h
  change (Q * invM x * pmMixQ i j) i i = _
  rw [pm_mul_mixQ, if_pos rfl, hRow, hRow, pm_inv_symm x j i]
  calc
    _ = ((√(2 : ℝ))⁻¹) ^ 2 * (invM x i i + invM x j j + 2 * invM x i j) := by ring
    _ = _ := by rw [pm_mix_factor_sq]; ring

private theorem pm_inv_flip {d : ℕ} (i : Fin d) (x : Cols d) (a b : Fin d) :
    invM (flipCol i x) a b =
      (if a = i then -1 else 1) * invM x a b * (if b = i then -1 else 1) := by
  let p (k : Fin d) : ℝ := if k = i then -1 else 1
  let Q := Matrix.diagonal p
  have hX : colMat (flipCol i x) = colMat x * Q := by
    ext a b
    rw [Matrix.mul_diagonal]
    by_cases hb : b = i
    · subst b
      simp [colMat, flipCol, p]
    · simp [colMat, flipCol, p, hb, Function.update_of_ne hb]
  have ht : Q.transpose = Q := Matrix.diagonal_transpose _
  have hQ : Q * Q = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [p, hk]
  rw [pm_inv_transform x _ Q hX ht hQ, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem pm_integral_preserved {d : ℕ} {f : Cols d → Cols d} {g : Cols d → ℝ}
    (hf : MeasurePreserving f (gaussCols d) (gaussCols d))
    (hg : Integrable g (gaussCols d)) :
    ∫ x, g (f x) ∂gaussCols d = ∫ x, g x ∂gaussCols d := by
  have hgm : AEStronglyMeasurable g ((gaussCols d).map f) := by
    rw [hf.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hf.aemeasurable hgm, hf.map_eq]

/-- **45-degree identity** with an invariant weight. -/
theorem rotation_identity {d : ℕ} {i j : Fin d} (hij : i ≠ j) (w : Cols d → ℝ)
    (hmix : ∀ x, w (mix i j x) = w x) (hflip : ∀ x, w (flipCol i x) = w x)
    (hswap : ∀ x, w (x ∘ Equiv.swap i j) = w x)
    (hint : ∀ a b c e, Integrable (fun x => w x * (invM x a b * invM x c e)) (gaussCols d)) :
    ∫ x, w x * invM x i i ^ 2 ∂gaussCols d
      = ∫ x, w x * (invM x i i * invM x j j) ∂gaussCols d
        + 2 * ∫ x, w x * invM x i j ^ 2 ∂gaussCols d := by
  let R (a b : Fin d) (x : Cols d) := invM x a b
  let AA (x : Cols d) := w x * (R i i x * R i i x)
  let BB (x : Cols d) := w x * (R j j x * R j j x)
  let CC (x : Cols d) := w x * (R i j x * R i j x)
  let AB (x : Cols d) := w x * (R i i x * R j j x)
  let AC (x : Cols d) := w x * (R i i x * R i j x)
  let BC (x : Cols d) := w x * (R j j x * R i j x)
  have ha : Integrable AA (gaussCols d) := hint i i i i
  have hb : Integrable BB (gaussCols d) := hint j j j j
  have hc : Integrable CC (gaussCols d) := hint i j i j
  have hab : Integrable AB (gaussCols d) := hint i i j j
  have hac : Integrable AC (gaussCols d) := hint i i i j
  have hbc : Integrable BC (gaussCols d) := hint j j i j
  have hswap' : (∫ x, BB x ∂gaussCols d) = ∫ x, AA x ∂gaussCols d := by
    have h := pm_integral_preserved (measurePreserving_perm (Equiv.swap i j)) ha
    have hp (x : Cols d) : AA (x ∘ Equiv.swap i j) = BB x := by
      simp only [AA, BB, R, hswap, (perm_equivariance (Equiv.swap i j) x).1, Equiv.swap_apply_left]
    simpa only [hp] using h
  have hflip' (x : Cols d) : AC (flipCol i x) = -AC x ∧ BC (flipCol i x) = -BC x := by
    simp only [AC, BC, R, hflip, pm_inv_flip, if_true, if_neg hij.symm]
    constructor <;> ring
  have hAC : (∫ x, AC x ∂gaussCols d) = 0 := by
    have h := pm_integral_preserved (measurePreserving_flipCol i) hac
    simp_rw [fun x => (hflip' x).1, integral_neg] at h
    linarith only [h]
  have hBC : (∫ x, BC x ∂gaussCols d) = 0 := by
    have h := pm_integral_preserved (measurePreserving_flipCol i) hbc
    simp_rw [fun x => (hflip' x).2, integral_neg] at h
    linarith only [h]
  have hmix' (x : Cols d) : AA (mix i j x) =
      (1 / 4 : ℝ) * (AA x + BB x + 4 * CC x + 2 * AB x + 4 * AC x + 4 * BC x) := by
    simp only [AA, BB, CC, AB, AC, BC, R, hmix, pm_inv_mix_diag hij]
    ring
  have hm := pm_integral_preserved (measurePreserving_mix hij) ha
  simp_rw [hmix', integral_const_mul] at hm
  have e1 : Integrable (fun x => AA x + BB x) (gaussCols d) := ha.add hb
  have e2 : Integrable (fun x => AA x + BB x + 4 * CC x) (gaussCols d) :=
    e1.add (hc.const_mul 4)
  have e3 : Integrable (fun x => AA x + BB x + 4 * CC x + 2 * AB x) (gaussCols d) :=
    e2.add (hab.const_mul 2)
  have e4 : Integrable (fun x => AA x + BB x + 4 * CC x + 2 * AB x + 4 * AC x) (gaussCols d) :=
    e3.add (hac.const_mul 4)
  rw [integral_add e4 (hbc.const_mul 4), integral_add e3 (hac.const_mul 4),
    integral_add e2 (hab.const_mul 2), integral_add e1 (hc.const_mul 4), integral_add ha hb,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hswap', hAC, hBC] at hm
  change (∫ x, w x * R i i x ^ 2 ∂gaussCols d) =
    (∫ x, AB x ∂gaussCols d) + 2 * ∫ x, w x * R i j x ^ 2 ∂gaussCols d
  simp only [pow_two]
  change (∫ x, AA x ∂gaussCols d) = (∫ x, AB x ∂gaussCols d) + 2 * ∫ x, CC x ∂gaussCols d
  linarith only [hm]

/-- `lamMin · R ≤ I`; this makes the weighted integrand bounded by 1. -/
theorem lamMin_mul_inv_entry_le {d : ℕ} (x : Cols d) (a b : Fin d) :
    |lamMin x * invM x a b| ≤ 1 := by
  by_cases hx : LinearIndependent ℝ x
  · let s : ℝ := ∑ j, invM x j b ^ 2
    have hsq (j : Fin d) : invM x j b ^ 2 ≤ s :=
      Finset.single_le_sum (f := fun k => invM x k b ^ 2)
        (fun k _ => sq_nonneg (invM x k b)) (Finset.mem_univ j)
    have hs : 0 ≤ s := (sq_nonneg _).trans (hsq a)
    have hlam : 0 ≤ lamMin x := by
      apply Real.sInf_nonneg
      rintro _ ⟨c, _, rfl⟩
      exact sq_nonneg _
    rw [abs_mul, abs_of_nonneg hlam]
    rcases hs.eq_or_lt with hs0 | hspos
    · have ha : invM x a b = 0 := by
        have ha' := hsq a
        rw [← hs0] at ha'
        exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (le_antisymm ha' (sq_nonneg _))
      simp [ha]
    · have hlams : lamMin x * s ≤ invM x b b :=
        (le_div_iff₀ hspos).mp (lamMin_le_inv_col x hx b)
      have hroot (k : Fin d) : |invM x k b| ≤ √s := by
        have hle := Real.sqrt_le_sqrt (hsq k)
        simpa only [Real.sqrt_sq_eq_abs] using hle
      apply le_of_mul_le_mul_right _ hspos
      calc
        lamMin x * |invM x a b| * s = (lamMin x * s) * |invM x a b| := by ring
        _ ≤ invM x b b * |invM x a b| := mul_le_mul_of_nonneg_right hlams (abs_nonneg _)
        _ ≤ √s * √s := mul_le_mul ((le_abs_self _).trans (hroot b)) (hroot a)
          (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = 1 * s := by rw [← sq, Real.sq_sqrt hs, one_mul]
  · have hdet : ¬ IsUnit (gramM x).det := fun h =>
      hx (Matrix.det_gram_ne_zero_iff_linearIndependent.mp h.ne_zero)
    rw [invM, Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    simp

/-! ### The two weighted moments: helpers -/

private theorem pm_lamMin_le_transform {d : ℕ} (hd : 0 < d) {x y : Cols d}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hX : colMat y = colMat x * Q) (hT : Q.transpose = Q)
    (hQ : Q * Q = 1) : lamMin y ≤ lamMin x := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine le_csInf (((NormedSpace.sphere_nonempty (x := (0 : E d))).mpr zero_le_one).image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc1 : ‖c‖ = 1 := by simpa using hc
  let v : Fin d → ℝ := WithLp.ofLp c
  have hadj (u w : Fin d → ℝ) :
      dotProduct (Q.mulVec u) (Q.mulVec w) = dotProduct u w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  have hG : gramM y = Q * gramM x * Q := by
    rw [gramM_eq y, hX, Matrix.transpose_mul, hT, gramM_eq x]
    noncomm_ring
  have hGv : (gramM y).mulVec (Q.mulVec v) = Q.mulVec ((gramM x).mulVec v) := by
    rw [hG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ Q Q, hQ, Matrix.mul_one]
  have hvv : dotProduct v v = 1 := by
    have h : ‖c‖ ^ 2 = dotProduct v v := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun a _ => sq (v a)
    rw [← h, hc1, one_pow]
  have h := pg_lam_quad y (Q.mulVec v)
  rw [hGv, hadj, hadj, hvv, mul_one, ← pg_norm_comb_sq] at h
  exact h

private theorem pm_lamMin_transform {d : ℕ} (hd : 0 < d) {x y : Cols d}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hX : colMat y = colMat x * Q) (hT : Q.transpose = Q)
    (hQ : Q * Q = 1) : lamMin y = lamMin x := by
  refine le_antisymm (pm_lamMin_le_transform hd hX hT hQ) (pm_lamMin_le_transform hd ?_ hT hQ)
  rw [hX, Matrix.mul_assoc, hQ, Matrix.mul_one]

private theorem pm_Sig_transform {d : ℕ} (hd : 0 < d) {x y : Cols d}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hX : colMat y = colMat x * Q) (hT : Q.transpose = Q)
    (hQ : Q * Q = 1) : Sig y = Sig x := by
  unfold Sig
  rw [pm_lamMin_transform hd hX hT hQ, pm_inv_transform x y Q hX hT hQ, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hQ, Matrix.one_mul]

private theorem pm_colMat_flip {d : ℕ} (i : Fin d) (x : Cols d) :
    colMat (flipCol i x) = colMat x * Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1) := by
  ext a b
  rw [Matrix.mul_diagonal]
  by_cases hb : b = i
  · subst b
    simp [colMat, flipCol]
  · simp [colMat, flipCol, hb, Function.update_of_ne hb]

private theorem pm_flipQ_sq {d : ℕ} (i : Fin d) :
    Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1) *
      Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [hk]

private theorem pm_measurable_Sig {d : ℕ} : Measurable (Sig : Cols d → ℝ) := by
  have h : Measurable fun x : Cols d => ∑ a, invM x a a :=
    Finset.measurable_fun_sum _ fun a _ => measurable_invM_entry a a
  exact (continuous_lamMin d).measurable.mul h

private theorem pm_inv_minor {d : ℕ} (x : Cols d) (a b : Fin d) :
    invM x a b ^ 2 ≤ invM x a a * invM x b b := by
  have h := ((pf_inv_psd x).submatrix ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [pm_inv_symm x b a] at h
  linarith only [h, sq (invM x a b)]

private theorem pm_Sig_nonneg {d : ℕ} (x : Cols d) : 0 ≤ Sig x :=
  mul_nonneg (pg_lamMin_nonneg x) (pf_inv_psd x).trace_nonneg

/-- The weight of [E] section E.2: `λ² · 1{Sig ≤ S}`. -/
private def pmW {d : ℕ} (S : ℝ) (x : Cols d) : ℝ := if Sig x ≤ S then lamMin x ^ 2 else 0

private theorem pmW_nonneg {d : ℕ} (S : ℝ) (x : Cols d) : 0 ≤ pmW S x := by
  unfold pmW
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private theorem pmW_measurable {d : ℕ} (S : ℝ) : Measurable (pmW S : Cols d → ℝ) :=
  Measurable.ite (measurableSet_le pm_measurable_Sig measurable_const)
    ((continuous_lamMin d).measurable.pow_const 2) measurable_const

private theorem pmW_integrable {d : ℕ} (S : ℝ) (a b c e : Fin d) :
    Integrable (fun x : Cols d => pmW S x * (invM x a b * invM x c e)) (gaussCols d) := by
  refine Integrable.of_bound (C := 1) ((pmW_measurable S).mul
    ((measurable_invM_entry a b).mul (measurable_invM_entry c e))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  unfold pmW
  split_ifs
  · have h : lamMin x ^ 2 * (invM x a b * invM x c e) =
        (lamMin x * invM x a b) * (lamMin x * invM x c e) := by ring
    rw [h, abs_mul]
    exact mul_le_one₀ (lamMin_mul_inv_entry_le x a b) (abs_nonneg _) (lamMin_mul_inv_entry_le x c e)
  · simp

private theorem pm_diag_pair {d : ℕ} (hd : 0 < d) (S : ℝ) (i j : Fin d) :
    (∫ x, pmW S x * (invM x i i * invM x i i) ∂gaussCols d) +
        (if i = j then 2 * ∫ x, pmW S x * (invM x i i * invM x i i) ∂gaussCols d else 0)
      ≤ 3 * ∫ x, pmW S x * (invM x i i * invM x j j) ∂gaussCols d := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    exact le_of_eq (by ring)
  · rw [if_neg hij, add_zero]
    have hw {x y : Cols d} (h1 : lamMin y = lamMin x) (h2 : Sig y = Sig x) :
        pmW S y = pmW S x := by
      unfold pmW
      rw [h1, h2]
    have h := rotation_identity hij (pmW S)
      (fun x => hw
        (pm_lamMin_transform hd (pm_colMat_mix hij x) (pm_mixQ_transpose hij) (pm_mixQ_sq hij))
        (pm_Sig_transform hd (pm_colMat_mix hij x) (pm_mixQ_transpose hij) (pm_mixQ_sq hij)))
      (fun x => hw
        (pm_lamMin_transform hd (pm_colMat_flip i x) (Matrix.diagonal_transpose _) (pm_flipQ_sq i))
        (pm_Sig_transform hd (pm_colMat_flip i x) (Matrix.diagonal_transpose _) (pm_flipQ_sq i)))
      (fun x => hw (perm_equivariance _ x).2.1 (perm_equivariance _ x).2.2)
      (pmW_integrable S)
    simp only [pow_two] at h
    have hC : (∫ x, pmW S x * (invM x i j * invM x i j) ∂gaussCols d) ≤
        ∫ x, pmW S x * (invM x i i * invM x j j) ∂gaussCols d := by
      refine integral_mono (pmW_integrable S i j i j) (pmW_integrable S i i j j) fun x => ?_
      refine mul_le_mul_of_nonneg_left ?_ (pmW_nonneg S x)
      rw [← sq]
      exact pm_inv_minor x i j
    rw [h]
    linarith only [hC]

/-- Weighted diagonal moment, [E] section E.2. The indicator is a function of `M`'s spectrum. -/
theorem diag_inverse_moment {d : ℕ} (hd : 0 < d) {S : ℝ} (hS : 0 ≤ S) :
    ∫ x, Set.indicator {x : Cols d | Sig x ≤ S}
        (fun x => lamMin x ^ 2 * ∑ a, invM x a a ^ 2) x ∂gaussCols d
      ≤ 3 * S ^ 2 / (d + 2) := by
  let A (i : Fin d) : ℝ := ∫ x, pmW S x * (invM x i i * invM x i i) ∂gaussCols d
  let B (i j : Fin d) : ℝ := ∫ x, pmW S x * (invM x i i * invM x j j) ∂gaussCols d
  have hL : (∫ x, Set.indicator {x : Cols d | Sig x ≤ S}
      (fun x => lamMin x ^ 2 * ∑ a, invM x a a ^ 2) x ∂gaussCols d) = ∑ i, A i := by
    rw [← integral_finsetSum _ fun i _ => pmW_integrable S i i i i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Set.indicator, Set.mem_setOf_eq, pmW]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp
  have hB : (∑ i, ∑ j, B i j) ≤ S ^ 2 := by
    have h1 : (∑ i, ∑ j, B i j) = ∫ x, pmW S x * (invM x).trace ^ 2 ∂gaussCols d := by
      have h2 (i : Fin d) : (∑ j, B i j) =
          ∫ x, ∑ j, pmW S x * (invM x i i * invM x j j) ∂gaussCols d :=
        (integral_finsetSum _ fun j _ => pmW_integrable S i i j j).symm
      simp_rw [h2]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        pmW_integrable S i i j j]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Matrix.trace, Matrix.diag]
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have h3 : (∫ _x : Cols d, S ^ 2 ∂gaussCols d) = S ^ 2 := by simp
    rw [← h3]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (pmW_nonneg S x) (sq_nonneg _))
      (integrable_const _) (ae_of_all _ fun x => ?_)
    simp only [pmW]
    split_ifs with h
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (pm_Sig_nonneg x) h 2
    · rw [zero_mul]
      exact sq_nonneg S
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => pm_diag_pair hd S i j
  change (∑ i, ∑ j, (A i + if i = j then 2 * A i else 0)) ≤ ∑ i, ∑ j, 3 * B i j at hsum
  have hl : (∑ i, ∑ j, (A i + if i = j then 2 * A i else 0)) = ((d : ℝ) + 2) * ∑ i, A i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
    ring
  have hr : (∑ i, ∑ j, 3 * B i j) = 3 * ∑ i, ∑ j, B i j := by
    simp only [← Finset.mul_sum]
  rw [hl, hr] at hsum
  rw [hL, le_div_iff₀ (by positivity)]
  linarith only [hsum, hB]

private theorem pm_etaSq_nonneg {d : ℕ} (x : Cols d) : 0 ≤ etaSq x := by
  unfold etaSq
  refine mul_nonneg (sq_nonneg _) ?_
  let C : Matrix (Fin d) (Fin d) ℝ := (colMat x)⁻¹
  let T : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun b c => sg b c * Uoff x b c
  let M : Matrix (Fin d) (Fin d) ℝ := (d : ℝ) • invM x
  have hR : invM x = C * C.transpose := by
    rw [invM, gramM_eq, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have h1 : (∑ a, ∑ b, ∑ c, ∑ e, (d * invM x a b) * (sg b c * Uoff x b c) *
      (d * invM x c e) * (sg a e * Uoff x a e)) = (M * T * M * T.transpose).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans
      Finset.sum_comm)
  have h2 : (M * T * M * T.transpose).trace =
      (d : ℝ) ^ 2 * ((C.transpose * T * C) * (C.transpose * T * C).transpose).trace := by
    have h3 : M * T * M * T.transpose =
        (d : ℝ) ^ 2 • (C * ((C.transpose * T * C) * (C.transpose * T.transpose))) := by
      simp only [M, hR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.mul_assoc]
    rw [h3, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  refine mul_nonneg (sq_nonneg _) ?_
  have h4 := (Matrix.posSemidef_self_mul_conjTranspose (C.transpose * T * C)).trace_nonneg
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h4

private theorem pm_measurable_Uoff {d : ℕ} (a b : Fin d) :
    Measurable fun x : Cols d => Uoff x a b := by
  unfold Uoff
  split_ifs
  · exact measurable_const
  · have h : Measurable fun x : Cols d => gramM x a b :=
      ((pl_continuous_gramM d).matrix_elem a b).measurable
    exact h.div_const _

private theorem pm_measurable_etaSq {d : ℕ} : Measurable (etaSq : Cols d → ℝ) := by
  have h (a b c e : Fin d) : Measurable fun x : Cols d =>
      (d * invM x a b) * (sg b c * Uoff x b c) * (d * invM x c e) * (sg a e * Uoff x a e) :=
    ((((measurable_invM_entry a b).const_mul _).mul ((pm_measurable_Uoff b c).const_mul _)).mul
      ((measurable_invM_entry c e).const_mul _)).mul ((pm_measurable_Uoff a e).const_mul _)
  exact (((continuous_lamMin d).measurable.div_const _).pow_const 2).mul
    (Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ =>
      Finset.measurable_fun_sum _ fun c _ => Finset.measurable_fun_sum _ fun e _ => h a b c e)

private theorem pm_Uoff_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Cols d) (a b : Fin d) :
    Uoff (x ∘ σ) a b = Uoff x (σ a) (σ b) := by
  by_cases h : a = b
  · subst b
    simp [Uoff]
  · have h' : σ a ≠ σ b := fun h' => h (σ.injective h')
    simp only [Uoff, h, h', if_false, Function.comp_apply]

/-- The relabelling-invariant good event. -/
private def pmGood (d : ℕ) (S u : ℝ) : Set (Cols d) :=
  {x | Sig x ≤ S ∧ (∀ a, ‖x a‖ ^ 2 / d ≤ 2) ∧ ∀ a b, Uoff x a b ^ 2 ≤ u}

private theorem pmGood_measurable (d : ℕ) (S u : ℝ) : MeasurableSet (pmGood d S u) := by
  have h1 : MeasurableSet {x : Cols d | Sig x ≤ S} :=
    measurableSet_le pm_measurable_Sig measurable_const
  have h2 : MeasurableSet {x : Cols d | ∀ a, ‖x a‖ ^ 2 / d ≤ 2} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun a => measurableSet_le
      (((measurable_pi_apply a).norm.pow_const 2).div_const _) measurable_const
  have h3 : MeasurableSet {x : Cols d | ∀ a b, Uoff x a b ^ 2 ≤ u} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => measurableSet_le
      ((pm_measurable_Uoff a b).pow_const 2) measurable_const
  exact h1.inter (h2.inter h3)

private theorem pmGood_perm {d : ℕ} {S u : ℝ} (σ : Equiv.Perm (Fin d)) (x : Cols d) :
    x ∘ σ ∈ pmGood d S u ↔ x ∈ pmGood d S u := by
  simp only [pmGood, Set.mem_setOf_eq, (perm_equivariance σ x).2.2, pm_Uoff_perm,
    Function.comp_apply]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact σ.forall_congr_right (q := fun a => ‖x a‖ ^ 2 / d ≤ 2)
  · refine ⟨fun h a b => ?_, fun h a b => h _ _⟩
    have := h (σ.symm a) (σ.symm b)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this

private theorem pm_lintegral_eta {d : ℕ} (hd : 0 < d) {S u : ℝ} (hS : 0 ≤ S) (hu : 0 ≤ u) :
    ∫⁻ x, (pmGood d S u).indicator (fun x => ENNReal.ofReal (etaSq x)) x ∂gaussCols d
      ≤ ENNReal.ofReal (8 / 3 * (3 * S ^ 2 / (d + 2)) + u / 3 * S ^ 2) := by
  let g : Cols d → ℝ := Set.indicator {x : Cols d | Sig x ≤ S}
    (fun x => lamMin x ^ 2 * ∑ a, invM x a a ^ 2)
  have hgW (x : Cols d) : g x = ∑ a, pmW S x * (invM x a a * invM x a a) := by
    simp only [g, Set.indicator, Set.mem_setOf_eq, pmW]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp
  have hg : Integrable g (gaussCols d) := by
    rw [show g = fun x => ∑ a, pmW S x * (invM x a a * invM x a a) from funext hgW]
    exact integrable_finsetSum _ fun a _ => pmW_integrable S a a a a
  have hg0 (x : Cols d) : 0 ≤ g x := by
    rw [hgW]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (pmW_nonneg S x) (mul_self_nonneg _)
  let h : Cols d → ℝ := fun x => 8 / 3 * g x + u / 3 * S ^ 2
  have hh0 (x : Cols d) : 0 ≤ h x := by
    have := hg0 x
    dsimp only [h]
    positivity
  have hh : Integrable h (gaussCols d) := (hg.const_mul _).add (integrable_const _)
  have hhI : (∫ x, h x ∂gaussCols d) ≤ 8 / 3 * (3 * S ^ 2 / (d + 2)) + u / 3 * S ^ 2 := by
    dsimp only [h]
    rw [integral_add (hg.const_mul _) (integrable_const _), integral_const_mul]
    have h1 := diag_inverse_moment hd hS
    have h2 : (∫ _x : Cols d, u / 3 * S ^ 2 ∂gaussCols d) = u / 3 * S ^ 2 := by simp
    rw [h2]
    have h3 : (∫ x, g x ∂gaussCols d) ≤ 3 * S ^ 2 / (d + 2) := h1
    linarith only [h3]
  have hf : Measurable ((pmGood d S u).indicator fun x => ENNReal.ofReal (etaSq x)) :=
    pm_measurable_etaSq.ennreal_ofReal.indicator (pmGood_measurable d S u)
  have hn : (Nat.factorial d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hn' : (0 : ℝ) < Nat.factorial d := by exact_mod_cast Nat.factorial_pos d
  have hLI : ∀ᵐ x ∂gaussCols d, LinearIndependent ℝ x :=
    (gaussCols_ae_det_ne_zero d).mono fun x hx => (linearIndependent_iff_det x).mpr hx
  have hpt : ∀ᵐ x ∂gaussCols d, (∑ σ : Equiv.Perm (Fin d),
      (pmGood d S u).indicator (fun x => ENNReal.ofReal (etaSq x)) (x ∘ σ)) ≤
      (Nat.factorial d : ℝ≥0∞) * ENNReal.ofReal (h x) := by
    filter_upwards [hLI] with x hx
    by_cases hG : x ∈ pmGood d S u
    · have h1 (σ : Equiv.Perm (Fin d)) :
          (pmGood d S u).indicator (fun x => ENNReal.ofReal (etaSq x)) (x ∘ σ) =
            ENNReal.ofReal (etaSq (x ∘ σ)) :=
        Set.indicator_of_mem ((pmGood_perm σ x).2 hG) _
      simp_rw [h1]
      rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => pm_etaSq_nonneg _,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := etaSq_perm_average hd x hx zero_le_two hG.2.1 hG.2.2
      have h3 : g x = lamMin x ^ 2 * ∑ a, invM x a a ^ 2 :=
        Set.indicator_of_mem (s := {x : Cols d | Sig x ≤ S}) hG.1 _
      have h4 : Sig x ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (pm_Sig_nonneg x) hG.1 2
      have h5 : u / 3 * Sig x ^ 2 ≤ u / 3 * S ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      rw [← h3] at h2
      rw [mul_comm]
      refine (div_le_iff₀ hn').mp (h2.trans ?_)
      dsimp only [h]
      linarith only [h5]
    · have h1 (σ : Equiv.Perm (Fin d)) :
          (pmGood d S u).indicator (fun x => ENNReal.ofReal (etaSq x)) (x ∘ σ) = 0 :=
        Set.indicator_of_notMem (fun h => hG ((pmGood_perm σ x).1 h)) _
      simp_rw [h1]
      simp
  have hmain := (lintegral_perm_average hf).trans_le (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ hh0)] at hmain
  exact ((ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _)).mp hmain).trans
    (ENNReal.ofReal_le_ofReal hhI)

/-- **(g)** `eta² = O_P(log d / d)`. -/
theorem etaSq_tight : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀,
    gaussCols d {x | K * Real.log d / d < etaSq x} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨S, hS, N₁, hN₁⟩ := Sig_tight (ε / 4) hε4
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((diag_tendsto one_pos).eventually_lt_const (ENNReal.ofReal_pos.mpr hε4))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (offDiag_tendsto.eventually_lt_const (ENNReal.ofReal_pos.mpr hε4))
  let K : ℝ := 48 * S ^ 2 / ε
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, max 3 (max N₁ (max N₂ N₃)), fun d hd => ?_⟩
  have hd3 : 3 ≤ d := (le_max_left _ _).trans hd
  have hd1 : N₁ ≤ d := by omega
  have hd2 : N₂ ≤ d := by omega
  have hd4 : N₃ ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hlog : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hdR]
    have h1 := Real.exp_one_lt_d9
    have h2 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith only [h1, h2]
  let u : ℝ := 12 * Real.log d / d
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  let t : ℝ := K * Real.log d / d
  have ht : 0 < t := by dsimp only [t]; positivity
  let F : Cols d → ℝ≥0∞ := (pmGood d S u).indicator fun x => ENNReal.ofReal (etaSq x)
  have hF : Measurable F :=
    pm_measurable_etaSq.ennreal_ofReal.indicator (pmGood_measurable d S u)
  have hsub : {x : Cols d | t < etaSq x} ⊆
      ({x | S < Sig x} ∪ {x | ∃ j, 1 ≤ |‖x j‖ ^ 2 / d - 1|}) ∪
      ({x | ∃ a b, a ≠ b ∧ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2} ∪
        {x | ENNReal.ofReal t ≤ F x}) := by
    intro x hx
    by_cases h1 : S < Sig x
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ∃ j, 1 ≤ |‖x j‖ ^ 2 / d - 1|
    · exact Or.inl (Or.inr h2)
    by_cases h3 : ∃ a b, a ≠ b ∧ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2
    · exact Or.inr (Or.inl h3)
    refine Or.inr (Or.inr ?_)
    have hG : x ∈ pmGood d S u := by
      refine ⟨not_lt.mp h1, fun a => ?_, fun a b => ?_⟩
      · have h4 : |‖x a‖ ^ 2 / d - 1| < 1 := not_le.mp fun h => h2 ⟨a, h⟩
        linarith only [(abs_lt.mp h4).2]
      · by_cases hab : a = b
        · simpa [Uoff, hab] using hu
        · have h4 : ¬ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2 := fun h => h3 ⟨a, b, hab, h⟩
          simpa only [Uoff, hab, if_false] using not_lt.mp h4
    change ENNReal.ofReal t ≤ F x
    rw [show F x = ENNReal.ofReal (etaSq x) from Set.indicator_of_mem hG _]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have hM : gaussCols d {x | ENNReal.ofReal t ≤ F x} ≤ ENNReal.ofReal (ε / 4) := by
    refine (meas_ge_le_lintegral_div hF.aemeasurable (ENNReal.ofReal_pos.mpr ht).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul hε4.le]
    refine (pm_lintegral_eta hd0 hS.le hu).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 8 / 3 * (3 * S ^ 2 / ((d : ℝ) + 2)) ≤ 8 * S ^ 2 * Real.log d / d := by
      calc
        _ = 8 * S ^ 2 / ((d : ℝ) + 2) := by ring
        _ ≤ 8 * S ^ 2 / d :=
          div_le_div_of_nonneg_left (by positivity) hdR (by linarith only)
        _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hdR.le
          exact le_mul_of_one_le_right (by positivity) hlog
    have h2 : ε / 4 * t = 12 * S ^ 2 * Real.log d / d := by
      dsimp only [t, K]
      field_simp
      ring
    have h3 : u / 3 * S ^ 2 = 4 * S ^ 2 * Real.log d / d := by
      dsimp only [u]
      ring
    rw [h2, h3]
    refine (add_le_add_left h1 _).trans (le_of_eq ?_)
    ring
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _)
    (measure_union_le _ _)).trans ?_)
  refine (add_le_add (add_le_add (hN₁ d hd1) (hN₂ d hd2).le)
    (add_le_add (hN₃ d hd4).le hM)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ## Part 8 (h). Third trace moment. ELEMENTARY ROUTE -/

-- Closure under multiplication uses Hölder at two equal exponents with half the reciprocal.
private def PmMoments {d : ℕ} (f : Cols d → ℝ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p (gaussCols d)

private theorem PmMoments.integrable {d : ℕ} {f : Cols d → ℝ} (hf : PmMoments f) :
    Integrable f (gaussCols d) :=
  memLp_one_iff_integrable.mp (hf 1 ENNReal.one_ne_top)

private theorem PmMoments.const {d : ℕ} (a : ℝ) : PmMoments (fun _ : Cols d => a) :=
  fun _ _ => memLp_const a

private theorem PmMoments.entry {d : ℕ} (i j : Fin d) :
    PmMoments (fun x : Cols d => x j i) := by
  intro p hp
  have hg : MemLp (id : ℝ → ℝ) p γ := memLp_id_gaussianReal' p hp
  have hz : MemLp (fun z : Fin d → ℝ => z i) p (Measure.pi fun _ : Fin d => γ) :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => γ) i)
  let h := rsv_toLp_measurePreserving d
  have hc : Continuous (fun y : E d => y i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  have hy : MemLp (fun y : E d => y i) p (stdGaussian (E d)) := by
    rw [← h.map_eq]
    exact (memLp_map_measure_iff hc.aestronglyMeasurable h.aemeasurable).mpr hz
  exact hy.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j)

private theorem PmMoments.add {d : ℕ} {f g : Cols d → ℝ} (hf : PmMoments f) (hg : PmMoments g) :
    PmMoments (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

private theorem PmMoments.mul {d : ℕ} {f g : Cols d → ℝ} (hf : PmMoments f) (hg : PmMoments g) :
    PmMoments (fun x => f x * g x) := by
  intro p hp
  let q : ℝ≥0∞ := (p⁻¹ / 2)⁻¹
  have hq : q ≠ ∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact (ENNReal.div_pos (ENNReal.inv_ne_zero.mpr hp) (by norm_num)).ne'
  letI : ENNReal.HolderTriple q q p := ⟨by
    have hqi : q⁻¹ = p⁻¹ / 2 := inv_inv _
    rw [hqi, ← two_mul, div_eq_mul_inv]
    calc
      2 * (p⁻¹ * (2 : ℝ≥0∞)⁻¹) = p⁻¹ * (2 * (2 : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]⟩
  exact (hg q hq).mul' (hf q hq)

private theorem PmMoments.sum {d : ℕ} {ι : Type*} [Fintype ι] {f : ι → Cols d → ℝ}
    (hf : ∀ i, PmMoments (f i)) : PmMoments (fun x => ∑ i, f i x) :=
  fun p hp => memLp_finsetSum Finset.univ (fun i _ => hf i p hp)

private theorem pm_integral_sum₂ {d : ℕ} {f : Fin d → Fin d → Cols d → ℝ}
    (hf : ∀ i j, PmMoments (f i j)) :
    ∫ x, (∑ i, ∑ j, f i j x) ∂gaussCols d = ∑ i, ∑ j, ∫ x, f i j x ∂gaussCols d := by
  rw [integral_finsetSum Finset.univ (fun i _ => (PmMoments.sum (hf i)).integrable)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum Finset.univ (fun j _ => (hf i j).integrable)

private theorem pm_trace_sum {d : ℕ} (x : Cols d) :
    (gramM x).trace = ∑ i, ∑ j, x j i * x j i := by
  simp only [Matrix.trace, Matrix.diag_apply, rsv_gram_apply]
  exact Finset.sum_comm

private theorem pm_trace_moments {d : ℕ} : PmMoments (fun x : Cols d => (gramM x).trace) := by
  simp only [pm_trace_sum]
  exact PmMoments.sum fun i => PmMoments.sum fun j => (PmMoments.entry i j).mul (PmMoments.entry i j)

private theorem pm_deriv_entry {d : ℕ} (x : Cols d) (i j a b : Fin d) :
    HasDerivAt (fun s => bump x i j s b a) (if a = i then if b = j then 1 else 0 else 0) 0 := by
  apply rsv_deriv_of_factor (c := x b a) (φ := fun _ => if a = i then if b = j then 1 else 0 else 0)
  · intro s
    rw [rsv_bump_apply]
    split_ifs <;> ring
  · exact continuousAt_const

private theorem pm_deriv_gram {d : ℕ} (x : Cols d) (i j a b : Fin d) :
    HasDerivAt (fun s => gramM (bump x i j s) a b)
      ((if a = j then 1 else 0) * x b i + x a i * (if b = j then 1 else 0)) 0 := by
  let φ (s : ℝ) := (if a = j then 1 else 0) * x b i + x a i * (if b = j then 1 else 0)
    + s * (if a = j then 1 else 0) * (if b = j then 1 else 0)
  have h := rsv_deriv_of_factor (c := gramM x a b) (φ := φ)
    (fun s => by simpa only [rsv_gram_apply] using rsv_gram_bump x i j s a b)
    (show ContinuousAt φ 0 from by unfold φ; fun_prop)
  simpa only [φ, zero_mul, add_zero, rsv_gram_apply] using h

private theorem pm_deriv_trace {d : ℕ} (x : Cols d) (i j : Fin d) :
    HasDerivAt (fun s => (gramM (bump x i j s)).trace) (2 * x j i) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => pm_deriv_gram x i j a a)
  refine h.congr_deriv ?_
  have hflip (a : Fin d) : (if a = j then 1 else 0) * x a i =
      x a i * (if a = j then 1 else 0) := mul_comm _ _
  simp only [hflip, Finset.sum_add_distrib, rsv_sum_delta]
  ring

/-- `tr M = ∑ ‖x j‖²`, so this is a chi-square with `d²` degrees of freedom. -/
theorem trace_moments (d : ℕ) :
    ∫ x, (gramM x).trace ∂gaussCols d = (d : ℝ) ^ 2 ∧
    ∫ x, (gramM x).trace ^ 2 ∂gaussCols d = (d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2 := by
  have hentry (i j : Fin d) : ∫ x, x j i * x j i ∂gaussCols d = 1 := by
    have h := entry_ibp i j (F := fun x => x j i) (F' := fun _ => 1)
      (fun x => by
        have h := pm_deriv_entry x i j i j
        rw [if_pos rfl, if_pos rfl] at h
        exact h)
      ((PmMoments.entry i j).mul (PmMoments.entry i j)).integrable
      (PmMoments.const (d := d) 1).integrable (PmMoments.entry i j).integrable
    simpa using h
  have htrace : ∫ x, (gramM x).trace ∂gaussCols d = (d : ℝ) ^ 2 := by
    simp only [pm_trace_sum]
    rw [pm_integral_sum₂ (fun i j => (PmMoments.entry i j).mul (PmMoments.entry i j))]
    simp_rw [hentry]
    simp [pow_two]
  have hIBP (i j : Fin d) :
      ∫ x, x j i * (x j i * (gramM x).trace) ∂gaussCols d =
      ∫ x, (gramM x).trace + 2 * (x j i * x j i) ∂gaussCols d := by
    apply entry_ibp i j
    · intro x
      have he : HasDerivAt (fun s => bump x i j s j i) 1 0 := by
        have h := pm_deriv_entry x i j i j
        rw [if_pos rfl, if_pos rfl] at h
        exact h
      refine (he.mul (pm_deriv_trace x i j)).congr_deriv ?_
      simp only [rsv_bump_zero]
      ring
    · exact ((PmMoments.entry i j).mul ((PmMoments.entry i j).mul pm_trace_moments)).integrable
    · exact (pm_trace_moments.add ((PmMoments.const 2).mul
        ((PmMoments.entry i j).mul (PmMoments.entry i j)))).integrable
    · exact ((PmMoments.entry i j).mul pm_trace_moments).integrable
  have hsquare (x : Cols d) : (gramM x).trace ^ 2 =
      ∑ i, ∑ j, x j i * (x j i * (gramM x).trace) := by
    calc
      _ = (∑ i, ∑ j, x j i * x j i) * (gramM x).trace := by rw [← pm_trace_sum, pow_two]
      _ = _ := by simp_rw [Finset.sum_mul, mul_assoc]
  have hD (i j : Fin d) :
      ∫ x, (gramM x).trace + 2 * (x j i * x j i) ∂gaussCols d = (d : ℝ) ^ 2 + 2 := by
    rw [integral_add pm_trace_moments.integrable (((PmMoments.const 2).mul
      ((PmMoments.entry i j).mul (PmMoments.entry i j))).integrable),
      integral_const_mul, htrace, hentry, mul_one]
  refine ⟨htrace, ?_⟩
  simp only [hsquare]
  rw [pm_integral_sum₂ (fun i j => (PmMoments.entry i j).mul
    ((PmMoments.entry i j).mul pm_trace_moments))]
  simp_rw [hIBP, hD]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private abbrev PmMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private def pmJ {d : ℕ} (i j : Fin d) : PmMat d :=
  Matrix.of fun a b => if a = i then if b = j then 1 else 0 else 0

private theorem pmJ_transpose {d : ℕ} (i j : Fin d) : (pmJ i j).transpose = pmJ j i := by
  ext a b
  by_cases ha : a = j <;> by_cases hb : b = i <;> simp [pmJ, ha, hb]

private theorem pm_mul_J {d : ℕ} (A : PmMat d) (i j a b : Fin d) :
    (A * pmJ i j) a b = A a i * (if b = j then 1 else 0) := by
  by_cases hb : b = j
  · subst b
    simpa [Matrix.mul_apply, pmJ] using rsv_sum_delta (fun k => A a k) i
  · simp [Matrix.mul_apply, pmJ, hb]

private theorem pm_J_mul {d : ℕ} (B : PmMat d) (i j a b : Fin d) :
    (pmJ i j * B) a b = (if a = i then 1 else 0) * B j b := by
  by_cases ha : a = i
  · subst a
    simpa [Matrix.mul_apply, pmJ, mul_comm] using rsv_sum_delta (fun k => B k b) j
  · simp [Matrix.mul_apply, pmJ, ha]

private theorem pm_mul_J_mul {d : ℕ} (A B : PmMat d) (i j a b : Fin d) :
    (A * pmJ i j * B) a b = A a i * B j b := by
  rw [Matrix.mul_apply]
  simp_rw [pm_mul_J, mul_assoc]
  rw [← Finset.mul_sum]
  have h : (∑ k, (if k = j then 1 else 0) * B k b) = B j b := by
    simpa only [mul_comm] using rsv_sum_delta (fun k => B k b) j
  rw [h]

private theorem pm_frob_trace {d : ℕ} (A B : PmMat d) :
    (∑ i, ∑ j, A i j * B i j) = (A.transpose * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem pm_contract_J {d : ℕ} (A B : PmMat d) :
    (∑ i : Fin d, ∑ j : Fin d, (A * pmJ i j * B : PmMat d) i j) = A.trace * B.trace := by
  simp_rw [pm_mul_J_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem pm_contract_Jt {d : ℕ} (A B : PmMat d) :
    (∑ i : Fin d, ∑ j : Fin d, (A * pmJ j i * B : PmMat d) i j) = (A.transpose * B).trace := by
  simp_rw [pm_mul_J_mul]
  exact pm_frob_trace A B

private theorem pm_contract_left {d : ℕ} (B : PmMat d) :
    (∑ i : Fin d, ∑ j : Fin d, (pmJ i j * B : PmMat d) i j) = (d : ℝ) * B.trace := by
  simp [pm_J_mul, Matrix.trace, Matrix.diag_apply, nsmul_eq_mul]

private theorem pm_contract_right {d : ℕ} (A : PmMat d) :
    (∑ i : Fin d, ∑ j : Fin d, (A * pmJ i j : PmMat d) i j) = (d : ℝ) * A.trace := by
  simp only [pm_mul_J, if_true, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum] <;> rfl

private def PmMatMoments {d : ℕ} (F : Cols d → PmMat d) : Prop :=
  ∀ a b, PmMoments (fun x => F x a b)

private theorem PmMatMoments.colMat {d : ℕ} : PmMatMoments (colMat (d := d)) :=
  PmMoments.entry

private theorem PmMatMoments.const {d : ℕ} (A : PmMat d) :
    PmMatMoments (fun _ : Cols d => A) := fun a b => PmMoments.const (A a b)

private theorem PmMatMoments.transpose {d : ℕ} {F : Cols d → PmMat d} (h : PmMatMoments F) :
    PmMatMoments (fun x => (F x).transpose) := fun a b => h b a

private theorem PmMatMoments.add {d : ℕ} {F G : Cols d → PmMat d}
    (hF : PmMatMoments F) (hG : PmMatMoments G) : PmMatMoments (fun x => F x + G x) :=
  fun a b => (hF a b).add (hG a b)

private theorem PmMatMoments.mul {d : ℕ} {F G : Cols d → PmMat d}
    (hF : PmMatMoments F) (hG : PmMatMoments G) : PmMatMoments (fun x => F x * G x) := by
  intro a b
  simp only [Matrix.mul_apply]
  exact PmMoments.sum fun k => (hF a k).mul (hG k b)

private theorem PmMatMoments.gram {d : ℕ} : PmMatMoments (gramM (d := d)) := by
  intro a b
  simp only [gramM_eq]
  exact (PmMatMoments.colMat.transpose.mul PmMatMoments.colMat) a b

private def PmDeriv {d : ℕ} (x : Cols d) (i j : Fin d) (F : Cols d → PmMat d) (D : PmMat d) : Prop :=
  ∀ a b, HasDerivAt (fun s => F (bump x i j s) a b) (D a b) 0

private theorem PmDeriv.colMat {d : ℕ} (x : Cols d) (i j : Fin d) :
    PmDeriv x i j colMat (pmJ i j) := fun a b => pm_deriv_entry x i j a b

private theorem PmDeriv.gram {d : ℕ} (x : Cols d) (i j : Fin d) :
    PmDeriv x i j gramM (pmJ j i * B301.colMat x + (B301.colMat x).transpose * pmJ i j) := by
  intro a b
  rw [Matrix.add_apply, pm_J_mul, pm_mul_J]
  exact pm_deriv_gram x i j a b

private theorem PmDeriv.mul {d : ℕ} {x : Cols d} {i j : Fin d}
    {F G : Cols d → PmMat d} {DF DG : PmMat d} (hF : PmDeriv x i j F DF)
    (hG : PmDeriv x i j G DG) :
    PmDeriv x i j (fun y => F y * G y) (DF * G x + F x * DG) := by
  intro a b
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hF a k).mul (hG k b))
  simpa only [Matrix.add_apply, Matrix.mul_apply, Pi.mul_apply, rsv_bump_zero,
    Finset.sum_add_distrib] using h

private theorem pm_trace_ibp {d : ℕ} {F : Cols d → PmMat d}
    {D : Fin d → Fin d → Cols d → PmMat d} (hF : PmMatMoments F)
    (hD : ∀ i j, PmMatMoments (D i j))
    (hDeriv : ∀ x i j, PmDeriv x i j F (D i j x)) :
    ∫ x, ((colMat x).transpose * F x).trace ∂gaussCols d =
      ∫ x, (∑ i, ∑ j, D i j x i j) ∂gaussCols d := by
  simp_rw [← pm_frob_trace]
  change ∫ x, (∑ i, ∑ j, x j i * F x i j) ∂gaussCols d = _
  rw [pm_integral_sum₂ (fun i j => (PmMoments.entry i j).mul (hF i j)),
    pm_integral_sum₂ (fun i j => hD i j i j)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    entry_ibp i j (fun x => hDeriv x i j i j)
      ((PmMoments.entry i j).mul (hF i j)).integrable (hD i j i j).integrable (hF i j).integrable

private theorem pm_trace_XXt {d : ℕ} (x : Cols d) :
    (colMat x * (colMat x).transpose).trace = (gramM x).trace := by
  rw [Matrix.trace_mul_comm, ← gramM_eq]

/-- `entry_ibp` with `F = (X M)_ij`: `E tr M² = (2d+1) E tr M`. -/
theorem trace_sq_moment (d : ℕ) :
    ∫ x, (gramM x ^ 2).trace ∂gaussCols d = (2 * d + 1) * (d : ℝ) ^ 2 := by
  let D (i j : Fin d) (x : Cols d) :=
    pmJ i j * gramM x + colMat x * pmJ j i * colMat x +
      colMat x * (colMat x).transpose * pmJ i j
  have hX : PmMatMoments (colMat (d := d)) := PmMatMoments.colMat
  have hD (i j : Fin d) : PmMatMoments (D i j) :=
    (((PmMatMoments.const (pmJ i j)).mul PmMatMoments.gram).add
      ((hX.mul (PmMatMoments.const (pmJ j i))).mul hX)).add
      ((hX.mul hX.transpose).mul (PmMatMoments.const (pmJ i j)))
  have hDeriv (x : Cols d) (i j : Fin d) :
      PmDeriv x i j (fun x => colMat x * gramM x) (D i j x) := by
    have h := (PmDeriv.colMat x i j).mul (PmDeriv.gram x i j)
    rw [show colMat x * (pmJ j i * colMat x + (colMat x).transpose * pmJ i j) =
      colMat x * pmJ j i * colMat x + colMat x * (colMat x).transpose * pmJ i j by
        rw [mul_add, Matrix.mul_assoc, Matrix.mul_assoc]] at h
    simpa only [D, add_assoc] using h
  have h := pm_trace_ibp (hX.mul PmMatMoments.gram) hD hDeriv
  have hL (x : Cols d) : (colMat x).transpose * (colMat x * gramM x) = gramM x ^ 2 := by
    rw [← Matrix.mul_assoc, ← gramM_eq, pow_two]
  have hR (x : Cols d) : (∑ i, ∑ j, D i j x i j) = (2 * d + 1) * (gramM x).trace := by
    simp only [D, Matrix.add_apply, Finset.sum_add_distrib, pm_contract_left, pm_contract_Jt,
      pm_contract_right, pm_trace_XXt, ← gramM_eq]
    ring
  simp_rw [hL, hR] at h
  rw [h, integral_const_mul, (trace_moments d).1]

/-- `entry_ibp` with `F = (X M²)_ij`: `E tr M³ = (2d+2) E tr M² + E (tr M)²`. -/
theorem trace_cube_moment (d : ℕ) :
    ∫ x, (gramM x ^ 3).trace ∂gaussCols d
      = (d : ℝ) ^ 2 * (5 * (d : ℝ) ^ 2 + 6 * d + 4) := by
  let D (i j : Fin d) (x : Cols d) :=
    pmJ i j * (gramM x * gramM x) +
      colMat x * pmJ j i * (colMat x * gramM x) +
      colMat x * (colMat x).transpose * pmJ i j * gramM x +
      colMat x * gramM x * pmJ j i * colMat x +
      colMat x * gramM x * (colMat x).transpose * pmJ i j
  have hX : PmMatMoments (colMat (d := d)) := PmMatMoments.colMat
  have hM : PmMatMoments (gramM (d := d)) := PmMatMoments.gram
  have hD (i j : Fin d) : PmMatMoments (D i j) := by
    have hJ := PmMatMoments.const (pmJ i j)
    have hJt := PmMatMoments.const (pmJ j i)
    exact ((((hJ.mul (hM.mul hM)).add ((hX.mul hJt).mul (hX.mul hM))).add
      (((hX.mul hX.transpose).mul hJ).mul hM)).add
      (((hX.mul hM).mul hJt).mul hX)).add (((hX.mul hM).mul hX.transpose).mul hJ)
  have hDeriv (x : Cols d) (i j : Fin d) :
      PmDeriv x i j (fun x => colMat x * (gramM x * gramM x)) (D i j x) := by
    have hM' := PmDeriv.gram x i j
    have h := (PmDeriv.colMat x i j).mul (hM'.mul hM')
    convert h using 1 <;> (dsimp [D]; noncomm_ring)
  have h := pm_trace_ibp (hX.mul (hM.mul hM)) hD hDeriv
  have hL (x : Cols d) :
      (colMat x).transpose * (colMat x * (gramM x * gramM x)) = gramM x ^ 3 := by
    rw [← Matrix.mul_assoc, ← gramM_eq]
    noncomm_ring
  have hR (x : Cols d) : (∑ i, ∑ j, D i j x i j) =
      (2 * d + 2) * (gramM x ^ 2).trace + (gramM x).trace ^ 2 := by
    have hGramT : (gramM x).transpose = gramM x := by
      rw [gramM_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
    have ht₁ : ((colMat x).transpose * (colMat x * gramM x)).trace = (gramM x ^ 2).trace := by
      rw [← Matrix.mul_assoc, ← gramM_eq, pow_two]
    have ht₂ : ((colMat x * gramM x).transpose * colMat x).trace = (gramM x ^ 2).trace := by
      rw [Matrix.transpose_mul, hGramT, Matrix.mul_assoc, ← gramM_eq, pow_two]
    have ht₃ : (colMat x * gramM x * (colMat x).transpose).trace = (gramM x ^ 2).trace := by
      rw [Matrix.trace_mul_cycle, ← gramM_eq, pow_two]
    simp only [D, Matrix.add_apply, Finset.sum_add_distrib, pm_contract_left, pm_contract_Jt,
      pm_contract_J, pm_contract_right, pm_trace_XXt, ht₁, ht₂, ht₃, ← pow_two]
    ring
  simp_rw [hL, hR] at h
  have hsq : PmMoments (fun x : Cols d => (gramM x ^ 2).trace) := by
    simp only [pow_two, Matrix.trace, Matrix.diag_apply]
    exact PmMoments.sum fun i => (hM.mul hM) i i
  have htrsq : Integrable (fun x : Cols d => (gramM x).trace ^ 2) (gaussCols d) := by
    simpa only [pow_two] using (pm_trace_moments.mul pm_trace_moments).integrable (d := d)
  rw [h, integral_add ((PmMoments.const _).mul hsq).integrable htrsq,
    integral_const_mul, trace_sq_moment, (trace_moments d).2]
  ring

private theorem pm_lamMax_eigenvalue {d : ℕ} (hd : 0 < d) (x : Cols d) :
    lamMax x ∈ spectrum ℝ (gramM x) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let T : E d →ₗ[ℝ] E d := Matrix.toEuclideanLin (gramM x)
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.posSemidef_gram ℝ x).isHermitian
  let L : E d →L[ℝ] E d := hT.toSelfAdjoint
  have hValue (c : E d) (hc : c ∈ Metric.sphere (0 : E d) 1) :
      L.rayleighQuotient c = ‖∑ j, c j • x j‖ ^ 2 := by
    have hn : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc
    have hGram : ⟪c, T c⟫ = ‖∑ j, c j • x j‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [← real_inner_self_eq_norm_sq]
      exact Matrix.star_dotProduct_gram_mulVec x (fun j => c j) (fun j => c j)
    change RCLike.re ⟪T c, c⟫ / ‖c‖ ^ 2 = _
    simpa [hn, real_inner_comm c (T c)] using hGram
  have hMax : (⨆ c : {c : E d // c ≠ 0}, L.rayleighQuotient c) = lamMax x := by
    rw [L.iSup_rayleigh_eq_iSup_rayleigh_sphere (by norm_num : (0 : ℝ) < 1)]
    unfold lamMax
    rw [sSup_image']
    congr 1
    funext c
    exact hValue c c.property
  have he := hT.hasEigenvalue_iSup_of_finiteDimensional
  change Module.End.HasEigenvalue T (⨆ c : {c : E d // c ≠ 0}, L.rayleighQuotient c) at he
  rw [hMax] at he
  rw [← Matrix.spectrum_toEuclideanLin]
  exact he.mem_spectrum

private theorem pm_trace_cube_eq {d : ℕ} (x : Cols d) :
    (gramM x ^ 3).trace = ∑ j, ((Matrix.posSemidef_gram ℝ x).1.eigenvalues j) ^ 3 := by
  let h := (Matrix.posSemidef_gram ℝ x).isHermitian
  let U := h.eigenvectorUnitary
  let D := Matrix.diagonal h.eigenvalues
  have hspec : gramM x = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa [U, D] using h.spectral_theorem
  have hPow : gramM x ^ 3 = Unitary.conjStarAlgAut ℝ _ U (D ^ 3) := by
    rw [map_pow, ← hspec]
  rw [hPow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]
  simp [D, Matrix.diagonal_pow]

theorem lamMax_cube_le {d : ℕ} (hd : 0 < d) (x : Cols d) :
    lamMax x ^ 3 ≤ (gramM x ^ 3).trace := by
  have h := Matrix.posSemidef_gram ℝ x
  have he := pm_lamMax_eigenvalue hd x
  rw [h.1.spectrum_real_eq_range_eigenvalues] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj, pm_trace_cube_eq]
  exact Finset.single_le_sum (f := fun k => (h.1.eigenvalues k) ^ 3)
    (fun k _ => pow_nonneg (h.eigenvalues_nonneg k) 3) (Finset.mem_univ j)

/-- **(h)** `‖W‖ = O_P(d^(1/3))`, cubed to avoid real powers. -/
theorem norm_tight : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ d ≥ 1,
    gaussCols d {x | K * d < (lamMax x / d) ^ 3} ≤ ENNReal.ofReal ε := by
  intro ε hε
  let K : ℝ := 15 / ε
  have hK : 0 < K := div_pos (by norm_num) hε
  refine ⟨K, hK, ?_⟩
  intro d hd
  let f (x : Cols d) : ℝ := (gramM x ^ 3).trace
  let A : Set (Cols d) := {x | K * (d : ℝ) ^ 4 ≤ f x}
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith only [hd₁]
  have hmoment : (∫ x, f x ∂gaussCols d) =
      (d : ℝ) ^ 2 * (5 * (d : ℝ) ^ 2 + 6 * d + 4) := trace_cube_moment d
  have hInt : Integrable f (gaussCols d) := by
    by_contra h
    have hz := integral_undef h
    rw [hmoment] at hz
    have hp : 0 < (d : ℝ) ^ 2 * (5 * (d : ℝ) ^ 2 + 6 * d + 4) := by positivity
    exact hp.ne' hz
  have hNonneg : 0 ≤ᵐ[gaussCols d] f := ae_of_all _ fun x => by
    change 0 ≤ (gramM x ^ 3).trace
    rw [pm_trace_cube_eq]
    exact Finset.sum_nonneg fun i _ =>
      pow_nonneg ((Matrix.posSemidef_gram ℝ x).eigenvalues_nonneg i) 3
  have hMomentLe : (∫ x, f x ∂gaussCols d) ≤ 15 * (d : ℝ) ^ 4 := by
    rw [hmoment]
    have h₁ : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) :=
      mul_nonneg hd₀.le (sub_nonneg.mpr hd₁)
    have h₂ : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hd₁)
    have h₃ : 0 ≤ (d : ℝ) ^ 2 * (6 * ((d : ℝ) * (d - 1)) + 4 * ((d + 1) * (d - 1))) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) h₁)
        (mul_nonneg (by norm_num) h₂))
    nlinarith only [h₃]
  have hMarkov : (K * (d : ℝ) ^ 4) * (gaussCols d).real A ≤ 15 * (d : ℝ) ^ 4 :=
    (mul_meas_ge_le_integral_of_nonneg hNonneg hInt _).trans hMomentLe
  have hKε : ε * (K * (d : ℝ) ^ 4) = 15 * (d : ℝ) ^ 4 := by
    dsimp [K]
    field_simp [hε.ne'] <;> ring
  have hA : (gaussCols d).real A ≤ ε := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h (mul_pos hK (pow_pos hd₀ 4))
    rw [hKε, mul_comm ((gaussCols d).real A)] at hlt
    exact (not_lt_of_ge hMarkov) hlt
  calc
    _ ≤ gaussCols d A := by
      apply measure_mono
      intro x hx
      change K * (d : ℝ) < (lamMax x / d) ^ 3 at hx
      rw [div_pow, lt_div_iff₀ (pow_pos hd₀ 3)] at hx
      have hscale : K * (d : ℝ) ^ 4 = K * d * (d : ℝ) ^ 3 := by ring
      exact hscale.le.trans (hx.le.trans (lamMax_cube_le (by omega) x))
    _ = ENNReal.ofReal ((gaussCols d).real A) := (ofReal_measureReal (μ := gaussCols d) (s := A)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hA

/-! ## Interface to the deterministic half -/

private theorem pm_output_rates (A B C : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hC : 0 < C) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ x : Cols d,
      lamMin x ≤ A / d → (lamMax x / d) ^ 3 ≤ B * d →
      etaSq x ≤ C * Real.log d / d →
      etaSq x ≤ r ∧ (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * etaSq x ≤ r ∧
        (lamMin x / d) * (lamMax x / d) ≤ r := by
  let L : ℝ := 2028 * C * B ^ 2 + 12 * C + A * B
  have hT : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / 12 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hT (max 1 (L / r))
  refine ⟨N, ?_⟩
  intro d hd x hmin hmax heta
  let t : ℝ := (d : ℝ) ^ (1 / 12 : ℝ)
  have ht : 1 ≤ t := (le_max_left _ _).trans (hN d hd)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have htD : t ^ 12 = (d : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  have hd₀ : (0 : ℝ) < d := by rw [← htD]; exact pow_pos ht₀ 12
  have hlog : Real.log d ≤ 12 * t := by
    have h := Real.log_le_rpow_div hd₀.le (by norm_num : (0 : ℝ) < 1 / 12)
    change Real.log d ≤ t / (1 / 12) at h
    linarith only [h]
  have hlog₀ : 0 ≤ Real.log d := Real.log_nonneg (by rw [← htD]; exact one_le_pow₀ ht)
  have hL : L ≤ r * t := by
    have h := (le_max_right 1 (L / r)).trans (hN d hd)
    simpa only [mul_comm r t] using (div_le_iff₀ hr).mp h
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hBcube : B ≤ B ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (by decide : 1 ≤ 3)
  have hW : lamMax x / d ≤ B * t ^ 4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    calc
      _ ≤ B * d := hmax
      _ ≤ B ^ 3 * d := mul_le_mul_of_nonneg_right hBcube hd₀.le
      _ = (B * t ^ 4) ^ 3 := by rw [← htD]; ring
  have hW₀ : 0 ≤ lamMax x / d := by
    apply div_nonneg _ hd₀.le
    apply Real.sSup_nonneg
    rintro _ ⟨c, _, rfl⟩
    exact sq_nonneg _
  have hη : etaSq x ≤ (12 * C) / t ^ 11 := by
    refine heta.trans ?_
    calc
      C * Real.log d / d ≤ C * (12 * t) / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le) hd₀.le
      _ = (12 * C) / t ^ 11 := by rw [← htD]; field_simp [ht₀.ne'] <;> ring
  have hrate {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) :
      a / t ^ k ≤ r := by
    calc
      a / t ^ k ≤ a / t :=
        div_le_div_of_nonneg_left ha ht₀ (by
          simpa only [pow_one] using pow_le_pow_right₀ ht hk)
      _ ≤ r := (div_le_iff₀ ht₀).mpr (haL.trans hL)
  refine ⟨hη.trans (hrate (by decide) (by positivity) ?_), ?_, ?_⟩
  · dsimp [L]
    have h₁ : 0 ≤ 2028 * C * B ^ 2 := by positivity
    have h₂ : 0 ≤ A * B := mul_nonneg hA.le hB₀.le
    linarith only [h₁, h₂]
  · have hlog' : 1 + Real.log d ≤ 13 * t := by linarith only [ht, hlog]
    have hfactor : (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 ≤
        (13 * t) ^ 2 * (B * t ^ 4) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hlog' 2)
        (pow_le_pow_left₀ hW₀ hW 2) (sq_nonneg _) (sq_nonneg _)
    calc
      _ ≤ (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * ((12 * C) / t ^ 11) :=
        mul_le_mul_of_nonneg_left hη (by positivity)
      _ ≤ (13 * t) ^ 2 * (B * t ^ 4) ^ 2 * ((12 * C) / t ^ 11) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = (2028 * C * B ^ 2) / t := by field_simp [ht₀.ne'] <;> ring
      _ ≤ r := by
        rw [← pow_one t]
        apply hrate (by decide) (by positivity)
        dsimp [L]
        have h₁ : 0 ≤ 12 * C := by positivity
        have h₂ : 0 ≤ A * B := by positivity
        linarith only [h₁, h₂]
  · have hm : lamMin x / d ≤ A / t ^ 24 := by
      calc
        _ ≤ (A / d) / d := div_le_div_of_nonneg_right hmin hd₀.le
        _ = A / t ^ 24 := by rw [← htD]; field_simp [ht₀.ne'] <;> ring
    calc
      _ ≤ A / t ^ 24 * (lamMax x / d) := mul_le_mul_of_nonneg_right hm hW₀
      _ ≤ A / t ^ 24 * (B * t ^ 4) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = A * B / t ^ 20 := by field_simp [ht₀.ne'] <;> ring
      _ ≤ r := by
        apply hrate (by decide) (by positivity)
        dsimp [L]
        have h₁ : 0 ≤ 2028 * C * B ^ 2 := by positivity
        have h₂ : 0 ≤ 12 * C := by positivity
        linarith only [h₁, h₂]

/-- The whole probability output in one statement. `lamMin/d`, `lamMax/d` are `l₁(W)`, `‖W‖`.
The factor `(1 + log d)²` leaves room for the dyadic bound `‖K‖ ≤ ⌈log₂ d⌉ ‖W‖`. -/
theorem probability_output : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧
    ∀ r > (0 : ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀,
      gaussCols d {x | ¬ (LinearIndependent ℝ x ∧ GapAmb δ x ∧
        (∀ j, |‖x j‖ ^ 2 / d - 1| ≤ r) ∧ etaSq x ≤ r ∧
        (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * etaSq x ≤ r ∧
        (lamMin x / d) * (lamMax x / d) ≤ r)} ≤ ENNReal.ofReal ε := by
  intro ε hε
  let q : ℝ := min 1 (ε / 5)
  have hq : 0 < q := lt_min zero_lt_one (div_pos hε (by norm_num))
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hqε : 5 * q ≤ ε := by
    have h := min_le_right (1 : ℝ) (ε / 5)
    change q ≤ ε / 5 at h
    linarith only [h]
  let δ : ℝ := q ^ 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 / 2 := by
    have hs := pow_le_pow_left₀ hq.le hq₁ 2
    rw [one_pow] at hs
    dsimp [δ]
    linarith only [hs]
  have hδq : √(2 * δ) = q := by
    have heq : 2 * δ = q ^ 2 := by dsimp [δ]; ring
    rw [heq, Real.sqrt_sq hq.le]
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro r hr
  obtain ⟨A, hA, N₁, hN₁⟩ := lamMin_tight q hq
  obtain ⟨K, hK, hKtail⟩ := norm_tight q hq
  obtain ⟨C, hC, N₂, hN₂⟩ := etaSq_tight q hq
  have hdiag := (diag_tendsto hr).eventually_lt_const (ENNReal.ofReal_pos.mpr hq)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hdiag
  let B : ℝ := max 1 K
  obtain ⟨N₄, hN₄⟩ := pm_output_rates A B C hA (le_max_left _ _) hC r hr
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)), ?_⟩
  intro d hd
  have hd₂ : 2 ≤ d := by omega
  have hLI : gaussCols d {x | ¬ LinearIndependent ℝ x} = 0 := by
    apply ae_iff.mp
    exact (gaussCols_ae_det_ne_zero d).mono fun x hx => (linearIndependent_iff_det x).mpr hx
  let S : Fin 5 → Set (Cols d) := ![
    {x | ¬ GapAmb δ x},
    {x | ∃ j, r ≤ |‖x j‖ ^ 2 / d - 1|},
    {x | A / d < lamMin x},
    {x | B * d < (lamMax x / d) ^ 3},
    {x | C * Real.log d / d < etaSq x}]
  have hS (i : Fin 5) : gaussCols d (S i) ≤ ENNReal.ofReal q := by
    fin_cases i
    · simpa [S, hδq] using gap_bound hd₂ hδ hδ₁
    · exact (hN₃ d (by omega)).le
    · exact hN₁ d (by omega)
    · refine (measure_mono ?_).trans (hKtail d (by omega))
      intro x hx
      exact (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Nat.cast_nonneg d)).trans_lt hx
    · exact hN₂ d (by omega)
  calc
    _ ≤ gaussCols d ({x | ¬ LinearIndependent ℝ x} ∪ ⋃ i, S i) := by
      apply measure_mono
      intro x hx
      by_contra h
      have hLIx : LinearIndependent ℝ x := by
        by_contra hh
        exact h (Or.inl hh)
      have hg (i : Fin 5) : x ∉ S i := fun hi =>
        h (Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩))
      have hgap : GapAmb δ x := by simpa [S] using hg 0
      have hdiagx (j : Fin d) : |‖x j‖ ^ 2 / d - 1| ≤ r := by
        by_contra! hj
        exact hg 1 ⟨j, hj.le⟩
      have hmin := le_of_not_gt (show ¬ A / d < lamMin x from hg 2)
      have hmax := le_of_not_gt (show ¬ B * d < (lamMax x / d) ^ 3 from hg 3)
      have heta := le_of_not_gt (show ¬ C * Real.log d / d < etaSq x from hg 4)
      obtain ⟨hη, hp, hm⟩ := hN₄ d (by omega) x hmin hmax heta
      exact hx ⟨hLIx, hgap, hdiagx, hη, hp, hm⟩
    _ ≤ ∑ i, gaussCols d (S i) := by
      exact (measure_union_le _ _).trans (by
        rw [hLI, zero_add]
        exact measure_iUnion_fintype_le (gaussCols d) S)
    _ ≤ ∑ _i : Fin 5, ENNReal.ofReal q := Finset.sum_le_sum fun i _ => hS i
    _ = ENNReal.ofReal (5 * q) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hqε

end

end B301
