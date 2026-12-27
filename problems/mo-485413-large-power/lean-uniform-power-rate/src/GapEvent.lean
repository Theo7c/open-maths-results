/-
Step M3, conclusion: the gap condition (G6), in the form `EventGap` used by
`../lean-blocks/GaussianSix.lean`, fails with probability `O(1/d)`.
-/
import GapLink
import GapProb
import GaussianSix

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open B301Sharp (eigO OGrp ordPos tl sumR Sb eb thr badM mDev mTilde Wp mW BS gapP Xb gaussN gramS)
open scoped ENNReal NNReal

/-- The constant `H = 2·10⁷·17860` of `EventGap`. -/
noncomputable def cH : ℝ := 2 * 10 ^ 7 * 17860

lemma cH_pos : 0 < cH := by unfold cH; norm_num

/-- What holds outside the exceptional set, for `B = X/√d`: `X` is invertible, `0 < g₁ < g₂`,
`g₂ ≤ 72/√d`, and the gap condition. -/
def GapGood {d : ℕ} (k₁ k₂ : Fin d) (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < gEig B k₁ ∧ gEig B k₁ < gEig B k₂ ∧ gEig B k₂ ≤ 72 / √d ∧
    2 * 10 ^ 7 * (gEig B k₁ * (17860 * fro (zPert B))) * ∑ k, gEig B k₁ / gEig B k
      ≤ 1 - gEig B k₁ / gEig B k₂

lemma isUnit_det_of_gEig {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {k₁ : Fin d}
    (hk₁ : (k₁ : ℕ) = 0) (h : 0 < gEig B k₁) : IsUnit B.det := by
  have h1 : ∀ k, 0 < gEig B k := fun k => h.trans_le (gEig_mono B (by
    rw [Fin.le_def, hk₁]; exact Nat.zero_le _))
  obtain ⟨e, he⟩ := exists_relabel B
  have h2 : (gram Bᵀ).det ≠ 0 := by
    rw [(isHermitian_gram Bᵀ).det_eq_prod_eigenvalues]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    rw [he k]
    exact (h1 _).ne'
  rw [gram, det_mul, transpose_transpose] at h2
  exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul h2)

variable {m : ℕ}

/-- **Deterministic part of M3.** -/
theorem gapGood_of_notMem {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)}
    (hm : 1 ≤ m) (hp : p ∉ badM cH m) (ho : p.1 ∈ ordPos (m + 1 + 1 + 1))
    {B : Matrix (Fin (m + 1 + 1 + 1)) (Fin (m + 1 + 1 + 1)) ℝ} (hB : gram B = Wp p) :
    GapGood 0 1 B := by
  have hD0 := B301Sharp.dpos (m + 1)
  have hD1 : (1 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hN : ¬ ∃ i, 36 * ((m + 1 + 1 + 1 : ℕ) : ℝ) < p.1 i := fun h => hp (Or.inl h)
  have hBS : tl p.1 ∈ BS (m + 1) := fun i => not_lt.1 fun h => hN ⟨i.succ, h⟩
  have hgap : ¬ (1 - thr cH (tl p.1) p.2) * tl p.1 0 ≤ p.1 0 :=
    fun h => hp (Or.inr (Or.inl ⟨hBS, h⟩))
  have hR : sumR (tl p.1) ≤ √((m + 1 + 1 + 1 : ℕ) : ℝ) :=
    not_lt.1 fun h => hp (Or.inr (Or.inr ⟨ho, h⟩))
  have hb := B301Sharp.tl_ordPos ho
  have hR0 := B301Sharp.sumR_nonneg hb
  have h01 : p.1 0 < tl p.1 0 := ho.1 (Fin.succ_pos 0)
  have h0 : 0 < p.1 0 := ho.2 0
  have hb0 : 0 < tl p.1 0 := hb.2 0
  have hsec := B301Sharp.second_BS hm hb hBS
  set P : Matrix (Fin (m + 1 + 1 + 1)) (Fin (m + 1 + 1 + 1)) ℝ := (p.2 : Matrix _ _ ℝ)ᵀ with hP
  set e : Fin (m + 1 + 1 + 1) → ℝ := fun i => p.1 i / ((m + 1 + 1 + 1 : ℕ) : ℝ) with he
  have hPP : Pᵀ * P = 1 := by rw [hP, transpose_transpose]; exact B301Sharp.ogrp_right p.2
  have hPP' : P * Pᵀ = 1 := mul_eq_one_comm.1 hPP
  have hW : gram B = P * diagonal e * Pᵀ := by
    have h1 : diagonal e = ((m + 1 + 1 + 1 : ℕ) : ℝ)⁻¹ • diagonal p.1 := by
      rw [← diagonal_smul]; congr 1; funext i; simp only [he, Pi.smul_apply, smul_eq_mul]; ring
    rw [hB, Wp, h1, hP, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
  have he0 : ∀ i, 0 < e i := fun i => div_pos (ho.2 i) hD0
  have hem : Monotone e := fun i j hij => div_le_div_of_nonneg_right (ho.1.monotone hij) hD0.le
  have hg := gEig_of_diag B P hPP hW hem
  have e1 : e 1 = tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := rfl
  -- the sum
  have hsum : ∑ k, e 0 / e k ≤ Sb (tl p.1) := by
    have hq : ∀ k, e 0 / e k = p.1 0 / p.1 k := fun k => by
      simp only [he]; exact div_div_div_cancel_right₀ hD0.ne' _ _
    simp only [hq]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, div_self h0.ne']
    unfold Sb B301Sharp.sumR
    have h2 : p.1 0 / p.1 (Fin.succ 0) ≤ 1 := (div_le_one hb0).2 h01.le
    have h3 : ∑ i : Fin (m + 1), p.1 0 / p.1 i.succ.succ ≤
        ∑ j : Fin (m + 1), tl p.1 0 / tl p.1 j.succ :=
      Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right h01.le (ho.2 _).le
    linarith
  have hsum0 : 0 ≤ ∑ k, e 0 / e k := Finset.sum_nonneg fun k _ => (div_pos (he0 0) (he0 k)).le
  have hS1 : 1 ≤ Sb (tl p.1) := by unfold Sb; linarith
  -- the trace
  have htr : (gram B).trace / ((m + 1 + 1 + 1 : ℕ) : ℝ) - 1 = mDev p.1 := by
    rw [hB, Wp, trace_smul, B301Sharp.trace_conj, mDev, smul_eq_mul]
    field_simp
  have hmt : |mDev p.1| ≤ |mTilde (tl p.1)| + tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
    have e2 : mDev p.1 = mTilde (tl p.1) +
        -((tl p.1 0 - p.1 0) / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) := by
      unfold B301Sharp.mTilde B301Sharp.mDev
      rw [Fin.sum_univ_succ p.1]
      change (p.1 0 + ∑ i, tl p.1 i) / _ - 1 = (tl p.1 0 + ∑ i, tl p.1 i) / _ - 1 + _
      ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      div_le_div_iff₀ (by positivity) hD0]
    have h2 := mul_le_mul_of_nonneg_right (by linarith : tl p.1 0 - p.1 0 ≤ tl p.1 0) hD0.le
    exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hb0.le)
  -- the perturbation
  have hxi := B301Sharp.xi_le_X0 (Nat.succ_pos _) (e := e) (i₀ := 0) (l' := e 1) hPP hPP' he0
    (hem (Fin.zero_le _)) fun i hi => hem (Fin.one_le_of_ne_zero hi)
  have hXb : B301Sharp.X0 P e 0 (e 1) = Xb (tl p.1) p.2 := B301Sharp.X0_eq_Xb p.1 p.2
  rw [hXb] at hxi
  have hF := fro_zPert_le B P hPP hW he0 0
  rw [htr] at hF
  have hF2 : e 0 * fro (zPert B) ≤ eb (tl p.1) p.2 * Sb (tl p.1) := by
    have h4 : |mDev p.1| * ∑ k, e 0 / e k ≤ |mDev p.1| * Sb (tl p.1) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    have h5 : |Xb (tl p.1) p.2| ≤ |Xb (tl p.1) p.2| * Sb (tl p.1) :=
      le_mul_of_one_le_right (abs_nonneg _) hS1
    have h6 : |Xb (tl p.1) p.2| + |mDev p.1| ≤ eb (tl p.1) p.2 := by
      have h7 : 0 < tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := div_pos hb0 hD0
      unfold eb
      rw [abs_of_pos h7]
      linarith
    have h8 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ Sb (tl p.1))
    linarith [le_abs_self (Xb (tl p.1) p.2)]
  have hthr : thr cH (tl p.1) p.2 < 1 - e 0 / e 1 := by
    have h9 : e 0 / e 1 = p.1 0 / tl p.1 0 := div_div_div_cancel_right₀ hD0.ne' _ _
    rw [h9, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hb0]
    exact not_le.1 hgap
  have heb := B301Sharp.eb_nonneg (tl p.1) p.2
  unfold GapGood
  rw [hg]
  refine ⟨he0 0, div_lt_div_of_pos_right h01 hD0, ?_, ?_⟩
  · have hr : 0 < √((m + 1 + 1 + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hD0
    rw [e1, div_le_div_iff₀ hD0 hr]
    have hrr : √((m + 1 + 1 + 1 : ℕ) : ℝ) * √((m + 1 + 1 + 1 : ℕ) : ℝ) =
      ((m + 1 + 1 + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hD0.le
    have h10 := mul_le_mul_of_nonneg_right (hsec.trans (mul_le_mul_of_nonneg_left hR
      (by norm_num : (0 : ℝ) ≤ 72))) hr.le
    rw [mul_assoc, hrr] at h10
    exact h10
  · refine le_trans ?_ hthr.le
    have h11 : 2 * 10 ^ 7 * (e 0 * (17860 * fro (zPert B))) * ∑ k, e 0 / e k =
        cH * ((e 0 * fro (zPert B)) * ∑ k, e 0 / e k) := by unfold cH; ring
    rw [h11, thr, mul_assoc cH (eb (tl p.1) p.2)]
    refine mul_le_mul_of_nonneg_left ?_ cH_pos.le
    have h12 : (e 0 * fro (zPert B)) * ∑ k, e 0 / e k ≤
        (eb (tl p.1) p.2 * Sb (tl p.1)) * Sb (tl p.1) :=
      mul_le_mul hF2 hsum hsum0 (mul_nonneg heb (by linarith))
    have h13 : Sb (tl p.1) ^ 2 ≤ Sb (tl p.1) ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
    have h14 := mul_le_mul_of_nonneg_left h13 heb
    linarith

/-! ### Transfer to the Gaussian matrix -/

/-- If the event `p` holds for every `x` whose matrix `W` is `Wp q`, `q ∉ Z`, then `p` fails with
probability at most `eigO Z`. Nothing is assumed about the measurability of `p`. -/
theorem colLaw_le_eigO {d : ℕ} {Z : Set ((Fin d → ℝ) × OGrp d)} (hZ : MeasurableSet Z)
    {p : Matrix (Fin d) (Fin d) ℝ → Prop}
    (h : ∀ q ∉ Z, q.1 ∈ ordPos d → ∀ B : Matrix (Fin d) (Fin d) ℝ, gram B = Wp q → p B) :
    colLaw d {x | ¬ p ((1 / √d : ℝ) • mat x)} ≤ eigO d Z := by
  set K : Set ((Fin d → ℝ) × OGrp d) := Zᶜ ∩ Prod.fst ⁻¹' ordPos d with hK
  have hKm : MeasurableSet K :=
    hZ.compl.inter (measurable_fst (B301Sharp.measurableSet_ordPos d))
  have h0 : eigO d Kᶜ ≤ eigO d Z := by
    refine measure_mono_ae ?_
    filter_upwards [B301Sharp.ae_ordPos_fst] with q hq hqK
    by_contra hqZ
    exact hqK ⟨hqZ, hq⟩
  refine le_trans (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) h0
  obtain ⟨K', hsub, hcomp, hlt⟩ := hKm.exists_isCompact_lt_add (measure_ne_top (eigO d) K)
    (ε := (ε : ℝ≥0∞)) (ENNReal.coe_ne_zero.2 hε.ne')
  have hC : MeasurableSet (mW '' K') := (hcomp.image B301Sharp.continuous_mW).measurableSet
  let g : (Fin d → Fin d → ℝ) → Fin d → Fin d → ℝ := fun x i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l
  have hg : Measurable g := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact (Finset.measurable_fun_sum _ fun l _ =>
      ((measurable_pi_apply l).comp (measurable_pi_apply i)).mul
        ((measurable_pi_apply l).comp (measurable_pi_apply j))).const_mul _
  have h1 : eigO d K' ≤ colLaw d (g ⁻¹' (mW '' K')) := by
    refine (measure_mono (Set.subset_preimage_image mW K')).trans
      ((B301Sharp.eigO_mW hC).trans ?_).le
    have e2 := (congrArg (fun ν : Measure (Fin d → Fin d → ℝ) => ν (g ⁻¹' (mW '' K')))
      (B301Sharp.map_swapG (d := d))).symm.trans
        (Measure.map_apply B301Sharp.measurable_swapG (hg hC))
    refine Eq.trans (congrArg _ ?_) e2.symm
    ext G
    change (fun i j => (d : ℝ)⁻¹ * gramS G i j) ∈ mW '' K' ↔ _
    simp only [B301Sharp.gramS_apply]
    exact Iff.rfl
  have h2 : {x | ¬ p ((1 / √d : ℝ) • mat x)} ⊆ (g ⁻¹' (mW '' K'))ᶜ := by
    intro x hx hxg
    obtain ⟨q, hq, hqe⟩ := hxg
    refine hx (h q (hsub hq).1 (hsub hq).2 _ ?_)
    ext i j
    have h3 : Wp q i j = (d : ℝ)⁻¹ * ∑ l, x i l * x j l := congrFun (congrFun hqe i) j
    rw [h3, gram, mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h4 : (1 / √d : ℝ) * (1 / √d) = (d : ℝ)⁻¹ := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), one_div]
    rw [← h4]
    simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul, mat, of_apply]
    ring
  refine (measure_mono h2).trans ?_
  rw [prob_compl_eq_one_sub (hg hC), prob_compl_eq_one_sub hKm]
  refine (tsub_le_tsub_left h1 1).trans ?_
  rw [tsub_le_iff_right]
  have h5 : (1 : ℝ≥0∞) ≤ 1 - eigO d K + eigO d K := le_tsub_add
  refine h5.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (hlt.le.trans (le_of_eq (add_comm _ _)))

/-- `C = 5·10²⁴ H² + 68`. -/
noncomputable def cGap : ℝ := 5 * 10 ^ 24 * cH ^ 2 + 68

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Step M3.** For `X` with independent standard Gaussian entries and every `d ≥ 16`: outside
probability `C/d`, with `B = X/√d`: `0 < g₁ < g₂ ≤ 72/√d` and the gap condition holds. -/
theorem gaussian_gapGood {d : ℕ} {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : IsGaussianMatrix X P)
    (hd : 16 ≤ d) {k₁ k₂ : Fin d} (hk₁ : (k₁ : ℕ) = 0) (hk₂ : (k₂ : ℕ) = 1) :
    P {ω | ¬ GapGood k₁ k₂ ((1 / √d : ℝ) • X ω)} ≤ ENNReal.ofReal (cGap / d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 + 1 + 1 := ⟨d - 3, by omega⟩
  obtain rfl : k₁ = 0 := Fin.ext hk₁
  obtain rfl : k₂ = 1 := Fin.ext (by rw [hk₂]; rfl)
  refine (gaussian_transfer hX fun Y => GapGood 0 1 ((1 / √(m + 1 + 1 + 1 : ℕ) : ℝ) • Y)).trans ?_
  refine (colLaw_le_eigO (B301Sharp.measurableSet_badM cH m) (p := GapGood 0 1)
    fun q hq ho B hB => gapGood_of_notMem (by omega) hq ho hB).trans ?_
  exact B301Sharp.prob_badM (by omega) cH_pos.le

/-- **Step M3 in the form assumed by `gaussian_section_six`.** -/
theorem gaussian_eventGap {d : ℕ} {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : IsGaussianMatrix X P)
    (hd : 16 ≤ d) {k₁ k₂ : Fin d} (hk₁ : (k₁ : ℕ) = 0) (hk₂ : (k₂ : ℕ) = 1) :
    P {ω | ¬ EventGap k₁ k₂ (X ω)} ≤ ENNReal.ofReal (cGap / d) :=
  (measure_mono (t := {ω | ¬ GapGood k₁ k₂ ((1 / √d : ℝ) • X ω)}) fun ω hω => by
    intro h
    exact hω ⟨h.2.1, h.2.2.2⟩).trans (gaussian_gapGood hX hd hk₁ hk₂)

end B301

#print axioms B301.gaussian_gapGood
#print axioms B301.gaussian_eventGap
