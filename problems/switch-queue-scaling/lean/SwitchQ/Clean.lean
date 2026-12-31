import SwitchQ.Prob
import SwitchQ.Sched

/-! # The clean-up queues -/

open Finset MeasureTheory

namespace SwitchQ

variable {n : ℕ}

lemma exists_mm (C : E n → ℕ) : ∃ M : Finset (E n), IsMatching M ∧ (∀ e ∈ M, 0 < C e) ∧
    ∀ e, 0 < C e → ∃ e' ∈ M, e.1 = e'.1 ∨ e.2 = e'.2 := by
  classical
  obtain ⟨M, hM, h⟩ := exists_max_image
    ({M | IsMatching M ∧ ∀ e ∈ M, 0 < C e} : Finset (Finset (E n))) card ⟨∅, by simp [IsMatching]⟩
  simp only [mem_filter, mem_univ, true_and] at hM h
  refine ⟨M, hM.1, hM.2, fun e he => ?_⟩
  by_contra hcon
  push Not at hcon
  have hne : e ∉ M := fun hh => (hcon e hh).1 rfl
  have := h (insert e M) ⟨?_, ?_⟩
  · rw [card_insert_of_notMem hne] at this; omega
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · rfl
    · have := hcon b hb; tauto
    · have := hcon a ‹a ∈ M›
      rcases hab with hab | hab
      · exact absurd hab.symm this.1
      · exact absurd hab.symm this.2
    · exact hM.1 a ha b hb hab
  · intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact he
    · exact hM.2 a ha

/-- A maximal matching of the waiting packets. -/
noncomputable def mm (C : E n → ℕ) : Finset (E n) := (exists_mm C).choose
lemma mm_match (C : E n → ℕ) : IsMatching (mm C) := (exists_mm C).choose_spec.1
lemma mm_pos (C : E n → ℕ) : ∀ e ∈ mm C, 0 < C e := (exists_mm C).choose_spec.2.1
lemma mm_max (C : E n → ℕ) : ∀ e, 0 < C e → ∃ e' ∈ mm C, e.1 = e'.1 ∨ e.2 = e'.2 :=
  (exists_mm C).choose_spec.2.2

/-- One service step. -/
noncomputable def nx (C : E n → ℕ) : E n → ℕ := fun e => C e - if e ∈ mm C then 1 else 0

lemma nx_add (C : E n → ℕ) (e) : nx C e + (if e ∈ mm C then 1 else 0) = C e := by
  unfold nx; split_ifs with h
  · have := mm_pos C e h; omega
  · rfl

/-- The number of packets. -/
def sz (C : E n → ℕ) : ℕ := ∑ e, C e

/-- The potential. -/
def Wp (C : E n → ℕ) : ℕ := ∑ v, deg C v ^ 2 + 2 * sz C

lemma sum_deg_mul (x : E n → ℕ) (g : Fin n ⊕ Fin n → ℕ) :
    ∑ v, deg x v * g v = ∑ e, x e * (g (lf e) + g (rt e)) := by
  rw [Fintype.sum_sum_type]
  simp_rw [mul_add]
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · exact sum_congr rfl fun i _ => by simp only [deg, Sum.elim_inl]; rw [sum_mul]
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp only [deg, Sum.elim_inr]; rw [sum_mul]

lemma sum_deg_nat (x : E n → ℕ) : ∑ v, deg x v = 2 * sz x := by
  rw [sum_deg, smul_eq_mul]; rfl

lemma Wp_nx (C : E n → ℕ) : Wp (nx C) + 2 * sz C ≤ Wp C := by
  let I : E n → ℕ := fun e => if e ∈ mm C then 1 else 0
  have h1 : ∀ v, deg (nx C) v + deg I v = deg C v := fun v => by
    rw [← deg_add]; congr 1; funext e; exact nx_add C e
  have hI : ∀ v, deg I v ≤ 1 := by
    intro v
    rw [deg_eq, ← card_filter, card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    refine mm_match C a ha.2 b hb.2 ?_
    rcases ha.1 with h | h <;> rcases hb.1 with h' | h' <;> rw [h] at h' <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;> tauto
  have h2 : sz C ≤ ∑ v, deg C v * deg I v := by
    rw [sum_deg_mul]
    refine sum_le_sum fun e _ => ?_
    rcases Nat.eq_zero_or_pos (C e) with h | h
    · simp [h]
    · refine Nat.le_mul_of_pos_right _ ?_
      obtain ⟨e', he', hh⟩ := mm_max C e h
      have hIe : I e' = 1 := if_pos he'
      rcases hh with hh | hh
      · have : I e' ≤ deg I (lf e) := by
          rw [deg_eq]; exact single_le_sum (f := I) (fun _ _ => Nat.zero_le _) (by simp [At, hh])
        omega
      · have : I e' ≤ deg I (rt e) := by
          rw [deg_eq]; exact single_le_sum (f := I) (fun _ _ => Nat.zero_le _) (by simp [At, hh])
        omega
  have h3 : ∑ v, deg I v = 2 * sz I := sum_deg_nat I
  have h4 : sz (nx C) + sz I = sz C := by
    unfold sz; rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => nx_add C e
  have h5 : ∑ v, deg (nx C) v ^ 2 + 2 * ∑ v, deg C v * deg I v = ∑ v, deg C v ^ 2 + ∑ v, deg I v := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← h1 v]
    have := hI v
    interval_cases (deg I v) <;> ring
  unfold Wp; omega

lemma sz_nx (C : E n → ℕ) : sz (nx C) ≤ sz C := sum_le_sum fun _ _ => Nat.sub_le _ _

lemma sz_iter (s : ℕ) (C : E n → ℕ) : sz (nx^[s] C) ≤ sz C := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => rw [Function.iterate_succ_apply']; exact (sz_nx _).trans ih

lemma Wp_iter (s : ℕ) (C : E n → ℕ) : Wp (nx^[s] C) + 2 * s * sz (nx^[s] C) ≤ Wp C := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have h1 := Wp_nx (nx^[s] C)
    have h2 := sz_nx (nx^[s] C)
    nlinarith

lemma Wp_add (C R : E n → ℕ) : Wp (fun e => C e + R e) ≤
    Wp C + 2 * ∑ v, deg C v * deg R v + 2 * ∑ v, deg R v ^ 2 := by
  have h1 : 2 * sz R ≤ ∑ v, deg R v ^ 2 := by
    rw [← sum_deg_nat]
    refine sum_le_sum fun v _ => ?_
    rcases Nat.eq_zero_or_pos (deg R v) with h | h
    · simp [h]
    · nlinarith
  have h2 : sz (fun e => C e + R e) = sz C + sz R := sum_add_distrib
  have h3 : ∑ v, deg (fun e => C e + R e) v ^ 2 =
      ∑ v, deg C v ^ 2 + 2 * ∑ v, deg C v * deg R v + ∑ v, deg R v ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [deg_add]; ring
  unfold Wp; rw [h2, h3]; omega

section
variable {Y : Type} (b0 S0 J : ℕ) (Rb : (ℕ → E n → Y) → E n → ℕ)

/-- The clean-up queue at the start of base block `τ`. -/
noncomputable def Cq : ℕ → (ℕ → E n → Y) → E n → ℕ
  | 0, _ => 0
  | τ + 1, ω => fun e => nx^[S0] (Cq τ ω) e +
      if 2 ^ J ∣ τ + 1 then Rb (sh (τ / 2 ^ J * (2 ^ J * b0)) ω) e else 0

variable {b0 S0 J Rb} (hRb : Loc (2 ^ J * b0) Rb)
include hRb

lemma block_end {τ : ℕ} (h : 2 ^ J ∣ τ + 1) :
    τ / 2 ^ J * (2 ^ J * b0) + 2 ^ J * b0 = (τ + 1) * b0 := by
  have h1 := succ_div_pow τ J
  rw [if_pos h] at h1
  have h2 := Nat.div_mul_cancel h
  rw [h1] at h2
  calc _ = (τ / 2 ^ J + 1) * 2 ^ J * b0 := by ring
    _ = _ := by rw [h2]

lemma Cq_loc' (τ : ℕ) : Loc (τ / 2 ^ J * (2 ^ J * b0)) (Cq b0 S0 J Rb τ) := by
  induction τ with
  | zero => intro _ _ _; rfl
  | succ τ ih =>
    intro ω ω' hh
    have e1 := succ_div_pow τ J
    by_cases h : 2 ^ J ∣ τ + 1
    · rw [if_pos h] at e1
      have e2 : (τ + 1) / 2 ^ J * (2 ^ J * b0) = τ / 2 ^ J * (2 ^ J * b0) + 2 ^ J * b0 := by
        rw [e1]; ring
      rw [e2] at hh
      have h1 := ih ω ω' fun t ht => hh t (by omega)
      have h2 : Rb (sh (τ / 2 ^ J * (2 ^ J * b0)) ω) = Rb (sh (τ / 2 ^ J * (2 ^ J * b0)) ω') :=
        hRb.shift (τ / 2 ^ J * (2 ^ J * b0)) ω ω' hh
      funext e; simp only [Cq, h1, h2]
    · rw [if_neg h, add_zero] at e1
      rw [e1] at hh
      have h1 := ih ω ω' hh
      funext e; simp only [Cq, h1, if_neg h]

lemma Cq_loc (τ : ℕ) : Loc (τ * b0) (Cq b0 S0 J Rb τ) :=
  (Cq_loc' hRb τ).mono (by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

variable [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] (ν : E n → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]

/-- Drift of the clean-up queue, summed over base blocks. -/
theorem clean_drift (hmean : ∀ v, ∫ ω, ((deg (Rb ω) v : ℕ) : ℝ) ∂(Pr ν) ≤ 2 ^ J * S0 / 64) {β : ℝ}
    (hβ : 2 * ∑ v, ∫ ω, ((deg (Rb ω) v : ℕ) : ℝ) ^ 2 ∂(Pr ν) ≤ β) (τ : ℕ) :
    ∫ ω, (Wp (Cq b0 S0 J Rb τ ω) : ℝ) ∂(Pr ν) +
      (τ % 2 ^ J : ℕ) * S0 * ∫ ω, (sz (Cq b0 S0 J Rb τ ω) : ℝ) ∂(Pr ν) +
      S0 * ∑ i ∈ range τ, ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb i ω)) : ℝ) ∂(Pr ν) ≤ (τ / 2 ^ J : ℕ) * β := by
  induction τ with
  | zero => simp [Cq, Wp, sz, deg_eq]
  | succ τ ih =>
    set C := Cq b0 S0 J Rb τ with hC
    have hCl : Loc (τ / 2 ^ J * (2 ^ J * b0)) C := Cq_loc' hRb τ
    let G : (ℕ → E n → Y) → E n → ℕ := fun ω => nx^[S0] (C ω)
    have hGl : Loc (τ / 2 ^ J * (2 ^ J * b0)) G := hCl.comp fun a => nx^[S0] a
    have iL : ∀ {k : ℕ} {f : (ℕ → E n → Y) → ℕ}, Loc k f → Integrable (fun ω => (f ω : ℝ)) (Pr ν) :=
      fun h => (h.comp fun a : ℕ => (a : ℝ)).integrable ν
    have iWC := iL (hCl.comp Wp)
    have iWG := iL (hGl.comp Wp)
    have iC := iL (hCl.comp sz)
    have iG := iL (hGl.comp sz)
    have h1 : ∫ ω, (Wp (G ω) : ℝ) ∂(Pr ν) + 2 * S0 * ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν) ≤
        ∫ ω, (Wp (C ω) : ℝ) ∂(Pr ν) := by
      rw [← integral_const_mul]
      refine (integral_add iWG (iG.const_mul _)).symm.le.trans
        (integral_mono (iWG.add (iG.const_mul _)) iWC fun ω => ?_)
      have := Wp_iter S0 (C ω)
      exact_mod_cast this
    have h2 : ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν) ≤ ∫ ω, (sz (C ω) : ℝ) ∂(Pr ν) :=
      integral_mono iG iC fun ω => Nat.cast_le.2 (sz_iter S0 (C ω))
    have hg0 : 0 ≤ ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν) := integral_nonneg fun ω => Nat.cast_nonneg _
    have hS : (0:ℝ) ≤ S0 := Nat.cast_nonneg _
    have hp : 0 < 2 ^ J := by positivity
    rw [sum_range_succ, mul_add]
    set Sg := (S0:ℝ) * ∑ i ∈ range τ, ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb i ω)) : ℝ) ∂(Pr ν)
    set r := τ % 2 ^ J with hr
    have h3 : (r:ℝ) * S0 * ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν) ≤ r * S0 * ∫ ω, (sz (C ω) : ℝ) ∂(Pr ν) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hdm := Nat.div_add_mod τ (2 ^ J)
    have hdm' := Nat.div_add_mod (τ + 1) (2 ^ J)
    have hrl := Nat.mod_lt τ hp
    by_cases hd : 2 ^ J ∣ τ + 1
    · have e1 := succ_div_pow τ J
      rw [if_pos hd] at e1
      have e2 : (τ + 1) % 2 ^ J = 0 := Nat.mod_eq_zero_of_dvd hd
      have e3 : r + 1 = 2 ^ J := by
        rw [e1, e2] at hdm'; rw [mul_add] at hdm'; omega
      set j := τ / 2 ^ J * (2 ^ J * b0) with hj
      let B : (ℕ → E n → Y) → E n → ℕ := fun ω => Rb (sh j ω)
      have hBl : Loc (j + 2 ^ J * b0) B := hRb.shift j
      have e4 : ∀ ω, Cq b0 S0 J Rb (τ + 1) ω = fun e => G ω e + B ω e := by
        intro ω; funext e; simp only [Cq, if_pos hd]; rfl
      -- the batch is independent of the queue
      have iR : ∀ v, Integrable (fun ω => ((deg (B ω) v : ℕ) : ℝ) ^ 2) (Pr ν) := fun v =>
        ((hBl.comp fun a => ((deg a v : ℕ) : ℝ) ^ 2)).integrable ν
      have hlG : ∀ v, Loc j fun ω => ((deg (G ω) v : ℕ) : ℝ) := fun v => hGl.comp fun a => ((deg a v : ℕ) : ℝ)
      have hlR : ∀ v, Loc (2 ^ J * b0) fun ω => ((deg (Rb ω) v : ℕ) : ℝ) := fun v =>
        hRb.comp fun a => ((deg a v : ℕ) : ℝ)
      have iGB : ∀ v, Integrable (fun ω => ((deg (G ω) v : ℕ) : ℝ) * ((deg (B ω) v : ℕ) : ℝ)) (Pr ν) := fun v =>
        (((hlG v).mono (Nat.le_add_right j _)).comp₂ (hBl.comp fun a => ((deg a v : ℕ) : ℝ)) (· * ·)).integrable ν
      have h5 : ∫ ω, (Wp (Cq b0 S0 J Rb (τ + 1) ω) : ℝ) ∂(Pr ν) ≤ ∫ ω, (Wp (G ω) : ℝ) ∂(Pr ν) +
          2 * ∑ v, ∫ ω, ((deg (G ω) v : ℕ) : ℝ) * ((deg (B ω) v : ℕ) : ℝ) ∂(Pr ν) +
          2 * ∑ v, ∫ ω, ((deg (B ω) v : ℕ) : ℝ) ^ 2 ∂(Pr ν) := by
        rw [← integral_finset_sum _ fun v _ => iGB v, ← integral_finset_sum _ fun v _ => iR v,
          ← integral_const_mul, ← integral_const_mul]
        have i1 := (integrable_finset_sum univ fun v _ => iGB v).const_mul 2
        have i2 := (integrable_finset_sum univ fun v _ => iR v).const_mul 2
        have e5 := integral_add (iWG.add i1) i2
        have e6 := integral_add iWG i1
        simp only [Pi.add_apply] at e5
        rw [← e6, ← e5]
        refine integral_mono (iL (Cq_loc' hRb (τ + 1) |>.comp Wp)) ((iWG.add i1).add i2) fun ω => ?_
        simp only [Pi.add_apply, e4]
        have := Wp_add (G ω) (B ω)
        exact_mod_cast this
      have h6 : ∀ v, ∫ ω, ((deg (G ω) v : ℕ) : ℝ) * ((deg (B ω) v : ℕ) : ℝ) ∂(Pr ν) ≤
          (∫ ω, ((deg (G ω) v : ℕ) : ℝ) ∂(Pr ν)) * (2 ^ J * S0 / 64) := by
        intro v
        have e5 : ∫ ω, ((deg (G ω) v : ℕ) : ℝ) * ((deg (B ω) v : ℕ) : ℝ) ∂(Pr ν) = _ :=
          integral_mul_sh ν (hlG v) (hlR v)
        rw [e5]
        exact mul_le_mul_of_nonneg_left (hmean v) (integral_nonneg fun ω => Nat.cast_nonneg _)
      have h7 : ∑ v, ∫ ω, ((deg (G ω) v : ℕ) : ℝ) ∂(Pr ν) = 2 * ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν) := by
        rw [← integral_finset_sum _ fun v _ => (hlG v).integrable ν, ← integral_const_mul]
        congr 1; funext ω
        exact_mod_cast sum_deg_nat (G ω)
      have h8 : ∀ v, ∫ ω, ((deg (B ω) v : ℕ) : ℝ) ^ 2 ∂(Pr ν) = ∫ ω, ((deg (Rb ω) v : ℕ) : ℝ) ^ 2 ∂(Pr ν) :=
        fun v => integral_sh ν (f := fun ω => ((deg (Rb ω) v : ℕ) : ℝ) ^ 2) ((hlR v).comp (· ^ 2))
      have h9 := sum_le_sum fun v (_ : v ∈ univ) => h6 v
      rw [← sum_mul, h7] at h9
      simp_rw [h8] at h5
      simp only [e1, e2]
      push_cast
      change _ + _ + (Sg + S0 * ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν)) ≤ _
      have e7 : (r:ℝ) + 1 = 2 ^ J := by exact_mod_cast e3
      set g := ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν)
      have h10 : (r:ℝ) * S0 * g + S0 * g = 2 ^ J * S0 * g := by rw [← e7]; ring
      have h11 : 0 ≤ 2 ^ J * S0 * g := by positivity
      push_cast at hβ
      linarith
    · have e1 := succ_div_pow τ J
      rw [if_neg hd, add_zero] at e1
      have e3 : (τ + 1) % 2 ^ J = r + 1 := by rw [e1] at hdm'; omega
      have e4 : ∀ ω, Cq b0 S0 J Rb (τ + 1) ω = G ω := by
        intro ω; funext e; simp only [Cq, if_neg hd, add_zero]; rfl
      simp only [e4, e1, e3]
      push_cast
      change _ + _ + (Sg + S0 * ∫ ω, (sz (G ω) : ℝ) ∂(Pr ν)) ≤ _
      linarith

/-- The time average of a clean-up queue. -/
theorem clean_cost (hS0 : 0 < S0) (hmean : ∀ v, ∫ ω, ((deg (Rb ω) v : ℕ) : ℝ) ∂(Pr ν) ≤ 2 ^ J * S0 / 64) {β : ℝ}
    (hβ : 2 * ∑ v, ∫ ω, ((deg (Rb ω) v : ℕ) : ℝ) ^ 2 ∂(Pr ν) ≤ β) (τ : ℕ) :
    ∑ i ∈ range τ, ∫ ω, (sz (Cq b0 S0 J Rb i ω) : ℝ) ∂(Pr ν) ≤ τ * (β / (2 ^ J * S0) + n * S0 / 64) := by
  have iL : ∀ {k : ℕ} {f : (ℕ → E n → Y) → ℕ}, Loc k f → Integrable (fun ω => (f ω : ℝ)) (Pr ν) :=
    fun h => (h.comp fun a : ℕ => (a : ℝ)).integrable ν
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  -- the size of a batch
  have hsz : ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) ≤ n * (2 ^ J * S0 / 64) := by
    have i1 : ∀ v, Integrable (fun ω => ((deg (Rb ω) v : ℕ) : ℝ)) (Pr ν) := fun v =>
      (hRb.comp fun a => ((deg a v : ℕ) : ℝ)).integrable ν
    have e1 : 2 * ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) = ∑ v, ∫ ω, ((deg (Rb ω) v : ℕ) : ℝ) ∂(Pr ν) := by
      rw [← integral_finset_sum _ fun v _ => i1 v, ← integral_const_mul]
      congr 1; funext ω
      exact_mod_cast (sum_deg_nat (Rb ω)).symm
    have h := sum_le_sum fun v (_ : v ∈ univ) => hmean v
    rw [← e1] at h
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have h1 := clean_drift hRb ν hmean hβ τ
  have h0 : 0 ≤ ∫ ω, (Wp (Cq b0 S0 J Rb τ ω) : ℝ) ∂(Pr ν) := integral_nonneg fun _ => Nat.cast_nonneg _
  have h0' : 0 ≤ ((τ % 2 ^ J : ℕ) : ℝ) * S0 * ∫ ω, (sz (Cq b0 S0 J Rb τ ω) : ℝ) ∂(Pr ν) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => Nat.cast_nonneg _)
  have h2 : ∀ τ, ∑ i ∈ range τ, ∫ ω, (sz (Cq b0 S0 J Rb i ω) : ℝ) ∂(Pr ν) ≤
      ∑ i ∈ range τ, ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb i ω)) : ℝ) ∂(Pr ν) +
        (τ / 2 ^ J : ℕ) * ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) := by
    have key : ∀ τ, ∑ i ∈ range (τ + 1), ∫ ω, (sz (Cq b0 S0 J Rb i ω) : ℝ) ∂(Pr ν) ≤
        ∑ i ∈ range τ, ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb i ω)) : ℝ) ∂(Pr ν) +
        (τ / 2 ^ J : ℕ) * ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) := by
      intro τ
      induction τ with
      | zero => simp [Cq, sz]
      | succ τ ih =>
        rw [sum_range_succ, sum_range_succ (fun i => ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb i ω)) : ℝ) ∂(Pr ν))]
        have e1 := succ_div_pow τ J
        have h3 : ∫ ω, (sz (Cq b0 S0 J Rb (τ + 1) ω) : ℝ) ∂(Pr ν) ≤
            ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb τ ω)) : ℝ) ∂(Pr ν) +
              (if 2 ^ J ∣ τ + 1 then 1 else 0 : ℕ) * ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) := by
          have hl := hRb.comp sz
          have e2 : ∫ ω, (sz (Rb (sh (τ / 2 ^ J * (2 ^ J * b0)) ω)) : ℝ) ∂(Pr ν) = ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) :=
            integral_sh ν (f := fun ω => (sz (Rb ω) : ℝ)) (hl.comp fun a : ℕ => (a:ℝ))
          have i1 := iL ((Cq_loc' (S0 := S0) hRb τ).comp fun a => sz (nx^[S0] a))
          have i2 := iL (hl.shift (τ / 2 ^ J * (2 ^ J * b0)))
          rw [← e2, ← integral_const_mul]
          have e3 := integral_add i1 (i2.const_mul ((if 2 ^ J ∣ τ + 1 then 1 else 0 : ℕ) : ℝ))
          rw [← e3]
          refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).le
          simp only [Cq, sz]
          rw [sum_add_distrib]
          split_ifs <;> simp
        rw [e1]
        push_cast at h3 ⊢
        rw [add_mul]
        linarith
    intro τ
    rcases Nat.eq_zero_or_pos τ with rfl | h
    · simp
    · obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
      refine (key t).trans ?_
      have h4 : (0:ℝ) ≤ ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) := integral_nonneg fun _ => Nat.cast_nonneg _
      have h5 : ((t / 2 ^ J : ℕ) : ℝ) ≤ ((t + 1) / 2 ^ J : ℕ) := by
        exact_mod_cast Nat.div_le_div_right (Nat.le_succ t)
      rw [sum_range_succ]
      have h6 : 0 ≤ ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb t ω)) : ℝ) ∂(Pr ν) := integral_nonneg fun _ => Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h5 h4]
  -- batches are small compared with the service
  have h3 := h2 τ
  set A := ∑ i ∈ range τ, ∫ ω, (sz (nx^[S0] (Cq b0 S0 J Rb i ω)) : ℝ) ∂(Pr ν)
  set kk : ℝ := ((τ / 2 ^ J : ℕ) : ℝ) with hkk
  have hk1 : 2 ^ J * kk ≤ τ := by
    rw [hkk]; exact_mod_cast Nat.mul_div_le τ (2 ^ J)
  have hk0 : 0 ≤ kk := Nat.cast_nonneg _
  have hs : (0:ℝ) < S0 := by exact_mod_cast hS0
  have hp : (0:ℝ) < 2 ^ J := by positivity
  have h4 : S0 * A ≤ kk * β := by linarith
  have h5 : A ≤ τ * (β / (2 ^ J * S0)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc A * (2 ^ J * S0) = 2 ^ J * (S0 * A) := by ring
      _ ≤ 2 ^ J * (kk * β) := mul_le_mul_of_nonneg_left h4 hp.le
      _ = (2 ^ J * kk) * β := by ring
      _ ≤ τ * β := mul_le_mul_of_nonneg_right hk1 hβ0
  have h6 : kk * ∫ ω, (sz (Rb ω) : ℝ) ∂(Pr ν) ≤ τ * (n * S0 / 64) := by
    calc _ ≤ kk * (n * (2 ^ J * S0 / 64)) := mul_le_mul_of_nonneg_left hsz hk0
      _ = (2 ^ J * kk) * (n * S0 / 64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk1 (by positivity)
  rw [mul_add]; linarith

end
end SwitchQ
