/-
Step M2, first part: the spectral projection of `W` on two eigenvalues, as a Lagrange polynomial in
`W` whose coefficients are measurable functions of the ordered eigenvalues.
-/
import GaussianE3
import B301Sharp.Model

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The matrix `B = X/√d`, so that `gram (bmat x) = wmat x`. -/
noncomputable def bmat (x : Fin d → Fin d → ℝ) : Mat := (1 / √d : ℝ) • mat x

lemma gram_bmat (x : Fin d → Fin d → ℝ) : gram (bmat x) = wmat x := rfl

/-! ### The ordered eigenvalues -/

lemma gEig_eq_specL (B : Mat) (k : Fin d) : gEig B k = B301Sharp.specL (gram B) k.rev := by
  rw [B301Sharp.specL_of_herm (isHermitian_gram B)]; rfl

lemma gEig_act {V : Mat} (hV : V * Vᵀ = 1) (x : Fin d → Fin d → ℝ) :
    gEig (bmat (act V x)) = gEig (bmat x) := by
  funext k
  rw [gEig_eq_specL, gEig_eq_specL, gram_bmat, gram_bmat, wmat_act,
    B301Sharp.specL_conj (mul_eq_one_comm.1 hV)]

lemma measurable_gEig (k : Fin d) : Measurable fun x : Fin d → Fin d → ℝ => gEig (bmat x) k := by
  simp only [gEig_eq_specL, gram_bmat]
  have h : Measurable fun x : Fin d → Fin d → ℝ => fun i j => wmat x i j :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => em_wmat i j
  exact (measurable_pi_apply k.rev).comp (B301Sharp.measurable_specL.comp h)

/-! ### Products of linear factors in `W` -/

/-- `∏_{j ∈ T} c_j (g - b_j)`. -/
def pfn (T : Finset (Fin d)) (c b : Fin d → ℝ) (g : ℝ) : ℝ := ∏ j ∈ T, c j * (g - b j)

lemma specFn_lin (B : Mat) (c b : ℝ) :
    specFn B (fun g => c * (g - b)) = c • (gram B - b • (1 : Mat)) := by
  have h : specFn B (fun _ => b) = b • (1 : Mat) := by
    have := specFn_smul B b fun _ => 1
    simp only [mul_one] at this
    rw [this, specFn_one]
  rw [specFn_smul B c fun g => g - b, ← specFn_sub B (fun g => g) fun _ => b, specFn_id, h]

lemma specFn_pfn_insert (B : Mat) {T : Finset (Fin d)} {j : Fin d} (hj : j ∉ T) (c b : Fin d → ℝ) :
    specFn B (pfn (insert j T) c b)
      = (c j • (gram B - b j • (1 : Mat))) * specFn B (pfn T c b) := by
  rw [← specFn_lin, specFn_mul]
  congr 1
  funext g
  rw [pfn, Finset.prod_insert hj, pfn]

lemma specFn_pfn_empty (B : Mat) (c b : Fin d → ℝ) : specFn B (pfn ∅ c b) = 1 := by
  rw [← specFn_one B]; congr 1

lemma em_pfn (T : Finset (Fin d)) {c b : (Fin d → Fin d → ℝ) → Fin d → ℝ} (hc : EV c) (hb : EV b) :
    EM fun x => specFn (bmat x) (pfn T (c x) (b x)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [specFn_pfn_empty]; exact em_const 1
  | insert j T hj ih =>
    simp only [specFn_pfn_insert _ hj]
    refine EM.mul (fun i k => ?_) ih
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, gram_bmat]
    exact (hc j).mul ((em_wmat i k).sub ((hb j).mul_const _))

lemma pfn_act (T : Finset (Fin d)) (c b : Fin d → ℝ) {V : Mat} (hV : V * Vᵀ = 1)
    (x : Fin d → Fin d → ℝ) : specFn (bmat (act V x)) (pfn T c b)
      = V * specFn (bmat x) (pfn T c b) * Vᵀ := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [specFn_pfn_empty, specFn_pfn_empty, Matrix.mul_one, hV]
  | insert j T hj ih =>
    rw [specFn_pfn_insert _ hj, specFn_pfn_insert _ hj, ih, gram_bmat, gram_bmat, wmat_act]
    have e : c j • (V * wmat x * Vᵀ - b j • (1 : Mat))
        = V * (c j • (wmat x - b j • (1 : Mat))) * Vᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hV]
    rw [e]
    calc _ = V * (c j • (wmat x - b j • (1 : Mat))) * (Vᵀ * V) * specFn (bmat x) (pfn T c b) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.1 hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma pfn_mulVec (T : Finset (Fin d)) (c b : Fin d → ℝ) (B : Mat) {u : Fin d → ℝ} {g : ℝ}
    (hu : gram B *ᵥ u = g • u) : specFn B (pfn T c b) *ᵥ u = pfn T c b g • u := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [specFn_pfn_empty, one_mulVec, pfn, Finset.prod_empty, one_smul]
  | insert j T hj ih =>
    rw [specFn_pfn_insert _ hj, ← mulVec_mulVec, ih, mulVec_smul, smul_mulVec, sub_mulVec, hu,
      smul_mulVec, one_mulVec, ← sub_smul, smul_smul, smul_smul, pfn, pfn, Finset.prod_insert hj]
    congr 1; ring

/-! ### The projection on eigenvalues `i` and `j` -/

/-- Lagrange polynomial: `1` at `s_i`, `0` at the other `s_k`. -/
noncomputable def lag (s : Fin d → ℝ) (i : Fin d) : ℝ → ℝ :=
  pfn (Finset.univ.erase i) (fun k => (s i - s k)⁻¹) s

lemma lag_apply {s : Fin d → ℝ} (hs : Function.Injective s) (i k : Fin d) :
    lag s i (s k) = if k = i then 1 else 0 := by
  rw [lag, pfn]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun j hj => inv_mul_cancel₀ ?_
    exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (hs h).symm
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ k⟩) (by simp)

/-- The projection on the eigenvectors `i` and `j` of `W` (when the spectrum is simple). -/
noncomputable def qpair (i j : Fin d) (x : Fin d → Fin d → ℝ) : Mat :=
  specFn (bmat x) (lag (gEig (bmat x)) i)
    + if i = j then 0 else specFn (bmat x) (lag (gEig (bmat x)) j)

lemma em_lag (i : Fin d) : EM fun x : Fin d → Fin d → ℝ =>
    specFn (bmat x) (lag (gEig (bmat x)) i) :=
  em_pfn _ (c := fun x k => (gEig (bmat x) i - gEig (bmat x) k)⁻¹) (b := fun x => gEig (bmat x))
    (fun k => ((measurable_gEig i).sub (measurable_gEig k)).inv) measurable_gEig

lemma em_qpair (i j : Fin d) : EM (qpair i j) := by
  refine EM.add (em_lag i) ?_
  by_cases h : i = j
  · simp only [h, if_true]; exact em_const 0
  · simp only [h, if_false]; exact em_lag j

lemma qpair_act (i j : Fin d) (V : Mat) (hV : V * Vᵀ = 1) (x : Fin d → Fin d → ℝ) :
    qpair i j (act V x) = V * qpair i j x * Vᵀ := by
  rw [qpair, qpair, gEig_act hV, lag, lag, pfn_act _ _ _ hV, pfn_act _ _ _ hV, Matrix.mul_add,
    Matrix.add_mul]
  split_ifs <;> simp

lemma qpair_eq (i j : Fin d) (x : Fin d → Fin d → ℝ) :
    qpair i j x = specFn (bmat x) fun g => lag (gEig (bmat x)) i g
      + if i = j then 0 else lag (gEig (bmat x)) j g := by
  rw [qpair]
  split_ifs with h
  · simp only [add_zero]
  · rw [specFn_add]

lemma frobSq_qpair_le (i j : Fin d) {x : Fin d → Fin d → ℝ}
    (hs : Function.Injective (gEig (bmat x))) : frobSq (qpair i j x) ≤ 2 := by
  rw [frobSq_eq_trace, qpair_eq, specFn_transpose, specFn_mul, trace_specFn]
  calc _ ≤ ∑ k : Fin d, ((if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [lag_apply hs, lag_apply hs]
        by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : i = j <;>
          simp_all
    _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]; norm_num

lemma qpair_left (i j : Fin d) {x : Fin d → Fin d → ℝ} (hs : Function.Injective (gEig (bmat x)))
    {u : Fin d → ℝ} (hu : gram (bmat x) *ᵥ u = gEig (bmat x) i • u) : qpair i j x *ᵥ u = u := by
  have h : ∀ k, specFn (bmat x) (lag (gEig (bmat x)) k) *ᵥ u = (if i = k then (1 : ℝ) else 0) • u :=
    fun k => by rw [← lag_apply hs k i]; exact pfn_mulVec _ _ _ _ hu
  rw [qpair, add_mulVec, h, if_pos rfl, one_smul]
  split_ifs with h1
  · rw [zero_mulVec, add_zero]
  · rw [h, if_neg h1, zero_smul, add_zero]

lemma qpair_right (i j : Fin d) {x : Fin d → Fin d → ℝ} (hs : Function.Injective (gEig (bmat x)))
    {v : Fin d → ℝ} (hv : gram (bmat x) *ᵥ v = gEig (bmat x) j • v) : qpair i j x *ᵥ v = v := by
  by_cases h1 : i = j
  · subst h1; exact qpair_left i i hs hv
  have h : ∀ k, specFn (bmat x) (lag (gEig (bmat x)) k) *ᵥ v = (if j = k then (1 : ℝ) else 0) • v :=
    fun k => by rw [← lag_apply hs k j]; exact pfn_mulVec _ _ _ _ hv
  rw [qpair, add_mulVec, h, if_neg (Ne.symm h1), zero_smul, if_neg h1, h, if_pos rfl, one_smul,
    zero_add]

/-! ### Simple spectrum, almost surely -/

open B301Sharp (eigO OGrp ordPos mW Wp gaussN gramS specL) in
/-- The eigenvalues of `W` are almost surely distinct. -/
theorem simple_ae : colLaw d {x | ¬ Function.Injective (gEig (bmat x))} = 0 := by
  classical
  set C : Set (Fin d → Fin d → ℝ) := {M | ¬ Function.Injective (specL (Matrix.of M))} with hC
  have hCm : MeasurableSet C := by
    have e : C = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
        {M : Fin d → Fin d → ℝ | specL (Matrix.of M) i = specL (Matrix.of M) j} := by
      ext M
      simp only [hC, Set.mem_setOf_eq, Function.Injective, Set.mem_iUnion]
      push Not
      exact ⟨fun ⟨a, b, h, h'⟩ => ⟨a, b, h', h⟩, fun ⟨a, b, h, h'⟩ => ⟨a, b, h', h⟩⟩
    rw [e]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp B301Sharp.measurable_specL)
        ((measurable_pi_apply j).comp B301Sharp.measurable_specL)
  have h1 : eigO d (mW ⁻¹' C) = 0 := by
    have h0 : eigO d {q | ¬ q.1 ∈ ordPos d} = 0 := ae_iff.1 B301Sharp.ae_ordPos_fst
    refine measure_mono_null (t := {q | ¬ q.1 ∈ ordPos d}) (fun q hq => ?_) h0
    intro ho
    refine hq ?_
    set P : Mat := (q.2 : Mat)ᵀ with hP
    have hPP : Pᵀ * P = 1 := by rw [hP, transpose_transpose]; exact mul_eq_one_comm.1 (B301Sharp.ogrp_left q.2)
    set c : ℝ := (d : ℝ)⁻¹
    have hW : (Matrix.of (mW q) : Mat) = P * diagonal (fun i => c * q.1 i) * Pᵀ := by
      have h2 : (diagonal (fun i => c * q.1 i) : Mat) = c • diagonal q.1 := by
        rw [← diagonal_smul]; rfl
      rw [h2, hP, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]; rfl
    have hsp : specL (diagonal (fun i => c * q.1 i) : Mat) = fun i => c * q.1 i.rev := by
      refine B301Sharp.specL_eq_of_charpoly (isHermitian_diagonal _) (fun i j hij => ?_) ?_
      · exact mul_le_mul_of_nonneg_left (ho.1.monotone (Fin.rev_le_rev.2 hij)) (by positivity)
      · rw [charpoly_diagonal]
        exact (Equiv.prod_comp Fin.revPerm fun i => Polynomial.X - Polynomial.C (c * q.1 i)).symm
    rw [hW, B301Sharp.specL_conj hPP, hsp]
    intro i j hij
    have hd : 0 < d := i.pos
    have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hd.ne')
    exact Fin.rev_injective (ho.1.injective (mul_left_cancel₀ hc hij))
  rw [B301Sharp.eigO_mW hCm] at h1
  have hm : Measurable fun G : Fin d → Fin d → ℝ => fun i j : Fin d =>
      (d : ℝ)⁻¹ * gramS G i j := by
    simp only [B301Sharp.gramS_apply]
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    fun_prop
  rw [← B301Sharp.map_swapG] at h1
  have h2 := (Measure.map_apply B301Sharp.measurable_swapG (hm hCm)).symm.trans h1
  refine measure_mono_null (fun x hx => ?_) h2
  have e : (fun i j : Fin d => (d : ℝ)⁻¹ * gramS (fun i l => x l i) i j) = fun i j => wmat x i j := by
    funext i j
    rw [B301Sharp.gramS_apply, wmat, gram_scaled]
    simp only [dotProduct]
    ring
  change ¬ Function.Injective (specL (Matrix.of
    (fun i j : Fin d => (d : ℝ)⁻¹ * gramS (fun i l => x l i) i j)))
  rw [e]
  intro h
  refine hx fun i j hij => ?_
  rw [gEig_eq_specL, gEig_eq_specL] at hij
  exact Fin.rev_injective (h hij)

end B301

#print axioms B301.simple_ae
