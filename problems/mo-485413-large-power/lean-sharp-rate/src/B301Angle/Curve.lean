/- One-variable elimination: if `R(w,t)` is a polynomial and `R(e^{2iθ}, ·)` is not the zero
polynomial for any `θ ∈ Z`, `Z` null, then the real `t` with `R(e^{2iθ}, t) = 0` for some
`θ ∈ Z` form a null set. No densities and no branches of the curve are needed: near a point
where some `t`-derivative is nonzero, `t` is a Lipschitz function of `θ`. -/
import Mathlib

open MeasureTheory Set Filter Topology Polynomial

namespace B301Angle

/-- If the first coordinate is a Lipschitz function of the second on `A`, null sets go to null
sets. -/
lemma null_fst_of_lipschitz {A : Set (ℝ × ℝ)} {K : NNReal}
    (h : ∀ x ∈ A, ∀ y ∈ A, |x.1 - y.1| ≤ K * |x.2 - y.2|)
    (h0 : volume (Prod.snd '' A) = 0) : volume (Prod.fst '' A) = 0 := by
  classical
  let f : ℝ → ℝ := fun s => if hs : ∃ t, (t, s) ∈ A then hs.choose else 0
  have hf : ∀ x ∈ A, f x.2 = x.1 := by
    intro x hx
    have hs : ∃ t, (t, x.2) ∈ A := ⟨x.1, hx⟩
    have h1 : f x.2 = hs.choose := dif_pos hs
    have h2 := h _ hs.choose_spec x hx
    simp only [sub_self, abs_zero, mul_zero] at h2
    rw [h1]
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))
  have hL : LipschitzOnWith K f (Prod.snd '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hf x hx, hf y hy, Real.dist_eq, Real.dist_eq]
    exact h x hx y hy
  have himg : f '' (Prod.snd '' A) = Prod.fst '' A := by
    rw [image_image]
    exact image_congr hf
  have h1 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, h0, mul_zero, himg] at h1
  exact le_antisymm h1 zero_le

/-- The unit circle parametrised by twice the angle. -/
noncomputable def circ (θ : ℝ) : ℂ := Complex.exp (2 * θ * Complex.I)

lemma contDiff_evalEval (P : ℂ[X][X]) :
    ContDiff ℝ 1 fun q : ℝ × ℝ => P.evalEval (circ q.2) (q.1 : ℂ) := by
  have hc : ContDiff ℝ 1 fun q : ℝ × ℝ => circ q.2 := by
    unfold circ
    have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ => (q.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact ((contDiff_const.mul h1).mul contDiff_const).cexp
  have ht : ContDiff ℝ 1 fun q : ℝ × ℝ => (q.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hcoef : ∀ p : ℂ[X], ContDiff ℝ 1 fun q : ℝ × ℝ => p.eval (circ q.2) := by
    intro p
    simp only [Polynomial.eval_eq_sum_range]
    exact ContDiff.sum fun i _ => contDiff_const.mul (hc.pow i)
  have he : (fun q : ℝ × ℝ => P.evalEval (circ q.2) (q.1 : ℂ)) = fun q : ℝ × ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval (circ q.2) * (q.1 : ℂ) ^ i := by
    funext q
    rw [Polynomial.evalEval, Polynomial.eval_eq_sum_range (p := P), Polynomial.eval_finsetSum]
    simp only [eval_mul, eval_pow, eval_C]
  rw [he]
  exact ContDiff.sum fun i _ => (hcoef _).mul (ht.pow i)

lemma hasDerivAt_evalEval (P : ℂ[X][X]) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.evalEval w (s : ℂ)) ((derivative P).evalEval w (t : ℂ)) t := by
  have h := ((P.map (evalRingHom w)).hasDerivAt (t : ℂ)).comp_ofReal
  rw [derivative_map, map_evalRingHom_eval] at h
  simpa only [map_evalRingHom_eval] using h

/-- Local step: zeros with nonzero `t`-derivative. -/
lemma null_simple (P : ℂ[X][X]) {Z : Set ℝ} (hZ : volume Z = 0) :
    volume {t : ℝ | ∃ θ ∈ Z, P.evalEval (circ θ) (t : ℂ) = 0 ∧
      (derivative P).evalEval (circ θ) (t : ℂ) ≠ 0} = 0 := by
  set g : ℝ × ℝ → ℂ := fun q => P.evalEval (circ q.2) (q.1 : ℂ) with hg
  set W : Set (ℝ × ℝ) := {q | q.2 ∈ Z ∧ g q = 0 ∧
    (derivative P).evalEval (circ q.2) (q.1 : ℂ) ≠ 0} with hW
  have key : ∀ x ∈ W, ∃ U ∈ 𝓝[W] x, volume (Prod.fst '' (W ∩ U)) = 0 := by
    rintro ⟨t₀, θ₀⟩ ⟨-, -, hne⟩
    have hs : HasStrictFDerivAt g (fderiv ℝ g (t₀, θ₀)) (t₀, θ₀) :=
      (contDiff_evalEval P).contDiffAt.hasStrictFDerivAt (by simp)
    set L := fderiv ℝ g (t₀, θ₀)
    set a : ℂ := (derivative P).evalEval (circ θ₀) (t₀ : ℂ) with ha
    have hLa : L (1, 0) = a := by
      have h1 : HasDerivAt (fun s : ℝ => (s, θ₀)) ((1 : ℝ), (0 : ℝ)) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ θ₀)
      have h2 : HasDerivAt (fun s : ℝ => g (s, θ₀)) (L (1, 0)) t₀ :=
        HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s : ℝ => (s, θ₀)) t₀ hs.hasFDerivAt h1
      exact h2.unique (hasDerivAt_evalEval P (circ θ₀) t₀)
    have hapos : 0 < ‖a‖ := norm_pos_iff.2 hne
    set c : ℝ := ‖a‖ / 2 with hc
    have hcpos : 0 < c := by positivity
    have hev := hs.isLittleO.def hcpos
    rw [nhds_prod_eq] at hev
    obtain ⟨U, hU, hUs⟩ := (Filter.eventually_prod_self_iff'.1 hev)
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
    set K : NNReal := ⟨(‖L (0, 1)‖ + c) / c, by positivity⟩ with hK
    refine null_fst_of_lipschitz (K := K) ?_ ?_
    · rintro x ⟨hxW, hxU⟩ y ⟨hyW, hyU⟩
      have h1 := hUs x hxU y hyU
      have hx0 : g x = 0 := hxW.2.1
      have hy0 : g y = 0 := hyW.2.1
      simp only [hx0, hy0, sub_self, zero_sub, norm_neg] at h1
      have h2 : L (x - y) = (x.1 - y.1) • a + (x.2 - y.2) • L (0, 1) := by
        rw [← hLa, ← map_smul, ← map_smul, ← map_add]
        congr 1
        ext <;> simp
      have h3 : |x.1 - y.1| * ‖a‖ ≤ ‖L (x - y)‖ + |x.2 - y.2| * ‖L (0, 1)‖ := by
        have : (x.1 - y.1) • a = L (x - y) - (x.2 - y.2) • L (0, 1) := by rw [h2]; abel
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← norm_smul, ← norm_smul, this]
        exact norm_sub_le _ _
      have h4 : ‖x - y‖ ≤ |x.1 - y.1| + |x.2 - y.2| := by
        rw [Prod.norm_def]
        exact max_le (by simp) (by simp)
      have h5 : ‖a‖ = 2 * c := by rw [hc]; ring
      have h6 : |x.1 - y.1| * c ≤ (‖L (0, 1)‖ + c) * |x.2 - y.2| := by
        have := mul_le_mul_of_nonneg_left h4 hcpos.le
        rw [h5] at h3
        nlinarith
      change |x.1 - y.1| ≤ (‖L (0, 1)‖ + c) / c * |x.2 - y.2|
      rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
      exact h6
    · refine measure_mono_null ?_ hZ
      rintro _ ⟨x, ⟨hxW, -⟩, rfl⟩
      exact hxW.1
  choose! U hU hU0 using key
  obtain ⟨s, hsW, hsc, hs⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  have hcov : {t : ℝ | ∃ θ ∈ Z, P.evalEval (circ θ) (t : ℂ) = 0 ∧
      (derivative P).evalEval (circ θ) (t : ℂ) ≠ 0} ⊆ ⋃ x ∈ s, Prod.fst '' (W ∩ U x) := by
    rintro t ⟨θ, hθ, h1, h2⟩
    have hmem : (t, θ) ∈ W := ⟨hθ, h1, h2⟩
    obtain ⟨x, hx, hxU⟩ := mem_iUnion₂.1 (hs hmem)
    exact mem_iUnion₂.2 ⟨x, hx, (t, θ), ⟨hmem, hxU⟩, rfl⟩
  refine measure_mono_null hcov ((measure_biUnion_null_iff hsc).2 fun x hx => hU0 x (hsW hx))

/-- **Elimination lemma.** -/
theorem null_of_elimination (R : ℂ[X][X]) {Z : Set ℝ} (hZ : volume Z = 0)
    (hR : ∀ θ ∈ Z, R.map (evalRingHom (circ θ)) ≠ 0) :
    volume {t : ℝ | ∃ θ ∈ Z, R.evalEval (circ θ) (t : ℂ) = 0} = 0 := by
  classical
  have hcov : {t : ℝ | ∃ θ ∈ Z, R.evalEval (circ θ) (t : ℂ) = 0} ⊆ ⋃ k : ℕ,
      {t : ℝ | ∃ θ ∈ Z, (derivative^[k] R).evalEval (circ θ) (t : ℂ) = 0 ∧
        (derivative (derivative^[k] R)).evalEval (circ θ) (t : ℂ) ≠ 0} := by
    rintro t ⟨θ, hθ, h0⟩
    have hex : ∃ k, (derivative^[k] R).evalEval (circ θ) (t : ℂ) ≠ 0 := by
      set q := R.map (evalRingHom (circ θ)) with hq
      refine ⟨q.rootMultiplicity (t : ℂ), ?_⟩
      rw [← map_evalRingHom_eval, ← iterate_derivative_map, ← hq,
        eval_iterate_derivative_rootMultiplicity]
      exact smul_ne_zero (Nat.factorial_ne_zero _)
        (eval_divByMonic_pow_rootMultiplicity_ne_zero _ (hR θ hθ))
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      have := Nat.find_spec hex
      rw [h] at this
      exact this h0
    refine mem_iUnion.2 ⟨k, θ, hθ, ?_, ?_⟩
    · exact not_not.1 (Nat.find_min hex (by omega))
    · have := Nat.find_spec hex
      rwa [hk, Function.iterate_succ_apply'] at this
  exact measure_mono_null hcov (measure_iUnion_null fun k => null_simple _ hZ)

end B301Angle

#print axioms B301Angle.null_of_elimination
