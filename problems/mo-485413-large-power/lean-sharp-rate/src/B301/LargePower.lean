/- Section A of the linear-algebra half. -/
import Mathlib

open Matrix Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace B301

section LargePower

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix read as a complex matrix. -/
noncomputable def cx (A : Matrix n n ℝ) : Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix A

@[simp] lemma cx_apply (A : Matrix n n ℝ) (i j : n) : cx A i j = ((A i j : ℝ) : ℂ) := rfl

lemma cx_pow (A : Matrix n n ℝ) (s : ℕ) : cx (A ^ s) = cx A ^ s := map_pow _ _ _

lemma trace_cx (A : Matrix n n ℝ) : (cx A).trace = ((A.trace : ℝ) : ℂ) :=
  (AddMonoidHom.map_trace (algebraMap ℝ ℂ) A).symm

/-- What the registry statement needs: a real eigenvalue in (0,1) strictly larger in modulus than
every *different* complex eigenvalue. Multiplicity is deliberately not mentioned.
`spectrum ℂ (cx A)` is the set of complex roots of the characteristic polynomial, by
`Matrix.mem_spectrum_iff_isRoot_charpoly`. -/
def DomReal (A : Matrix n n ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (r : ℂ) ∈ spectrum ℂ (cx A) ∧
    ∀ z ∈ spectrum ℂ (cx A), z ≠ (r : ℂ) → ‖z‖ < r

/-- The event `Good_d` of the paper: `DomReal`, and the eigenvalue is algebraically simple. -/
def DomRealSimple (A : Matrix n n ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (cx A).charpoly.rootMultiplicity (r : ℂ) = 1 ∧
    ∀ z ∈ spectrum ℂ (cx A), z ≠ (r : ℂ) → ‖z‖ < r

lemma DomRealSimple.domReal {A : Matrix n n ℝ} (h : DomRealSimple A) : DomReal A := by
  obtain ⟨r, h0, h1, hm, hd⟩ := h
  refine ⟨r, h0, h1, ?_, hd⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic (cx A)).ne_zero, hm]
  exact Nat.one_pos

/-- A finite set of moduli below `r` has a common bound below `r`. -/
lemma exists_second_radius (S : Set ℂ) (hS : S.Finite) (r : ℝ) (hr : 0 < r)
    (h : ∀ z ∈ S, z ≠ (r : ℂ) → ‖z‖ < r) :
    ∃ r' : ℝ, 0 ≤ r' ∧ r' < r ∧ ∀ z ∈ S, z ≠ (r : ℂ) → ‖z‖ ≤ r' := by
  classical
  have key : ∀ T : Finset ℂ, (∀ z ∈ T, ‖z‖ < r) →
      ∃ r' : ℝ, 0 ≤ r' ∧ r' < r ∧ ∀ z ∈ T, ‖z‖ ≤ r' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, le_rfl, hr, by simp⟩
    | insert a T _ ih =>
      intro hT
      obtain ⟨r', h0, h1, h2⟩ := ih fun z hz => hT z (Finset.mem_insert_of_mem hz)
      refine ⟨max r' ‖a‖, le_max_of_le_left h0, max_lt h1 (hT a (Finset.mem_insert_self _ _)), ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact le_max_right _ _
      · exact (h2 z hz).trans (le_max_left _ _)
  have hF : ({z ∈ S | z ≠ (r : ℂ)}).Finite := hS.subset fun z hz => hz.1
  obtain ⟨r', h0, h1, h2⟩ := key hF.toFinset fun z hz => by
    have hz' := hF.mem_toFinset.1 hz
    exact h z hz'.1 hz'.2
  exact ⟨r', h0, h1, fun z hz hne => h2 z (hF.mem_toFinset.2 ⟨hz, hne⟩)⟩

lemma sum_re_ge (c : ℝ) (m : Multiset ℂ) (h : ∀ z ∈ m, -c ≤ z.re) :
    -((Multiset.card m : ℝ) * c) ≤ m.sum.re := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons]
    push_cast
    linarith

/-- Trace lower bound. The formula "trace of A^s = sum of s-th powers of the roots" is NOT needed:
apply `trace = sum of roots` to `A^s` itself. By spectral mapping `r^s` is a root of its
characteristic polynomial, and every root is `ζ^s` with `ζ` an eigenvalue of `A`. -/
lemma trace_pow_re_ge (B : Matrix n n ℂ) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hmem : (r : ℂ) ∈ spectrum ℂ B)
    (hoth : ∀ z ∈ spectrum ℂ B, z ≠ (r : ℂ) → ‖z‖ ≤ r') (s : ℕ) (hs : 0 < s) :
    r ^ s - (Fintype.card n : ℝ) * r' ^ s ≤ (B ^ s).trace.re := by
  have hne : (B ^ s).charpoly ≠ 0 := (Matrix.charpoly_monic (B ^ s)).ne_zero
  have hroot : ((r : ℂ) ^ s) ∈ (B ^ s).charpoly.roots := by
    rw [Polynomial.mem_roots hne, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact spectrum.pow_mem_pow B s hmem
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hroot
  have hcard : Multiset.card m ≤ Fintype.card n := by
    have h1 := Polynomial.card_roots' (B ^ s).charpoly
    rw [Matrix.charpoly_natDegree_eq_dim, hm, Multiset.card_cons] at h1
    omega
  have hlow : ∀ z ∈ m, -(r' ^ s) ≤ z.re := by
    intro z hz
    have hz1 : z ∈ (B ^ s).charpoly.roots := by rw [hm]; exact Multiset.mem_cons_of_mem hz
    rw [Polynomial.mem_roots hne, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      spectrum.map_pow_of_pos B hs] at hz1
    obtain ⟨ζ, hζ, hζz⟩ := hz1
    have hζz' : ζ ^ s = z := hζz
    have hp : 0 ≤ r' ^ s := pow_nonneg hr' s
    by_cases hζr : ζ = (r : ℂ)
    · have hre : z.re = r ^ s := by
        rw [← hζz', hζr, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre]
      linarith [pow_nonneg hr s]
    · have h1 : ‖z‖ ≤ r' ^ s := by
        rw [← hζz', norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hoth ζ hζ hζr) s
      linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]
  have hsum := sum_re_ge (r' ^ s) m hlow
  have hmul : (Multiset.card m : ℝ) * r' ^ s ≤ (Fintype.card n : ℝ) * r' ^ s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr' s)
  rw [Matrix.trace_eq_sum_roots_charpoly, hm, Multiset.sum_cons, Complex.add_re,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- Gelfand's formula in the Frobenius norm, so the registry's sum of squares appears directly.
RISK: completeness and the topology must come from the scoped Frobenius instances. -/
lemma eventually_norm_pow_le (B : Matrix n n ℂ) (r c : ℝ≥0) (hrc : r < c)
    (h : ∀ z ∈ spectrum ℂ B, ‖z‖₊ ≤ r) : ∀ᶠ s : ℕ in atTop, ‖B ^ s‖ ≤ (c : ℝ) ^ s := by
  haveI : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have h1 : spectralRadius ℂ B ≤ (r : ℝ≥0∞) :=
    iSup₂_le fun z hz => ENNReal.coe_le_coe.2 (h z hz)
  have h1' : spectralRadius ℂ B < (c : ℝ≥0∞) := h1.trans_lt (ENNReal.coe_lt_coe.2 hrc)
  have h2 := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius B).eventually
    (gt_mem_nhds h1')
  filter_upwards [h2, eventually_gt_atTop 0] with s hs hs0
  have hs0' : (0 : ℝ) < s := Nat.cast_pos.2 hs0
  have h3 := ENNReal.rpow_lt_rpow hs hs0'
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0'.ne', ENNReal.rpow_one, ENNReal.rpow_natCast,
    ← ENNReal.coe_pow, ENNReal.coe_lt_coe] at h3
  exact_mod_cast h3.le

lemma frobenius_sq_cx (M : Matrix n n ℝ) : ‖cx M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.rpow_two, sq_abs]

/-- **Part (a), in the generality actually needed.** -/
theorem eventually_sq_le_trace (A : Matrix n n ℝ) (hA : DomReal A) :
    ∀ᶠ s : ℕ in atTop, ∑ i, ∑ j, (A ^ s) i j ^ 2 ≤ (A ^ s).trace := by
  obtain ⟨r, hr0, hr1, hmem, hdom⟩ := hA
  obtain ⟨r', hr'0, hr'r, hoth⟩ :=
    exists_second_radius _ (Matrix.finite_spectrum (cx A)) r hr0 hdom
  -- choose c with r < c and c^2 < r
  obtain ⟨c, hrc, hc⟩ := exists_between ((Real.lt_sqrt hr0.le).2 (by nlinarith : r ^ 2 < r))
  have hc0 : 0 < c := hr0.trans hrc
  have hc2 : c ^ 2 < r := (Real.lt_sqrt hc0.le).1 hc
  have hspec : ∀ z ∈ spectrum ℂ (cx A), ‖z‖₊ ≤ (⟨r, hr0.le⟩ : ℝ≥0) := by
    intro z hz
    change ‖z‖ ≤ r
    by_cases hzr : z = (r : ℂ)
    · rw [hzr, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · exact (hdom z hz hzr).le
  have hG := eventually_norm_pow_le (cx A) ⟨r, hr0.le⟩ ⟨c, hc0.le⟩ hrc hspec
  -- (c^2/r)^s + card * (r'/r)^s tends to 0, hence is eventually at most 1
  have hlim : Tendsto (fun s : ℕ => (c ^ 2 / r) ^ s + (Fintype.card n : ℝ) * (r' / r) ^ s)
      atTop (𝓝 0) := by
    have t1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := c ^ 2 / r)
      (by positivity) ((div_lt_one hr0).2 hc2)
    have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := r' / r)
      (div_nonneg hr'0 hr0.le) ((div_lt_one hr0).2 hr'r)
    simpa using t1.add (t2.const_mul (Fintype.card n : ℝ))
  filter_upwards [hG, hlim.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0]
    with s hs hsmall hs0
  have hs' : ‖cx A ^ s‖ ≤ c ^ s := hs
  have h1 : ∑ i, ∑ j, (A ^ s) i j ^ 2 ≤ (c ^ 2) ^ s := by
    rw [← frobenius_sq_cx, cx_pow, ← pow_mul, mul_comm 2 s, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hs' 2
  have h2 : r ^ s - (Fintype.card n : ℝ) * r' ^ s ≤ (A ^ s).trace := by
    have h := trace_pow_re_ge (cx A) r r' hr0.le hr'0 hmem hoth s hs0
    rwa [← cx_pow, trace_cx, Complex.ofReal_re] at h
  have hrs : 0 < r ^ s := pow_pos hr0 s
  have h3 : (c ^ 2) ^ s + (Fintype.card n : ℝ) * r' ^ s ≤ r ^ s := by
    have h4 := mul_le_mul_of_nonneg_right hsmall.le hrs.le
    rw [one_mul, add_mul, mul_assoc, div_pow, div_pow, div_mul_cancel₀ _ hrs.ne',
      div_mul_cancel₀ _ hrs.ne'] at h4
    exact h4
  linarith

end Frobenius

/-- **Part (a) as worded in the task** (simple dominant eigenvalue). -/
theorem eventually_sq_le_trace_of_simple (A : Matrix n n ℝ) (hA : DomRealSimple A) :
    ∀ᶠ s : ℕ in atTop, ∑ i, ∑ j, (A ^ s) i j ^ 2 ≤ (A ^ s).trace :=
  eventually_sq_le_trace A hA.domReal

end LargePower

end B301
