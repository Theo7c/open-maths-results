/-
B3-01 rate theorem: `F(d) <= 4200 (1 + log d)^(2/3) d^(-1/3)` on the registry's definitions.
AI-assisted proof. PRIVATE, not submitted. Generated from the module files by concatenation:
only the `import` lines and one `open private` command are removed. See README.md.
-/
import OMAStatements.S_mo_485413_large_power
import Mathlib

/-! # Module LargePower -/
section
/- Section A of the linear-algebra half. -/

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
end

/-! # Module Deterministic -/
section
/- Rest of the linear-algebra half. -/

open Matrix Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace B301

/-! ## B. From the good event to the registry statement

`Good_d` need not be measurable. The hypothesis is about the OUTER measure of the complement,
`law d (Good d)ᶜ → 0`. Do not replace it by `law d (Good d) → 1`: for a non-measurable set that is
weaker. If the probability half produces a measurable `E ⊆ Good d`, `measure_mono` gives this form. -/

section Measure

open OMA.S_mo_485413_large_power

/-- Reverse Fatou for sets, with no measurability assumption on `G`. -/
lemma limsup_measure_le_compl {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : ℕ → Set α) (hF : ∀ s, MeasurableSet (F s)) (G : Set α)
    (hG : ∀ x ∈ G, ∀ᶠ s in atTop, x ∉ F s) :
    limsup (fun s => μ (F s)) atTop ≤ μ Gᶜ := by
  let U : ℕ → Set α := fun N => ⋃ s, F (s + N)
  have hUm : ∀ N, MeasurableSet (U N) := fun N => MeasurableSet.iUnion fun s => hF (s + N)
  have hUa : Antitone U := by
    intro N M hNM x hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨s + (M - N), ?_⟩
    have he : s + (M - N) + N = s + M := by omega
    rw [he]
    exact hs
  have hlim : Tendsto (fun N => μ (U N)) atTop (𝓝 (μ (⋂ N, U N))) :=
    tendsto_measure_iInter_atTop (fun N => (hUm N).nullMeasurableSet) hUa
      ⟨0, measure_ne_top μ _⟩
  have hle : ∀ s, μ (F s) ≤ μ (U s) := fun s =>
    measure_mono fun x hx => Set.mem_iUnion.2 ⟨0, by rw [zero_add]; exact hx⟩
  have hsub : (⋂ N, U N) ⊆ Gᶜ := by
    intro x hx hxG
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hG x hxG)
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hx N)
    exact hN (s + N) (Nat.le_add_left N s) hs
  calc limsup (fun s => μ (F s)) atTop
      ≤ limsup (fun s => μ (U s)) atTop := limsup_le_limsup (Eventually.of_forall hle)
    _ = μ (⋂ N, U N) := hlim.limsup_eq
    _ ≤ μ Gᶜ := measure_mono hsub

instance uniformSphere_finite (d : ℕ) : IsFiniteMeasure (uniformSphere d) := by
  refine ⟨?_⟩
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

instance law_finite (d : ℕ) : IsFiniteMeasure (law d) := by
  unfold law
  infer_instance

lemma continuous_ofFn_reverse_prod {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Monoid M] [ContinuousMul M] : ∀ (k : ℕ) (f : Fin k → X → M), (∀ i, Continuous (f i)) →
      Continuous fun x => (List.ofFn fun i => f i x).reverse.prod
  | 0, _, _ => by simpa using continuous_const
  | k + 1, f, hf => by
    have ih := continuous_ofFn_reverse_prod k (fun i => f i.succ) fun i => hf i.succ
    have h := ih.mul (hf 0)
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

lemma continuous_matA (d : ℕ) : Continuous (matA : (Fin d → UnitSphere d) → _) := by
  unfold matA
  refine continuous_ofFn_reverse_prod d
    (fun (i : Fin d) (v : Fin d → UnitSphere d) => proj (v i)) fun i => ?_
  unfold proj
  have hc : Continuous fun v : Fin d → UnitSphere d =>
      fun j => ((v i : EuclideanSpace ℝ (Fin d)) j) :=
    continuous_pi fun j => (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_apply i)))
  exact continuous_const.sub (hc.matrix_vecMulVec hc)

/-- The failure event is open, hence measurable. -/
lemma measurableSet_fail (d s : ℕ) :
    MeasurableSet {v : Fin d → UnitSphere d |
      Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2} := by
  have hp : Continuous fun v : Fin d → UnitSphere d => matA v ^ s := (continuous_matA d).pow s
  refine (isOpen_lt hp.matrix_trace ?_).measurableSet
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hp.matrix_elem i j).pow 2

/-- For each fixed `d`. -/
theorem limsup_failProb_le (d : ℕ) (Good : Set (Fin d → UnitSphere d))
    (hG : ∀ v ∈ Good, DomReal (matA v)) :
    limsup (fun s => failProb d s) atTop ≤ law d Goodᶜ := by
  refine limsup_measure_le_compl (law d) _ (measurableSet_fail d) Good fun v hv => ?_
  filter_upwards [eventually_sq_le_trace (matA v) (hG v hv)] with s hs
  exact not_lt.2 hs

/-- **Part (b).** The conclusion is the registry statement, word for word. -/
theorem registry_of_good (Good : ∀ d, Set (Fin d → UnitSphere d))
    (hG : ∀ d, ∀ v ∈ Good d, DomReal (matA v))
    (hP : Tendsto (fun d => law d (Good d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun d => limsup_failProb_le d (Good d) (hG d))

end Measure

/-! ## C. Exact reduction of matA -/

section Reduction

open OMA.S_mo_485413_large_power

/-- `f (k-1) * ... * f 0`. -/
def prodRev {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => f k * prodRev f k

/-- The registry's reversed `List.ofFn` product has the last factor leftmost. -/
lemma ofFn_reverse_prod {M : Type*} [Monoid M] (f : ℕ → M) (k : ℕ) :
    (List.ofFn fun i : Fin k => f i).reverse.prod = prodRev f k := by
  induction k with
  | zero => simp [prodRev]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simpa [prodRev] using congrArg (f k * ·) ih

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Partial products of the sweep, `P k = (1 - u_{k-1} u_{k-1}ᵀ) ... (1 - u_0 u_0ᵀ)`. -/
def sweep (u : ℕ → m → ℝ) (k : ℕ) : Matrix m m ℝ :=
  prodRev (fun j => 1 - vecMulVec (u j) (u j)) k

lemma sweep_succ (u : ℕ → m → ℝ) (k : ℕ) :
    sweep u (k + 1) = sweep u k - vecMulVec (u k) (u k ᵥ* sweep u k) := by
  change (1 - vecMulVec (u k) (u k)) * sweep u k = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul]

/-- Telescoping: `A = 1 - Σ u_j c_jᵀ` with rows `c_jᵀ = u_jᵀ P_j`. No unit length is used. -/
lemma sweep_eq (u : ℕ → m → ℝ) (k : ℕ) :
    sweep u k = 1 - ∑ j ∈ Finset.range k, vecMulVec (u j) (u j ᵥ* sweep u j) := by
  induction k with
  | zero => simp [sweep, prodRev]
  | succ k ih => rw [sweep_succ, Finset.sum_range_succ, ← sub_sub, ← ih]

/-- The triangular relation `(1 + L_V) C = Vᵀ`, one row at a time. -/
lemma sweep_rows (u : ℕ → m → ℝ) (x : m → ℝ) (k : ℕ) :
    x ᵥ* sweep u k + ∑ j ∈ Finset.range k, (x ⬝ᵥ u j) • (u j ᵥ* sweep u j) = x := by
  induction k with
  | zero => simp [sweep, prodRev]
  | succ k ih =>
    rw [sweep_succ, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, Finset.sum_range_succ]
    calc _ = x ᵥ* sweep u k + ∑ j ∈ Finset.range k, (x ⬝ᵥ u j) • (u j ᵥ* sweep u j) := by abel
      _ = x := ih

/-- `1 - VC` and `1 - CV` have the same characteristic polynomial; no invertibility. -/
lemma charpoly_one_sub_mul_comm (V C : Matrix m m ℝ) :
    (1 - V * C).charpoly = (1 - C * V).charpoly := by
  have h1 : 1 - V * C = (-V) * C - Matrix.scalar m (-1 : ℝ) := by
    rw [map_neg, map_one, sub_neg_eq_add, Matrix.neg_mul]; abel
  have h2 : 1 - C * V = C * (-V) - Matrix.scalar m (-1 : ℝ) := by
    rw [map_neg, map_one, sub_neg_eq_add, Matrix.mul_neg]; abel
  rw [h1, h2, Matrix.charpoly_sub_scalar, Matrix.charpoly_sub_scalar,
    Matrix.charpoly_mul_comm (-V) C]

variable {d : ℕ}

/-- Coordinates of the registry's unit vectors. -/
def coord (v : Fin d → UnitSphere d) (i : Fin d) : Fin d → ℝ :=
  fun j => (v i : EuclideanSpace ℝ (Fin d)) j

/-- Gram matrix of a family of columns. -/
def gram (x : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => x i ⬝ᵥ x j

/-- Lower triangular part WITH the diagonal; `low W = D + L`. -/
def low (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if j ≤ i then W i j else 0

lemma det_low (W : Matrix (Fin d) (Fin d) ℝ) : (low W).det = ∏ i, W i i := by
  have h : (low W).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp [low, not_le.2 hij']
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [low]

/-! Helpers for section C (prefix `det_`). -/

lemma det_cx_sub {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ) :
    cx (M - N) = cx M - cx N := map_sub _ _ _

lemma det_cx_add {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ) :
    cx (M + N) = cx M + cx N := map_add _ _ _

lemma det_cx_mul {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ) :
    cx (M * N) = cx M * cx N := map_mul _ _ _

lemma det_cx_one {n : Type*} [Fintype n] [DecidableEq n] :
    cx (1 : Matrix n n ℝ) = 1 := map_one _

lemma det_cx_smul {n : Type*} [Fintype n] [DecidableEq n] (a : ℝ) (M : Matrix n n ℝ) :
    cx (a • M) = (a : ℂ) • cx M := by
  ext i j
  simp only [cx_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

lemma det_low_apply (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    low W i j = if j ≤ i then W i j else 0 := rfl

lemma det_gram_apply (x : Fin d → Fin d → ℝ) (i j : Fin d) : gram x i j = x i ⬝ᵥ x j := rfl

lemma det_coord_unit (v : Fin d → UnitSphere d) (i : Fin d) : coord v i ⬝ᵥ coord v i = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (v i : EuclideanSpace ℝ (Fin d))
  have hn : ‖(v i : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.1 (v i).2
  rw [hn, one_pow] at h
  calc coord v i ⬝ᵥ coord v i
      = ∑ j, ((v i : EuclideanSpace ℝ (Fin d)) j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => (sq _).symm
    _ = 1 := h.symm

/-- The registry's vectors extended by 0 to all of `ℕ`. -/
def detExt (v : Fin d → UnitSphere d) : ℕ → Fin d → ℝ :=
  fun j => if h : j < d then coord v ⟨j, h⟩ else 0

lemma detExt_coe (v : Fin d → UnitSphere d) (i : Fin d) : detExt v (i : ℕ) = coord v i := by
  unfold detExt
  rw [dif_pos i.is_lt]

lemma det_matA_eq_sweep (v : Fin d → UnitSphere d) : matA v = sweep (detExt v) d := by
  have h1 : (fun i : Fin d => proj (v i)) =
      fun i : Fin d => 1 - vecMulVec (detExt v (i : ℕ)) (detExt v (i : ℕ)) := by
    funext i
    rw [detExt_coe]
    rfl
  have h2 : matA v = (List.ofFn fun i : Fin d => proj (v i)).reverse.prod := rfl
  rw [h2, h1]
  exact ofFn_reverse_prod (fun j => 1 - vecMulVec (detExt v j) (detExt v j)) d

/-- A sum over `Fin d` cut off at `i` is a sum over `range (i + 1)`. -/
lemma det_sum_le (f : ℕ → ℝ) (i : Fin d) :
    ∑ j : Fin d, (if (j : ℕ) ≤ (i : ℕ) then f (j : ℕ) else 0) =
      ∑ j ∈ Finset.range ((i : ℕ) + 1), f j := by
  have h1 := Finset.sum_range (n := d) (fun j : ℕ => if j ≤ (i : ℕ) then f j else 0)
  rw [← h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have hi := i.is_lt
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `matA v = 1 - V C` and `low(VᵀV) C = Vᵀ`, with `V` the matrix of columns `v i`.
Sketch: extend `coord v` to `u : ℕ → _` by 0; `ofFn_reverse_prod`, `sweep_eq` and
`Finset.sum_range` give the first claim; `sweep_rows` at `x = u i, k = i` gives row `i` of the
second, the diagonal entry of `low` being `v i ⬝ v i = 1`. -/
lemma matA_factor (v : Fin d → UnitSphere d) :
    ∃ C : Matrix (Fin d) (Fin d) ℝ,
      matA v = 1 - (Matrix.of fun k i => coord v i k) * C ∧
      low (gram (coord v)) * C = Matrix.of fun i k => coord v i k := by
  refine ⟨Matrix.of fun i k => (detExt v (i : ℕ) ᵥ* sweep (detExt v) (i : ℕ)) k, ?_, ?_⟩
  · rw [det_matA_eq_sweep, sweep_eq, Finset.sum_range]
    congr 1
    ext k j
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.of_apply, detExt_coe]
  · ext i k
    have hrow := congrFun (sweep_rows (detExt v) (detExt v (i : ℕ)) (i : ℕ)) k
    rw [Pi.add_apply, Finset.sum_apply] at hrow
    have hterm : ∀ j : Fin d,
        low (gram (coord v)) i j *
            (Matrix.of fun (i : Fin d) k =>
              (detExt v (i : ℕ) ᵥ* sweep (detExt v) (i : ℕ)) k) j k =
          if (j : ℕ) ≤ (i : ℕ) then
            (detExt v (i : ℕ) ⬝ᵥ detExt v (j : ℕ)) *
              (detExt v (j : ℕ) ᵥ* sweep (detExt v) (j : ℕ)) k
          else 0 := by
      intro j
      rw [det_low_apply, Matrix.of_apply, det_gram_apply, ← detExt_coe v i, ← detExt_coe v j]
      by_cases hij : j ≤ i
      · have hij' : (j : ℕ) ≤ (i : ℕ) := hij
        rw [if_pos hij, if_pos hij']
      · have hij' : ¬ (j : ℕ) ≤ (i : ℕ) := hij
        rw [if_neg hij, if_neg hij', zero_mul]
    have hone : detExt v (i : ℕ) ⬝ᵥ detExt v (i : ℕ) = 1 := by
      rw [detExt_coe, det_coord_unit]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => hterm j,
      det_sum_le (fun n => (detExt v (i : ℕ) ⬝ᵥ detExt v n) *
        (detExt v n ᵥ* sweep (detExt v) n) k) i,
      Finset.sum_range_succ, hone, one_mul, add_comm, Matrix.of_apply, ← detExt_coe v i]
    exact hrow

lemma det_isUnit_low (v : Fin d → UnitSphere d) : IsUnit (low (gram (coord v))).det := by
  have h1 : (low (gram (coord v))).det = 1 := by
    rw [det_low]
    exact Finset.prod_eq_one fun i _ => det_coord_unit v i
  rw [h1]
  exact isUnit_one

/-- Exact reduction with unit vectors. `V` need not be invertible. -/
theorem charpoly_matA (v : Fin d → UnitSphere d) :
    (matA v).charpoly =
      (1 - (low (gram (coord v)))⁻¹ * gram (coord v)).charpoly := by
  obtain ⟨C, hA, hC⟩ := matA_factor v
  have hdet : IsUnit (low (gram (coord v))).det := det_isUnit_low v
  have hC' : C = (low (gram (coord v)))⁻¹ * Matrix.of fun i k => coord v i k := by
    rw [← hC, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  have hG : (Matrix.of fun i k => coord v i k) * (Matrix.of fun k i => coord v i k)
      = gram (coord v) := by
    ext i j
    simp [Matrix.mul_apply, gram, dotProduct]
  rw [hA, charpoly_one_sub_mul_comm, hC', Matrix.mul_assoc, hG]

/-- Normalised Gram matrix `W = XᵀX/d`; `x i` is column `i`. -/
noncomputable def wish (x : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (d : ℝ)⁻¹ • gram x

/-- `x` has the directions of `v` and positive lengths `c`. -/
def HasDirections (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d) : Prop :=
  (∀ i, 0 < c i) ∧ ∀ i, x i = c i • coord v i

/-- `lam` solves the eigenvalue pencil of `W`: `W y = (1 - lam)(D+L) y` for some `y ≠ 0`. -/
def Pencil (W : Matrix (Fin d) (Fin d) ℝ) (lam : ℂ) : Prop :=
  ∃ y : Fin d → ℂ, y ≠ 0 ∧ ((lam - 1) • cx (low W) + cx W) *ᵥ y = 0

/-- Real form of the scaling `gram x = S * gram v * S`, entry by entry. -/
lemma det_wish_apply (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (i j : Fin d) :
    wish x i j = (d : ℝ)⁻¹ * (c i * c j * gram (coord v) i j) := by
  have h1 : wish x i j = (d : ℝ)⁻¹ * (x i ⬝ᵥ x j) := rfl
  rw [h1, hx.2 i, hx.2 j, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    det_gram_apply]
  ring

lemma det_low_wish_apply (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (i j : Fin d) :
    low (wish x) i j = (d : ℝ)⁻¹ * (c i * c j * low (gram (coord v)) i j) := by
  rw [det_low_apply, det_low_apply]
  by_cases hij : j ≤ i
  · rw [if_pos hij, if_pos hij, det_wish_apply x c v hx]
  · rw [if_neg hij, if_neg hij, mul_zero, mul_zero]

/-- The pencil of `wish x` is a rescaling of the pencil of the unit vectors. -/
lemma det_pencil_scale (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (lam : ℂ) (y : Fin d → ℂ) (i : Fin d) :
    (((lam - 1) • cx (low (wish x)) + cx (wish x)) *ᵥ y) i =
      ((d : ℂ)⁻¹ * (c i : ℂ)) *
        (((lam - 1) • cx (low (gram (coord v))) + cx (gram (coord v))) *ᵥ
          fun j => (c j : ℂ) * y j) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cx_apply]
  rw [det_low_wish_apply x c v hx, det_wish_apply x c v hx]
  push_cast
  ring

lemma det_pencil_gram (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (lam : ℂ) :
    Pencil (wish x) lam ↔ ∃ y : Fin d → ℂ, y ≠ 0 ∧
      ((lam - 1) • cx (low (gram (coord v))) + cx (gram (coord v))) *ᵥ y = 0 := by
  have hc : ∀ i, (c i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hx.1 i).ne'
  constructor
  · rintro ⟨y, hy, hy0⟩
    refine ⟨fun j => (c j : ℂ) * y j, ?_, ?_⟩
    · intro h0
      apply hy
      funext j
      have h1 : (c j : ℂ) * y j = 0 := congrFun h0 j
      exact (mul_eq_zero.1 h1).resolve_left (hc j)
    · funext i
      have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (by
        have := i.is_lt
        omega)).ne'
      have h1 := det_pencil_scale x c v hx lam y i
      rw [hy0] at h1
      have h2 := h1.symm
      rw [Pi.zero_apply] at h2
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (inv_ne_zero hd) (hc i))
  · rintro ⟨y, hy, hy0⟩
    have hback : (fun j => (c j : ℂ) * ((c j : ℂ)⁻¹ * y j)) = y := by
      funext j
      exact mul_inv_cancel_left₀ (hc j) (y j)
    refine ⟨fun j => (c j : ℂ)⁻¹ * y j, ?_, ?_⟩
    · intro h0
      apply hy
      funext j
      have h1 : (c j : ℂ)⁻¹ * y j = 0 := congrFun h0 j
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (hc j))
    · funext i
      rw [det_pencil_scale x c v hx lam _ i, hback, hy0, Pi.zero_apply, mul_zero]

/-- Left multiplication by `low G` clears the inverse. -/
lemma det_clear_inverse (Lo G : Matrix (Fin d) (Fin d) ℝ) (h : IsUnit Lo.det) (lam : ℂ) :
    cx Lo * (Matrix.scalar (Fin d) lam - cx (1 - Lo⁻¹ * G)) = (lam - 1) • cx Lo + cx G := by
  have h1 : cx Lo * cx (Lo⁻¹ * G) = cx G := by
    rw [← det_cx_mul, Matrix.mul_nonsing_inv_cancel_left _ _ h]
  have h2 : (Matrix.scalar (Fin d) lam : Matrix (Fin d) (Fin d) ℂ) = lam • 1 := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [h2, det_cx_sub, det_cx_one, Matrix.mul_sub, Matrix.mul_sub, h1, Matrix.mul_smul,
    Matrix.mul_one, sub_smul, one_smul]
  abel

lemma det_clear_iff (Lo G : Matrix (Fin d) (Fin d) ℝ) (h : IsUnit Lo.det) (lam : ℂ)
    (y : Fin d → ℂ) :
    (Matrix.scalar (Fin d) lam - cx (1 - Lo⁻¹ * G)) *ᵥ y = 0 ↔
      ((lam - 1) • cx Lo + cx G) *ᵥ y = 0 := by
  rw [← det_clear_inverse Lo G h lam, ← Matrix.mulVec_mulVec]
  constructor
  · intro h0
    rw [h0, Matrix.mulVec_zero]
  · intro h0
    have h1 := congrArg (fun z => cx Lo⁻¹ *ᵥ z) h0
    have h2 : cx Lo⁻¹ * cx Lo = 1 := by
      rw [← det_cx_mul, Matrix.nonsing_inv_mul _ h, det_cx_one]
    simp only [Matrix.mulVec_zero] at h1
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h1
    exact h1

/-- **Part (c), form used below.** No inverse, no `mu`, no invertibility of `W`.
Sketch: from `charpoly_matA`, `det(lam - A) = det((lam-1) low G + G)` since `det (low G) = 1`;
scaling by `S` and `d` multiplies it by a nonzero factor (`d > 0` if any eigenvalue exists); then
`Matrix.mem_spectrum_iff_isRoot_charpoly`, `Matrix.eval_charpoly`, `Matrix.charpoly_map`,
`Matrix.exists_mulVec_eq_zero_iff`. -/
theorem mem_spectrum_matA_iff (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (lam : ℂ) :
    lam ∈ spectrum ℂ (cx (matA v)) ↔ Pencil (wish x) lam := by
  have hmap : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (cx M).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := fun M => Matrix.charpoly_map M _
  have hchar : (cx (matA v)).charpoly =
      (cx (1 - (low (gram (coord v)))⁻¹ * gram (coord v))).charpoly := by
    rw [hmap, hmap, charpoly_matA]
  rw [det_pencil_gram x c v hx, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar,
    Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun y =>
    and_congr_right fun _ => det_clear_iff _ _ (det_isUnit_low v) lam y

end Reduction

/-! ## D. Deterministic criterion

Stated for one positive definite `W`, without square roots: `x* W y` replaces the inner product
after the substitution `W^{1/2}`. The draft's `B` corresponds to the pencil `Q y = z W y` with
`Q = l (D + 2K) = l (2 low W - W)`. -/

section Criterion

variable {d : ℕ}

/-- `x* M y`. -/
noncomputable def sesq (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) : ℂ :=
  star x ⬝ᵥ (cx M *ᵥ y)

/-- `|y|^2`. -/
noncomputable def nsq (y : Fin d → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2

/-- `K = (L - Lᵀ)/2`. -/
noncomputable def skewK (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ)⁻¹ • (low W - (low W)ᵀ)

/-- `Q = l (D + 2K)`. -/
noncomputable def Qmat (W : Matrix (Fin d) (Fin d) ℝ) (l : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  l • ((2 : ℝ) • low W - W)

/-! ### D.0 Algebra of `sesq` -/

lemma det_sesq_eq (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq M x y = ∑ i, ∑ j, star (x i) * ((M i j : ℂ) * y j) := by
  simp only [sesq, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, cx_apply]

lemma det_sesq_smul_right (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (x y : Fin d → ℂ) :
    sesq M x (c • y) = c * sesq M x y := by
  unfold sesq
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma det_sesq_smul_left (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (x y : Fin d → ℂ) :
    sesq M (c • x) y = star c * sesq M x y := by
  unfold sesq
  rw [star_smul, smul_dotProduct, smul_eq_mul]

lemma det_sesq_sub_right (M : Matrix (Fin d) (Fin d) ℝ) (x y z : Fin d → ℂ) :
    sesq M x (y - z) = sesq M x y - sesq M x z := by
  unfold sesq
  rw [Matrix.mulVec_sub, dotProduct_sub]

lemma det_sesq_add_mat (M N : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (M + N) x y = sesq M x y + sesq N x y := by
  unfold sesq
  rw [det_cx_add, Matrix.add_mulVec, dotProduct_add]

lemma det_sesq_sub_mat (M N : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (M - N) x y = sesq M x y - sesq N x y := by
  unfold sesq
  rw [det_cx_sub, Matrix.sub_mulVec, dotProduct_sub]

lemma det_sesq_smul_mat (a : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (a • M) x y = (a : ℂ) * sesq M x y := by
  unfold sesq
  rw [det_cx_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `conj (x* M y) = y* Mᵀ x` for real `M`. -/
lemma det_sesq_star (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    star (sesq M x y) = sesq Mᵀ y x := by
  rw [det_sesq_eq, det_sesq_eq, star_sum]
  simp only [star_sum]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hM : star ((M j i : ℝ) : ℂ) = ((M j i : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [star_mul', star_mul', star_star, hM, Matrix.transpose_apply]
  ring

lemma det_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_eq_conj_mul_self.symm

lemma det_cx_diagonal (e : Fin d → ℝ) :
    cx (Matrix.diagonal e) = Matrix.diagonal fun i => (e i : ℂ) := by
  ext i j
  rw [cx_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, Complex.ofReal_zero]

lemma det_sesq_diagonal (e : Fin d → ℝ) (a b : Fin d → ℂ) :
    sesq (Matrix.diagonal e) a b = ∑ i, (e i : ℂ) * (star (a i) * b i) := by
  unfold sesq
  rw [det_cx_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma det_sesq_diagonal_self (e : Fin d → ℝ) (a : Fin d → ℂ) :
    sesq (Matrix.diagonal e) a a = ((∑ i, e i * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [det_sesq_diagonal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [det_star_mul, Complex.ofReal_mul]

lemma det_sesq_one_self (a : Fin d → ℂ) : sesq 1 a a = ((nsq a : ℝ) : ℂ) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ => (1 : ℝ) :=
    Matrix.diagonal_one.symm
  rw [h1, det_sesq_diagonal_self]
  simp only [one_mul]
  rfl

lemma det_nsq_nonneg (y : Fin d → ℂ) : 0 ≤ nsq y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma det_nsq_pos {y : Fin d → ℂ} (hy : y ≠ 0) : 0 < nsq y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : 0 < ‖y i‖ := norm_pos_iff.2 hi
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos hi' 2⟩

lemma det_cx_mulVec_ofReal (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (i : Fin d) :
    (cx M *ᵥ fun j => (u j : ℂ)) i = (((M *ᵥ u) i : ℝ) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, cx_apply, Complex.ofReal_sum, Complex.ofReal_mul]

lemma det_ofReal_ne_zero {u : Fin d → ℝ} (hu : u ≠ 0) : (fun i => (u i : ℂ)) ≠ 0 := by
  intro h0
  apply hu
  funext i
  have h1 : (u i : ℂ) = 0 := congrFun h0 i
  exact Complex.ofReal_eq_zero.1 h1

/-! Orthogonal diagonalisation, as plain real matrix identities. -/

lemma det_diagonalize {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHermitian) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      W = P * Matrix.diagonal hW.eigenvalues * Pᵀ := by
  have hs : star (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  refine ⟨(hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ), ?_, ?_, ?_⟩
  · rw [← hs]
    exact Unitary.coe_star_mul_self hW.eigenvectorUnitary
  · rw [← hs]
    exact Unitary.coe_mul_star_self hW.eigenvectorUnitary
  · have h := hW.spectral_theorem
    have hid : (RCLike.ofReal ∘ hW.eigenvalues : Fin d → ℝ) = hW.eigenvalues := by
      funext i
      simp
    calc W = Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues)) := h
      _ = (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
          star (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) :=
        Unitary.conjStarAlgAut_apply _ _
      _ = _ := by rw [hs, hid]

/-- Coordinates of `y` in the orthonormal basis given by the columns of `P`. -/
def detCo (P : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℂ) : Fin d → ℂ := cx Pᵀ *ᵥ y

lemma det_sesq_conj (P M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (P * M * Pᵀ) x y = sesq M (detCo P x) (detCo P y) := by
  have hP : (cx Pᵀ)ᴴ = cx P := by
    ext i j
    rw [Matrix.conjTranspose_apply, cx_apply, cx_apply, Matrix.transpose_apply]
    exact Complex.conj_ofReal _
  unfold sesq detCo
  rw [Matrix.star_mulVec, hP, ← Matrix.dotProduct_mulVec]
  simp only [det_cx_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma det_nsq_co {P : Matrix (Fin d) (Fin d) ℝ} (hP : P * Pᵀ = 1) (y : Fin d → ℂ) :
    nsq (detCo P y) = nsq y := by
  have h1 := det_sesq_conj P 1 y y
  rw [Matrix.mul_one, hP, det_sesq_one_self, det_sesq_one_self] at h1
  exact (Complex.ofReal_injective h1).symm

lemma det_co_back {P : Matrix (Fin d) (Fin d) ℝ} (hP : Pᵀ * P = 1) (a : Fin d → ℂ) :
    detCo P (cx P *ᵥ a) = a := by
  unfold detCo
  rw [Matrix.mulVec_mulVec, ← det_cx_mul, hP, det_cx_one, Matrix.one_mulVec]

lemma det_transpose_eq {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) : Wᵀ = W := by
  have h1 : Wᴴ = W := hW.isHermitian
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1

/-- For positive definite `W`, `y* W y` is a positive real number. -/
lemma det_posDef_sesq {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) {y : Fin d → ℂ}
    (hy : y ≠ 0) : ∃ t : ℝ, 0 < t ∧ sesq W y y = (t : ℂ) := by
  obtain ⟨P, -, hP, hWP⟩ := det_diagonalize hW.isHermitian
  refine ⟨∑ i, hW.isHermitian.eigenvalues i * ‖detCo P y i‖ ^ 2, ?_, ?_⟩
  · have hne : detCo P y ≠ 0 := by
      intro h0
      have h1 := det_nsq_co hP y
      have h2 := det_nsq_pos hy
      rw [← h1, h0] at h2
      simp [nsq] at h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : 0 < ‖detCo P y i‖ := norm_pos_iff.2 hi
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hW.eigenvalues_pos j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hW.eigenvalues_pos i) (pow_pos hi' 2)⟩
  · have h1 := det_sesq_conj P (Matrix.diagonal hW.isHermitian.eigenvalues) y y
    rw [← hWP, det_sesq_diagonal_self] at h1
    exact h1

/-- Check of the two descriptions of `Q`; needs `W` symmetric. -/
lemma Qmat_eq (W : Matrix (Fin d) (Fin d) ℝ) (hW : Wᵀ = W) (l : ℝ) :
    Qmat W l = l • (Matrix.diagonal (fun i => W i i) + (2 : ℝ) • skewK W) := by
  ext i j
  have hs : W j i = W i j := congrFun (congrFun hW i) j
  have hL : Qmat W l i j = l * (2 * low W i j - W i j) := rfl
  have hR : (l • (Matrix.diagonal (fun i => W i i) + (2 : ℝ) • skewK W)) i j =
      l * (Matrix.diagonal (fun i => W i i) i j +
        2 * ((2 : ℝ)⁻¹ * (low W i j - low W j i))) := rfl
  rw [hL, hR, det_low_apply, det_low_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_neg (not_le.2 hij), if_pos hij.le, Matrix.diagonal_apply_ne _ hij.ne, hs]
    ring
  · subst hij
    rw [if_pos le_rfl, Matrix.diagonal_apply_eq]
    ring
  · rw [if_pos hij.le, if_neg (not_le.2 hij), Matrix.diagonal_apply_ne _ hij.ne']
    ring

lemma det_skewK_transpose (W : Matrix (Fin d) (Fin d) ℝ) :
    (skewK W)ᵀ = (-1 : ℝ) • skewK W := by
  ext i j
  have h1 : (skewK W)ᵀ i j = (2 : ℝ)⁻¹ * (low W j i - low W i j) := rfl
  have h2 : ((-1 : ℝ) • skewK W) i j = -1 * ((2 : ℝ)⁻¹ * (low W i j - low W j i)) := rfl
  rw [h1, h2]
  ring

/-- `y* K y` is purely imaginary. -/
lemma det_skewK_re (W : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℂ) :
    (sesq (skewK W) y y).re = 0 := by
  have h1 := det_sesq_star (skewK W) y y
  rw [det_skewK_transpose, det_sesq_smul_mat] at h1
  have h2 := congrArg Complex.re h1
  have h3 : (star (sesq (skewK W) y y)).re = (sesq (skewK W) y y).re := Complex.conj_re _
  have h4 : (((-1 : ℝ) : ℂ) * sesq (skewK W) y y).re = -(sesq (skewK W) y y).re := by
    rw [Complex.re_ofReal_mul]
    ring
  rw [h3, h4] at h2
  linarith

/-- Real and imaginary parts of `y* Q y`. -/
lemma det_Q_self (W : Matrix (Fin d) (Fin d) ℝ) (hW : Wᵀ = W) (l : ℝ) (y : Fin d → ℂ) :
    (sesq (Qmat W l) y y).re = l * ∑ i, W i i * ‖y i‖ ^ 2 ∧
      (sesq (Qmat W l) y y).im = 2 * l * (sesq (skewK W) y y).im := by
  have h1 : sesq (Qmat W l) y y = (l : ℂ) * (((∑ i, W i i * ‖y i‖ ^ 2 : ℝ) : ℂ) +
      ((2 : ℝ) : ℂ) * sesq (skewK W) y y) := by
    rw [Qmat_eq W hW l, det_sesq_smul_mat, det_sesq_add_mat, det_sesq_smul_mat,
      det_sesq_diagonal_self]
  have hK := det_skewK_re W y
  constructor
  · rw [h1, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, hK]
    ring
  · rw [h1, Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im]
    ring

/-- Data common to the draft and to proof.md. `l` is the smallest eigenvalue `l_1`, `gap` says
`l_1/l_2 ≤ 1 - δ`, `ρ` bounds `max |D_ii - 1|`, `m` is a lower bound for `min D_ii`, `w` bounds
`‖W‖`, `k` bounds `‖K‖`, `η` bounds `‖E‖`. All norm bounds are inequalities on vectors. -/
structure CritData (W : Matrix (Fin d) (Fin d) ℝ) (l δ ρ η k w m : ℝ) : Prop where
  posDef : W.PosDef
  δ_pos : 0 < δ
  δ_lt : δ < 1
  ρ_nonneg : 0 ≤ ρ
  η_nonneg : 0 ≤ η
  k_nonneg : 0 ≤ k
  m_pos : 0 < m
  m_le_w : m ≤ w
  gap : ∃ i₀, posDef.isHermitian.eigenvalues i₀ = l ∧
    ∀ i, i ≠ i₀ → l ≤ (1 - δ) * posDef.isHermitian.eigenvalues i
  diag_near : ∀ i, |W i i - 1| ≤ ρ
  diag_low : ∀ i, m ≤ W i i
  normW : ∀ y, (sesq W y y).re ≤ w * nsq y
  normK : ∀ y, ‖sesq (skewK W) y y‖ ≤ k * nsq y
  normE : ∀ x y, 2 * l * ‖sesq (skewK W) x y‖ ≤
    η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re

variable {W : Matrix (Fin d) (Fin d) ℝ} {l δ ρ η k w m : ℝ}

lemma CritData.l_pos (h : CritData W l δ ρ η k w m) : 0 < l := by
  obtain ⟨i₀, hi, -⟩ := h.gap
  rw [← hi]
  exact h.posDef.eigenvalues_pos i₀

lemma CritData.low_eig (h : CritData W l δ ρ η k w m) (i : Fin d) :
    l ≤ h.posDef.isHermitian.eigenvalues i := by
  obtain ⟨i₀, hi, hg⟩ := h.gap
  by_cases hii : i = i₀
  · rw [hii, hi]
  · have h1 := hg i hii
    have h2 := mul_pos h.δ_pos (h.posDef.eigenvalues_pos i)
    linarith

/-! Trace formula and Cauchy-Schwarz for `normE`. -/

/-- `x* K y` against `Σ K_ij² / (e_i e_j)`, with `E_i e_i = 1`. -/
lemma det_cauchy (K : Matrix (Fin d) (Fin d) ℝ) (e E : Fin d → ℝ) (he : ∀ i, 0 < e i)
    (hE : ∀ i, 0 < E i) (hEe : ∀ i, E i * e i = 1) (a b : Fin d → ℂ) :
    ‖sesq K a b‖ ^ 2 ≤ (∑ i, ∑ j, E i * K i j * E j * K i j) *
      ((∑ i, e i * ‖a i‖ ^ 2) * ∑ j, e j * ‖b j‖ ^ 2) := by
  have hn : ‖sesq K a b‖ ≤ ∑ p : Fin d × Fin d, ‖a p.1‖ * (|K p.1 p.2| * ‖b p.2‖) := by
    rw [det_sesq_eq, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h1 : ‖star (a i) * ((K i j : ℂ) * b j)‖ = ‖a i‖ * (|K i j| * ‖b j‖) := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq h1
  have hcs : (∑ p : Fin d × Fin d, ‖a p.1‖ * (|K p.1 p.2| * ‖b p.2‖)) ^ 2 ≤
      (∑ p : Fin d × Fin d, E p.1 * K p.1 p.2 * E p.2 * K p.1 p.2) *
        ∑ p : Fin d × Fin d, (e p.1 * ‖a p.1‖ ^ 2) * (e p.2 * ‖b p.2‖ ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
    · intro p _
      have h1 : E p.1 * K p.1 p.2 * E p.2 * K p.1 p.2 =
          E p.1 * E p.2 * K p.1 p.2 ^ 2 := by ring
      rw [h1]
      exact mul_nonneg (mul_pos (hE _) (hE _)).le (sq_nonneg _)
    · intro p _
      exact mul_nonneg (mul_nonneg (he _).le (sq_nonneg _))
        (mul_nonneg (he _).le (sq_nonneg _))
    · intro p _
      apply le_of_eq
      have h1 := hEe p.1
      have h2 := hEe p.2
      have h3 : |K p.1 p.2| ^ 2 = K p.1 p.2 ^ 2 := sq_abs _
      calc (‖a p.1‖ * (|K p.1 p.2| * ‖b p.2‖)) ^ 2
          = |K p.1 p.2| ^ 2 * (‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2) := by ring
        _ = K p.1 p.2 ^ 2 * (‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2) := by rw [h3]
        _ = (E p.1 * e p.1) * (E p.2 * e p.2) *
              (K p.1 p.2 ^ 2 * (‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2)) := by
            rw [h1, h2, one_mul, one_mul]
        _ = _ := by ring
  have hprod : ∑ p : Fin d × Fin d, (e p.1 * ‖a p.1‖ ^ 2) * (e p.2 * ‖b p.2‖ ^ 2) =
      (∑ i, e i * ‖a i‖ ^ 2) * ∑ j, e j * ‖b j‖ ^ 2 := by
    rw [Finset.sum_mul_sum]
    exact Fintype.sum_prod_type _
  have hT : ∑ p : Fin d × Fin d, E p.1 * K p.1 p.2 * E p.2 * K p.1 p.2 =
      ∑ i, ∑ j, E i * K i j * E j * K i j := Fintype.sum_prod_type _
  rw [hprod, hT] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

/-- `tr(W⁻¹ K W⁻¹ Kᵀ)` in the eigenbasis of `W`. -/
lemma det_trace_eq (P K : Matrix (Fin d) (Fin d) ℝ) (E : Fin d → ℝ) :
    ((P * Matrix.diagonal E * Pᵀ) * K * (P * Matrix.diagonal E * Pᵀ) * Kᵀ).trace =
      ∑ i, ∑ j, E i * (Pᵀ * K * P) i j * E j * (Pᵀ * K * P) i j := by
  have h1 : (P * Matrix.diagonal E * Pᵀ) * K * (P * Matrix.diagonal E * Pᵀ) * Kᵀ =
      P * (Matrix.diagonal E * Pᵀ * K * P * Matrix.diagonal E * Pᵀ * Kᵀ) := by
    simp only [Matrix.mul_assoc]
  have h2 : (Matrix.diagonal E * Pᵀ * K * P * Matrix.diagonal E * Pᵀ * Kᵀ) * P =
      (Matrix.diagonal E * (Pᵀ * K * P) * Matrix.diagonal E) * (Pᵀ * K * P)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]

lemma det_inv_eq {P W : Matrix (Fin d) (Fin d) ℝ} {e E : Fin d → ℝ} (hP : Pᵀ * P = 1)
    (hP' : P * Pᵀ = 1) (hW : W = P * Matrix.diagonal e * Pᵀ) (hEe : ∀ i, E i * e i = 1) :
    W⁻¹ = P * Matrix.diagonal E * Pᵀ := by
  apply Matrix.inv_eq_right_inv
  have hdd : Matrix.diagonal e * Matrix.diagonal E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [mul_comm]
    exact hEe i
  calc W * (P * Matrix.diagonal E * Pᵀ)
      = P * Matrix.diagonal e * (Pᵀ * P) * Matrix.diagonal E * Pᵀ := by
        rw [hW]
        simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal e * Matrix.diagonal E) * Pᵀ := by
        rw [hP, Matrix.mul_one, Matrix.mul_assoc P]
    _ = 1 := by rw [hdd, Matrix.mul_one, hP']

/-- How the probability half can supply `normE`: `‖E‖_F^2 = 4 l^2 tr(W⁻¹ K W⁻¹ Kᵀ)`. -/
lemma normE_of_trace (hW : W.PosDef) (hl : 0 < l) (hη : 0 ≤ η)
    (h : 4 * l ^ 2 * (W⁻¹ * skewK W * W⁻¹ * (skewK W)ᵀ).trace ≤ η ^ 2) (x y : Fin d → ℂ) :
    2 * l * ‖sesq (skewK W) x y‖ ≤
      η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re := by
  obtain ⟨P, hP, hP', hWP⟩ := det_diagonalize hW.isHermitian
  set e := hW.isHermitian.eigenvalues with he_def
  have he : ∀ i, 0 < e i := fun i => hW.eigenvalues_pos i
  have hEe : ∀ i, (e i)⁻¹ * e i = 1 := fun i => inv_mul_cancel₀ (he i).ne'
  have hinv : W⁻¹ = P * Matrix.diagonal (fun i => (e i)⁻¹) * Pᵀ :=
    det_inv_eq hP hP' hWP hEe
  set K' := Pᵀ * skewK W * P with hK'_def
  have hKback : skewK W = P * K' * Pᵀ := by
    calc skewK W = (P * Pᵀ) * skewK W * (P * Pᵀ) := by
          rw [hP', Matrix.one_mul, Matrix.mul_one]
      _ = P * K' * Pᵀ := by
          rw [hK'_def]
          simp only [Matrix.mul_assoc]
  have hSx : (sesq W x x).re = ∑ i, e i * ‖detCo P x i‖ ^ 2 := by
    have h1 := det_sesq_conj P (Matrix.diagonal e) x x
    rw [← hWP, det_sesq_diagonal_self] at h1
    rw [h1, Complex.ofReal_re]
  have hSy : (sesq W y y).re = ∑ i, e i * ‖detCo P y i‖ ^ 2 := by
    have h1 := det_sesq_conj P (Matrix.diagonal e) y y
    rw [← hWP, det_sesq_diagonal_self] at h1
    rw [h1, Complex.ofReal_re]
  have hs : sesq (skewK W) x y = sesq K' (detCo P x) (detCo P y) := by
    have h1 := det_sesq_conj P K' x y
    rwa [← hKback] at h1
  rw [hinv, det_trace_eq, ← hK'_def] at h
  have hcs := det_cauchy K' e (fun i => (e i)⁻¹) he (fun i => inv_pos.2 (he i)) hEe
    (detCo P x) (detCo P y)
  rw [← hs, ← hSx, ← hSy] at hcs
  have hx0 : 0 ≤ (sesq W x x).re := by
    rw [hSx]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (he i).le (sq_nonneg _)
  have hy0 : 0 ≤ (sesq W y y).re := by
    rw [hSy]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (he i).le (sq_nonneg _)
  have hL : 0 ≤ 2 * l * ‖sesq (skewK W) x y‖ :=
    mul_nonneg (mul_nonneg zero_le_two hl.le) (norm_nonneg _)
  have hR : 0 ≤ η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re :=
    mul_nonneg (mul_nonneg hη (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine (pow_le_pow_iff_left₀ hL hR two_ne_zero).1 ?_
  have h4 : (0 : ℝ) ≤ 4 * l ^ 2 := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left hcs h4
  have hstep2 := mul_le_mul_of_nonneg_right h (mul_nonneg hx0 hy0)
  calc (2 * l * ‖sesq (skewK W) x y‖) ^ 2
      = 4 * l ^ 2 * ‖sesq (skewK W) x y‖ ^ 2 := by ring
    _ ≤ _ := hstep1
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ η ^ 2 * ((sesq W x x).re * (sesq W y y).re) := hstep2
    _ = η ^ 2 * (Real.sqrt (sesq W x x).re ^ 2 * Real.sqrt (sesq W y y).re ^ 2) := by
        rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    _ = (η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re) ^ 2 := by ring

/-! ### D.1 Sign of a determinant along a segment -/

lemma det_mul_det_pos (M F : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin d → ℝ, y ≠ 0 → (M + t • F) *ᵥ y ≠ 0) :
    0 < M.det * (M + F).det := by
  let f : ℝ → ℝ := fun t => (M + t • F).det
  have hf : Continuous f :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact h t ht y hy hy0
  have h0 : f 0 = M.det := by simp [f]
  have h1 : f 1 = (M + F).det := by simp [f]
  rw [← h0, ← h1]
  by_contra hcon
  have hcon' : f 0 * f 1 ≤ 0 := not_lt.1 hcon
  have hz : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [Set.mem_uIcc]
    rcases le_total (f 0) 0 with ha | ha
    · rcases le_total (f 1) 0 with hb | hb
      · -- both nonpositive and product nonpositive: one vanishes
        have h01 : f 0 * f 1 = 0 := le_antisymm hcon' (mul_nonneg_of_nonpos_of_nonpos ha hb)
        rcases mul_eq_zero.1 h01 with e | e
        · exact absurd e (hne 0 (by simp))
        · exact absurd e (hne 1 (by simp))
      · exact Or.inl ⟨ha, hb⟩
    · rcases le_total (f 1) 0 with hb | hb
      · exact Or.inr ⟨hb, ha⟩
      · have h01 : f 0 * f 1 = 0 := le_antisymm hcon' (mul_nonneg ha hb)
        rcases mul_eq_zero.1 h01 with e | e
        · exact absurd e (hne 0 (by simp))
        · exact absurd e (hne 1 (by simp))
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hf.continuousOn hz
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact hne t ht hft

/-! Spectral coordinates for `CritData`. -/

/-- Everything about the spectrum of `W` that the criterion uses, in coordinates. -/
lemma det_critCoords (h : CritData W l δ ρ η k w m) :
    ∃ (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₀ : Fin d),
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ W = P * Matrix.diagonal e * Pᵀ ∧ (∀ i, 0 < e i) ∧
      (∀ i, l ≤ e i) ∧ e i₀ = l ∧ ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i := by
  obtain ⟨P, hP, hP', hWP⟩ := det_diagonalize h.posDef.isHermitian
  obtain ⟨i₀, hi, hg⟩ := h.gap
  exact ⟨P, h.posDef.isHermitian.eigenvalues, i₀, hP, hP', hWP,
    fun i => h.posDef.eigenvalues_pos i, h.low_eig, hi, hg⟩

lemma det_sesq_W {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ}
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (y : Fin d → ℂ) :
    sesq W y y = ((∑ i, e i * ‖detCo P y i‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := det_sesq_conj P (Matrix.diagonal e) y y
  rw [← hWP, det_sesq_diagonal_self] at h1
  exact h1

lemma det_l_nsq_le (h : CritData W l δ ρ η k w m) (y : Fin d → ℂ) :
    l * nsq y ≤ (sesq W y y).re := by
  obtain ⟨P, e, i₀, -, hP', hWP, -, hle, -, -⟩ := det_critCoords h
  rw [det_sesq_W hWP, Complex.ofReal_re, ← det_nsq_co hP' y]
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

/-- Diagonal perturbation, Schwarz in the form `2ab ≤ a² + b²`. -/
lemma det_diagonal_bound (g : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ i, |g i| ≤ r)
    (x y : Fin d → ℂ) :
    ‖sesq (Matrix.diagonal g) x y‖ ≤ r * ((nsq x + nsq y) / 2) := by
  have hsum : r * ((nsq x + nsq y) / 2) = ∑ i, r * ((‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    rfl
  rw [det_sesq_diagonal, hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖x i‖ * ‖y i‖ ≤ (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2 := by
    linarith [two_mul_le_add_sq ‖x i‖ ‖y i‖]
  exact mul_le_mul (hg i) h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hr

/-- `l - Q = l (1 - D) - 2 l K`. -/
lemma det_perturbation (hW : Wᵀ = W) :
    l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l =
      l • Matrix.diagonal (fun i => 1 - W i i) - (2 * l) • skewK W := by
  have h1 : Matrix.diagonal (fun i => 1 - W i i) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal fun i => W i i := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [Qmat_eq W hW, h1, smul_sub, smul_add, smul_smul, mul_comm l 2]
  abel

/-- The form bound `‖x* (l - Q) y‖ ≤ (ρ + η) S`, when `x` and `y` have the same two norms. -/
lemma det_perturbation_bound (h : CritData W l δ ρ η k w m) (x y : Fin d → ℂ) (S : ℝ)
    (hS : 0 ≤ S) (hx : (sesq W x x).re = S) (hy : (sesq W y y).re = S) :
    ‖sesq (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l) x y‖ ≤ (ρ + η) * S := by
  have hl := h.l_pos
  rw [det_perturbation (det_transpose_eq h.posDef), det_sesq_sub_mat, det_sesq_smul_mat,
    det_sesq_smul_mat]
  have hg : ∀ i, |1 - W i i| ≤ ρ := fun i => by
    rw [abs_sub_comm]
    exact h.diag_near i
  have h1 := det_diagonal_bound (fun i => 1 - W i i) ρ h.ρ_nonneg hg x y
  have hx1 := det_l_nsq_le h x
  have hy1 := det_l_nsq_le h y
  rw [hx] at hx1
  rw [hy] at hy1
  have h2 : ‖(l : ℂ) * sesq (Matrix.diagonal fun i => 1 - W i i) x y‖ ≤ ρ * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    calc l * ‖sesq (Matrix.diagonal fun i => 1 - W i i) x y‖
        ≤ l * (ρ * ((nsq x + nsq y) / 2)) := mul_le_mul_of_nonneg_left h1 hl.le
      _ = ρ * ((l * nsq x + l * nsq y) / 2) := by ring
      _ ≤ ρ * S := mul_le_mul_of_nonneg_left (by linarith) h.ρ_nonneg
  have h3 : ‖((2 * l : ℝ) : ℂ) * sesq (skewK W) x y‖ ≤ η * S := by
    have h4 := h.normE x y
    rw [hx, hy, mul_assoc η, Real.mul_self_sqrt hS] at h4
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * l)]
    exact h4
  calc _ ≤ ‖(l : ℂ) * sesq (Matrix.diagonal fun i => 1 - W i i) x y‖ +
        ‖((2 * l : ℝ) : ℂ) * sesq (skewK W) x y‖ := norm_sub_le _ _
    _ ≤ (ρ + η) * S := by linarith

/-- `x W - l` in the eigenbasis. -/
lemma det_shift_eq {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (x : ℝ) :
    x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ) =
      P * Matrix.diagonal (fun i => x * e i - l) * Pᵀ := by
  have h1 : Matrix.diagonal (fun i => x * e i - l) =
      x • Matrix.diagonal e - l • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij, mul_zero, mul_zero, sub_zero]
  rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hP', ← hWP]

lemma det_shift_det {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (x : ℝ) :
    (x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)).det = ∏ i, (x * e i - l) := by
  have h1 : P.det * P.det = 1 := by
    have h2 := congrArg Matrix.det hP'
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  rw [det_shift_eq hP' hWP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  linear_combination (∏ i, (x * e i - l)) * h1

/-- No matrix on the segment from `x W - l` to `x W - Q` is singular. The signs `ε` turn the
diagonal form `Σ (x e_i - l)|a_i|²` into one bounded below by `(δ/4) Σ e_i |a_i|²`. -/
lemma det_segment (h : CritData W l δ ρ η k w m) (hs : ρ + η < δ / 4)
    {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (x : ℝ) (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hx : ∀ i, δ / 4 * e i ≤ ε i * (x * e i - l)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin d → ℝ, y ≠ 0 →
      ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) *ᵥ y ≠ 0 := by
  intro t ht y hy hz
  let yc : Fin d → ℂ := fun i => (y i : ℂ)
  have hyc : yc ≠ 0 := det_ofReal_ne_zero hy
  let a : Fin d → ℂ := detCo P yc
  let y' : Fin d → ℂ := cx P *ᵥ fun i => (ε i : ℂ) * a i
  have hy' : detCo P y' = fun i => (ε i : ℂ) * a i := det_co_back hP _
  let S : ℝ := ∑ i, e i * ‖a i‖ ^ 2
  have hSy : (sesq W yc yc).re = S := by
    have h1 := congrArg Complex.re (det_sesq_W hWP yc)
    rw [Complex.ofReal_re] at h1
    exact h1
  have hSy' : (sesq W y' y').re = S := by
    rw [det_sesq_W hWP, Complex.ofReal_re, hy']
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ‖(ε i : ℂ) * a i‖ ^ 2 = ‖a i‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hε i, one_mul]
    exact congrArg (e i * ·) h1
  have hSpos : 0 < S := by
    obtain ⟨r, hr, hr'⟩ := det_posDef_sesq h.posDef hyc
    rw [hr', Complex.ofReal_re] at hSy
    rw [← hSy]
    exact hr
  have hM : sesq (x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) y' yc =
      ((∑ i, ε i * (x * e i - l) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_shift_eq hP' hWP, det_sesq_conj, det_sesq_diagonal, hy', Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star ((ε i : ℂ) * a i) * a i = (ε i : ℂ) * ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : star (ε i : ℂ) = (ε i : ℂ) := Complex.conj_ofReal _
      rw [star_mul', h2, mul_assoc, det_star_mul]
    have h3 : ((x * e i - l : ℝ) : ℂ) * (star ((ε i : ℂ) * a i) * a i) =
        ((ε i * (x * e i - l) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_mul (ε i * (x * e i - l)), Complex.ofReal_mul (ε i)]
      ring
    exact h3
  have hzc : cx ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) *ᵥ yc = 0 := by
    funext i
    have h1 := det_cx_mulVec_ofReal ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) y i
    rw [hz, Pi.zero_apply, Complex.ofReal_zero] at h1
    exact h1
  have h0 : sesq ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) y' yc = 0 := by
    unfold sesq
    rw [hzc, dotProduct_zero]
  rw [det_sesq_add_mat, det_sesq_smul_mat] at h0
  have hF := det_perturbation_bound h y' yc S hSpos.le hSy' hSy
  have hnorm : ‖sesq (x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) y' yc‖ ≤ (ρ + η) * S := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hF
  rw [hM, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hlow : δ / 4 * S ≤ ∑ i, ε i * (x * e i - l) * ‖a i‖ ^ 2 := by
    change δ / 4 * ∑ i, e i * ‖a i‖ ^ 2 ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)
  have h5 := mul_lt_mul_of_pos_right hs hSpos
  linarith [le_abs_self (∑ i, ε i * (x * e i - l) * ‖a i‖ ^ 2)]

/-- Draft A.1: a real eigenvalue near 1.
Sketch: apply `det_mul_det_pos` to `M = x W - l`, `F = l - Q` at `x = 1 ± δ/4`. If
`(xW - l) y = t (Q - l) y`, pair with `y'`, the vector `y` with the eigen-coordinate `i₀` negated
if `x < 1`. The left side is `Σ |x l_i - l| c_i^2 ≥ (δ/4) y·Wy`, the right at most
`(ρ + η) y·Wy`. `det (xW - l) = ∏ (x l_i - l)` is positive at `1 + δ/4`, negative at `1 - δ/4`.
Then the intermediate value theorem in `x`. -/
theorem exists_real_root (h : CritData W l δ ρ η k w m) (hs : ρ + η < δ / 4) :
    ∃ z₁ : ℝ, |z₁ - 1| < δ / 4 ∧ ∃ u : Fin d → ℝ, u ≠ 0 ∧ (z₁ • W - Qmat W l) *ᵥ u = 0 := by
  obtain ⟨P, e, i₀, hP, hP', hWP, he, hle, hi, hg⟩ := det_critCoords h
  have hl := h.l_pos
  have hδ := h.δ_pos
  -- the right end `1 + δ/4`
  have hup : 0 < ((1 + δ / 4) • W - Qmat W l).det := by
    have hfac : ∀ i, δ / 4 * e i ≤ (1 + δ / 4) * e i - l := fun i => by
      linarith [hle i]
    have hseg := det_segment h hs hP hP' hWP (1 + δ / 4) (fun _ => 1) (fun _ => one_pow 2)
      (fun i => by
        rw [one_mul]
        exact hfac i)
    have hprod := det_mul_det_pos _ _ hseg
    rw [sub_add_sub_cancel, det_shift_det hP' hWP] at hprod
    have hpos : 0 < ∏ i, ((1 + δ / 4) * e i - l) := Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (mul_pos (by linarith) (he i)) (hfac i)
    exact (mul_pos_iff_of_pos_left hpos).1 hprod
  -- the left end `1 - δ/4`
  have hdown : ((1 - δ / 4) • W - Qmat W l).det < 0 := by
    have hfac : ∀ i, i ≠ i₀ → δ / 4 * e i ≤ (1 - δ / 4) * e i - l := fun i hii => by
      have h1 := hg i hii
      have h2 := mul_pos hδ (he i)
      linarith
    have hfac0 : (1 - δ / 4) * e i₀ - l = -(δ / 4 * e i₀) := by
      rw [hi]
      ring
    have hseg := det_segment h hs hP hP' hWP (1 - δ / 4) (fun i => if i = i₀ then -1 else 1)
      (fun i => by
        by_cases hii : i = i₀
        · simp [hii]
        · simp [hii])
      (fun i => by
        by_cases hii : i = i₀
        · rw [hii, if_pos rfl, hfac0]
          linarith
        · rw [if_neg hii, one_mul]
          exact hfac i hii)
    have hprod := det_mul_det_pos _ _ hseg
    rw [sub_add_sub_cancel, det_shift_det hP' hWP] at hprod
    have hneg : ∏ i, ((1 - δ / 4) * e i - l) < 0 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (1 - δ / 4) * e i - l)
        (Finset.mem_univ i₀)]
      refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun i hiE => ?_)
      · change (1 - δ / 4) * e i₀ - l < 0
        rw [hfac0]
        linarith [mul_pos (by linarith : 0 < δ / 4) (he i₀)]
      · exact lt_of_lt_of_le (mul_pos (by linarith) (he i))
          (hfac i (Finset.ne_of_mem_erase hiE))
    by_contra hcon
    have h1 := mul_nonpos_of_nonpos_of_nonneg hneg.le (not_lt.1 hcon)
    linarith
  have hcont : Continuous fun x : ℝ => (x • W - Qmat W l).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => (x • W - Qmat W l).det) (1 - δ / 4))
      ((fun x : ℝ => (x • W - Qmat W l).det) (1 + δ / 4)) := ⟨hdown, hup⟩
  obtain ⟨z₁, hz, hz0⟩ := intermediate_value_Ioo (by linarith : 1 - δ / 4 ≤ 1 + δ / 4)
    hcont.continuousOn hmem
  have hz0' : (z₁ • W - Qmat W l).det = 0 := hz0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz0'
  refine ⟨z₁, abs_lt.2 ⟨?_, ?_⟩, u, hu, hu0⟩
  · linarith [hz.1]
  · linarith [hz.2]

/-! ### D.2 Every different eigenvalue -/

/-- Bessel's inequality at one coordinate, for two orthonormal vectors in the weighted space.
Proof: `c = conj(a_k) a + conj(b_k) b` has weighted norm `T = |a_k|² + |b_k|²`, and its `k`-th
coordinate is `T`, so `e_k T² ≤ T`. -/
lemma det_bessel (e : Fin d → ℝ) (he : ∀ i, 0 ≤ e i) (a b : Fin d → ℂ)
    (h1 : ∑ i, e i * ‖a i‖ ^ 2 = 1) (h2 : ∑ i, e i * ‖b i‖ ^ 2 = 1)
    (h12 : ∑ i, (e i : ℂ) * (star (a i) * b i) = 0) (j : Fin d) :
    e j * (‖a j‖ ^ 2 + ‖b j‖ ^ 2) ≤ 1 := by
  let c : Fin d → ℂ := fun i => star (a j) * a i + star (b j) * b i
  have hpt : ∀ i, e i * ‖c i‖ ^ 2 =
      ‖a j‖ ^ 2 * (e i * ‖a i‖ ^ 2) + ‖b j‖ ^ 2 * (e i * ‖b i‖ ^ 2) +
        2 * ((a j * star (b j)) * ((e i : ℂ) * (star (a i) * b i))).re := by
    intro i
    change e i * ‖star (a j) * a i + star (b j) * b i‖ ^ 2 = _
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have s1 : ∑ i, ‖a j‖ ^ 2 * (e i * ‖a i‖ ^ 2) = ‖a j‖ ^ 2 := by
    rw [← Finset.mul_sum, h1, mul_one]
  have s2 : ∑ i, ‖b j‖ ^ 2 * (e i * ‖b i‖ ^ 2) = ‖b j‖ ^ 2 := by
    rw [← Finset.mul_sum, h2, mul_one]
  have s3 : ∑ i, 2 * ((a j * star (b j)) * ((e i : ℂ) * (star (a i) * b i))).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, h12, mul_zero, Complex.zero_re,
      mul_zero]
  have hsum : ∑ i, e i * ‖c i‖ ^ 2 = ‖a j‖ ^ 2 + ‖b j‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      s1, s2, s3, add_zero]
  have hcj : ‖c j‖ ^ 2 = (‖a j‖ ^ 2 + ‖b j‖ ^ 2) ^ 2 := by
    have h3 : c j = ((‖a j‖ ^ 2 + ‖b j‖ ^ 2 : ℝ) : ℂ) := by
      change star (a j) * a j + star (b j) * b j = _
      rw [det_star_mul, det_star_mul, ← Complex.ofReal_add]
    rw [h3, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsingle : e j * ‖c j‖ ^ 2 ≤ ∑ i, e i * ‖c i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => e i * ‖c i‖ ^ 2)
      (fun i _ => mul_nonneg (he i) (sq_nonneg _)) (Finset.mem_univ j)
  rw [hcj, hsum] at hsingle
  have hT : 0 ≤ ‖a j‖ ^ 2 + ‖b j‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  generalize ‖a j‖ ^ 2 + ‖b j‖ ^ 2 = T at hsingle hT ⊢
  rcases hT.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact zero_le_one
  · by_contra hcon
    have h4 := mul_lt_mul_of_pos_right (not_le.1 hcon) hpos
    have h5 : e j * T * T = e j * T ^ 2 := by ring
    rw [one_mul, h5] at h4
    linarith

/-- The gap in summed form. -/
lemma det_gap_sum {e : Fin d → ℝ} {i₀ : Fin d} (hi : e i₀ = l)
    (hg : ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i) (a : Fin d → ℂ) :
    l * nsq a ≤ (1 - δ) * ∑ i, e i * ‖a i‖ ^ 2 + δ * (e i₀ * ‖a i₀‖ ^ 2) := by
  have h1 : ∑ i, (if i = i₀ then δ * (e i * ‖a i‖ ^ 2) else 0) =
      δ * (e i₀ * ‖a i₀‖ ^ 2) := by
    rw [Finset.sum_ite_eq' Finset.univ i₀ fun i => δ * (e i * ‖a i‖ ^ 2),
      if_pos (Finset.mem_univ i₀)]
  unfold nsq
  rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hii : i = i₀
  · rw [if_pos hii, hii, hi]
    apply le_of_eq
    ring
  · rw [if_neg hii, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg i hii) (sq_nonneg _)

/-- `Σ l_1/l_i (|a_i|^2 + |b_i|^2) ≤ 2 - δ`, in W-orthonormal form.
Sketch: coordinates `√l_i ⟨q_i, y⟩` are orthonormal; Bessel at the coordinate `i₀`. -/
lemma pair_bound (h : CritData W l δ ρ η k w m) (y₁ y₂ : Fin d → ℂ)
    (h1 : sesq W y₁ y₁ = 1) (h2 : sesq W y₂ y₂ = 1) (h12 : sesq W y₁ y₂ = 0) :
    l * (nsq y₁ + nsq y₂) ≤ 2 - δ := by
  obtain ⟨P, e, i₀, -, hP', hWP, he, -, hi, hg⟩ := det_critCoords h
  have e1 : ∑ i, e i * ‖detCo P y₁ i‖ ^ 2 = 1 := by
    rw [det_sesq_W hWP] at h1
    exact Complex.ofReal_injective (h1.trans Complex.ofReal_one.symm)
  have e2 : ∑ i, e i * ‖detCo P y₂ i‖ ^ 2 = 1 := by
    rw [det_sesq_W hWP] at h2
    exact Complex.ofReal_injective (h2.trans Complex.ofReal_one.symm)
  have e12 : ∑ i, (e i : ℂ) * (star (detCo P y₁ i) * detCo P y₂ i) = 0 := by
    have h3 := det_sesq_conj P (Matrix.diagonal e) y₁ y₂
    rw [← hWP, det_sesq_diagonal, h12] at h3
    exact h3.symm
  have hB := det_bessel e (fun i => (he i).le) _ _ e1 e2 e12 i₀
  have g1 := det_gap_sum hi hg (detCo P y₁)
  have g2 := det_gap_sum hi hg (detCo P y₂)
  rw [e1, det_nsq_co hP'] at g1
  rw [e2, det_nsq_co hP'] at g2
  have hB' := mul_le_mul_of_nonneg_left hB h.δ_pos.le
  linarith

/-- Smallest eigenvalue as a quadratic form bound. -/
lemma l_nsq_le (h : CritData W l δ ρ η k w m) (y : Fin d → ℂ) :
    l * nsq y ≤ (sesq W y y).re :=
  det_l_nsq_le h y

/-- Rescale to `x* W x = 1` by a real factor. -/
lemma det_normalise (hW : W.PosDef) {y : Fin d → ℂ} (hy : y ≠ 0) :
    ∃ s : ℝ, (s : ℂ) * (s : ℂ) * sesq W y y = 1 := by
  obtain ⟨t, ht, htt⟩ := det_posDef_sesq hW hy
  refine ⟨(Real.sqrt t)⁻¹, ?_⟩
  have h1 : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  rw [htt, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_one]

lemma det_sesq_scale (M : Matrix (Fin d) (Fin d) ℝ) (s r : ℝ) (x y : Fin d → ℂ) :
    sesq M ((s : ℂ) • x) ((r : ℂ) • y) = (s : ℂ) * (r : ℂ) * sesq M x y := by
  have h1 : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal _
  rw [det_sesq_smul_left, det_sesq_smul_right, h1, mul_assoc]

/-- A solution of `(z W - Q) y = 0`, tested against any `x`. -/
lemma det_eigen_test (Q : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) (y : Fin d → ℂ)
    (hy0 : (z • cx W - cx Q) *ᵥ y = 0) (x : Fin d → ℂ) : sesq Q x y = z * sesq W x y := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hy0
  unfold sesq
  rw [← hy0, dotProduct_smul, smul_eq_mul]

/-- Cast of a real solution to `ℂ`. -/
lemma det_eigen_cast (Q : Matrix (Fin d) (Fin d) ℝ) (z₁ : ℝ) (u : Fin d → ℝ)
    (hu0 : (z₁ • W - Q) *ᵥ u = 0) :
    ((z₁ : ℂ) • cx W - cx Q) *ᵥ (fun i => (u i : ℂ)) = 0 := by
  rw [← det_cx_smul, ← det_cx_sub]
  funext i
  rw [det_cx_mulVec_ofReal, hu0, Pi.zero_apply, Pi.zero_apply, Complex.ofReal_zero]

/-- For distinct eigenvalues of the pencil, remove from the second eigenvector its component along
the first. The Rayleigh value of what is left is still `z`. Only `z ≠ z₁` is used, so no
statement about algebraic multiplicity is needed. -/
lemma exists_orthogonal_rayleigh (hW : W.PosDef) (Q : Matrix (Fin d) (Fin d) ℝ) (z₁ : ℝ) (z : ℂ)
    (hne : z ≠ (z₁ : ℂ)) (u : Fin d → ℝ) (hu : u ≠ 0) (hu0 : (z₁ • W - Q) *ᵥ u = 0)
    (y : Fin d → ℂ) (hy : y ≠ 0) (hy0 : (z • cx W - cx Q) *ᵥ y = 0) :
    ∃ u' y' : Fin d → ℂ, sesq W u' u' = 1 ∧ sesq W y' y' = 1 ∧ sesq W u' y' = 0 ∧
      sesq Q u' u' = (z₁ : ℂ) ∧ sesq Q y' y' = z := by
  let v : Fin d → ℂ := fun i => (u i : ℂ)
  have hv : v ≠ 0 := det_ofReal_ne_zero hu
  have hQv : ∀ x, sesq Q x v = (z₁ : ℂ) * sesq W x v :=
    det_eigen_test Q (z₁ : ℂ) v (det_eigen_cast Q z₁ u hu0)
  have hQy : ∀ x, sesq Q x y = z * sesq W x y := det_eigen_test Q z y hy0
  obtain ⟨t, ht, htt⟩ := det_posDef_sesq hW hv
  have htC : sesq W v v ≠ 0 := by
    rw [htt]
    exact Complex.ofReal_ne_zero.2 ht.ne'
  let c : ℂ := sesq W v y / sesq W v v
  let q : Fin d → ℂ := y - c • v
  have hvq : sesq W v q = 0 := by
    change sesq W v (y - c • v) = 0
    rw [det_sesq_sub_right, det_sesq_smul_right]
    change sesq W v y - sesq W v y / sesq W v v * sesq W v v = 0
    rw [div_mul_cancel₀ _ htC, sub_self]
  have hqv : sesq W q v = 0 := by
    have h1 := det_sesq_star W v q
    rw [det_transpose_eq hW, hvq, star_zero] at h1
    exact h1.symm
  have hq : q ≠ 0 := by
    intro h0
    have hyv : y = c • v := sub_eq_zero.1 h0
    obtain ⟨r, hr, hrr⟩ := det_posDef_sesq hW hy
    have h1 : sesq Q y y = (z₁ : ℂ) * sesq W y y := by
      have h2 : sesq Q y (c • v) = (z₁ : ℂ) * sesq W y (c • v) := by
        rw [det_sesq_smul_right, det_sesq_smul_right, hQv]
        ring
      rwa [← hyv] at h2
    rw [hQy, hrr] at h1
    exact hne (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1)
  have hWqy : sesq W q q = sesq W q y := by
    change sesq W q (y - c • v) = _
    rw [det_sesq_sub_right, det_sesq_smul_right, hqv, mul_zero, sub_zero]
  have hQq : sesq Q q q = z * sesq W q q := by
    rw [hWqy]
    change sesq Q q (y - c • v) = _
    rw [det_sesq_sub_right, det_sesq_smul_right, hQv, hqv, hQy, mul_zero, mul_zero, sub_zero]
  obtain ⟨s, hs⟩ := det_normalise hW hv
  obtain ⟨r, hr⟩ := det_normalise hW hq
  refine ⟨(s : ℂ) • v, (r : ℂ) • q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_sesq_scale, hs]
  · rw [det_sesq_scale, hr]
  · rw [det_sesq_scale, hvq, mul_zero]
  · rw [det_sesq_scale, hQv]
    linear_combination (z₁ : ℂ) * hs
  · rw [det_sesq_scale, hQq]
    linear_combination z * hr

/-- The diagonal part of `y* Q y` between `m |y|²` and `(1 + ρ) |y|²`. -/
lemma det_diag_sum_bounds (h : CritData W l δ ρ η k w m) (y : Fin d → ℂ) :
    m * nsq y ≤ ∑ i, W i i * ‖y i‖ ^ 2 ∧ ∑ i, W i i * ‖y i‖ ^ 2 ≤ (1 + ρ) * nsq y := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h.diag_low i) (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [(abs_le.1 (h.diag_near i)).2]

/-- Arithmetic of `other_root_bounds`. `N, N₁` are the norms, `D, D₁` the diagonal parts,
`A` stands for `2 l ‖y* K y‖`. -/
lemma det_root_arith {N N₁ D D₁ A b : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hk : 0 ≤ k)
    (hm : 0 < m) (hw : 0 < w) (hN : 0 < N) (hD : m * N ≤ D) (hDu : D ≤ (1 + ρ) * N)
    (hD₁ : D₁ ≤ (1 + ρ) * N₁) (hp : l * (N₁ + N) ≤ 2 - δ) (hN1 : l * N ≤ 1)
    (hN₁1 : l * N₁ ≤ 1) (hwN : 1 ≤ w * N) (hb : |b| ≤ A) (hA0 : 0 ≤ A) (hAη : A ≤ η)
    (hAk : A ≤ 2 * l * (k * N)) :
    0 < l * D ∧ l * D + l * D₁ ≤ 2 - δ + 2 * ρ ∧ b ^ 2 ≤ (2 * k / m * η) * (l * D) ∧
      l ^ 2 ≤ (l * w / m) * (l * D) := by
  have hinv : m⁻¹ * m = 1 := inv_mul_cancel₀ hm.ne'
  refine ⟨mul_pos hl (lt_of_lt_of_le (mul_pos hm hN) hD), ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hDu hl.le
    have h2 := mul_le_mul_of_nonneg_left hD₁ hl.le
    have h3 := mul_le_mul_of_nonneg_left hN1 hρ
    have h4 := mul_le_mul_of_nonneg_left hN₁1 hρ
    have h5 : l * ((1 + ρ) * N) = l * N + ρ * (l * N) := by ring
    have h6 : l * ((1 + ρ) * N₁) = l * N₁ + ρ * (l * N₁) := by ring
    have h7 : l * (N₁ + N) = l * N₁ + l * N := by ring
    linarith
  · have h1 : b ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg b) hb 2
    have h2 : A ^ 2 ≤ η * (2 * l * (k * N)) := by
      rw [sq]
      exact mul_le_mul hAη hAk hA0 hη
    have hcoef : 0 ≤ 2 * k / m * η :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two hk) hm.le) hη
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hl.le) hcoef
    have h4 : 2 * k / m * η * (l * (m * N)) = η * (2 * l * (k * N)) := by
      linear_combination (2 * k * η * l * N) * hinv
    linarith
  · have hcoef : 0 ≤ l * w / m := div_nonneg (mul_nonneg hl.le hw.le) hm.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hl.le) hcoef
    have h4 : l * w / m * (l * (m * N)) = l ^ 2 * (w * N) := by
      linear_combination (l ^ 2 * w * N) * hinv
    have h5 := mul_le_mul_of_nonneg_left hwN (sq_nonneg l)
    linarith

/-- Draft A.2 and the estimates of A.3, for one eigenvalue `z ≠ z₁`.
Sketch: with `y'` above, `z.re = l Σ W_ii |y'_i|^2`, `|z.im| = 2l ‖sesq K y' y'‖`; use `pair_bound`,
`l_nsq_le`, `diag_near`, `diag_low`, `normW`, `normK`, `normE`. -/
theorem other_root_bounds (h : CritData W l δ ρ η k w m) (z₁ : ℝ) (z : ℂ) (hne : z ≠ (z₁ : ℂ))
    (u : Fin d → ℝ) (hu : u ≠ 0) (hu0 : (z₁ • W - Qmat W l) *ᵥ u = 0)
    (y : Fin d → ℂ) (hy : y ≠ 0) (hy0 : (z • cx W - cx (Qmat W l)) *ᵥ y = 0) :
    0 < z.re ∧ z.re + z₁ ≤ 2 - δ + 2 * ρ ∧ z.im ^ 2 ≤ (2 * k / m * η) * z.re ∧
      l ^ 2 ≤ (l * w / m) * z.re := by
  obtain ⟨u', y', hu1, hy1, huy, hQu, hQy⟩ :=
    exists_orthogonal_rayleigh h.posDef (Qmat W l) z₁ z hne u hu hu0 y hy hy0
  have hl := h.l_pos
  have hsym := det_transpose_eq h.posDef
  have hu1' : (sesq W u' u').re = 1 := by rw [hu1, Complex.one_re]
  have hy1' : (sesq W y' y').re = 1 := by rw [hy1, Complex.one_re]
  have hzre : z.re = l * ∑ i, W i i * ‖y' i‖ ^ 2 := by
    rw [← (det_Q_self W hsym l y').1, hQy]
  have hzim : z.im = 2 * l * (sesq (skewK W) y' y').im := by
    rw [← (det_Q_self W hsym l y').2, hQy]
  have hz₁ : z₁ = l * ∑ i, W i i * ‖u' i‖ ^ 2 := by
    rw [← (det_Q_self W hsym l u').1, hQu, Complex.ofReal_re]
  have hw : 0 < w := lt_of_lt_of_le h.m_pos h.m_le_w
  have hwN := h.normW y'
  rw [hy1'] at hwN
  have hN : 0 < nsq y' := by
    rcases (det_nsq_nonneg y').eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hwN
      linarith
    · exact h0
  have hN1 := l_nsq_le h y'
  rw [hy1'] at hN1
  have hN₁1 := l_nsq_le h u'
  rw [hu1'] at hN₁1
  have h2l : 0 ≤ 2 * l := by linarith
  have hE := h.normE y' y'
  rw [hy1', Real.sqrt_one, mul_one, mul_one] at hE
  have hb : |2 * l * (sesq (skewK W) y' y').im| ≤ 2 * l * ‖sesq (skewK W) y' y'‖ := by
    rw [abs_mul, abs_of_nonneg h2l]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) h2l
  have hfin := det_root_arith (δ := δ) hl h.ρ_nonneg h.η_nonneg h.k_nonneg h.m_pos hw hN
    (det_diag_sum_bounds h y').1 (det_diag_sum_bounds h y').2 (det_diag_sum_bounds h u').2
    (pair_bound h u' y' hu1 hy1 huy) hN1 hN₁1 hwN hb (mul_nonneg h2l (norm_nonneg _)) hE
    (mul_le_mul_of_nonneg_left (h.normK y') h2l)
  rw [hzre, hzim, hz₁]
  exact hfin

/-! ### D.3 Real arithmetic -/

lemma comparison_arith {l a b δ ρ c₁ c₂ z₁ : ℝ} (ha : 0 < a) (hb : b ^ 2 ≤ c₁ * a)
    (hl : l ^ 2 ≤ c₂ * a) (hc : 2 * ρ + c₁ + c₂ ≤ δ / 2) (hsum : a + z₁ ≤ 2 - δ + 2 * ρ)
    (hz : 1 - δ / 4 < z₁) (hz0 : 0 < z₁) :
    z₁ * (a ^ 2 + b ^ 2 + l ^ 2) < a * (z₁ ^ 2 + l ^ 2) := by
  have h1 : a + c₁ + c₂ < z₁ := by linarith
  have h2 : a ^ 2 + b ^ 2 + l ^ 2 < a * z₁ := by
    nlinarith [mul_lt_mul_of_pos_left h1 ha]
  have h3 := mul_lt_mul_of_pos_left h2 hz0
  nlinarith [mul_nonneg ha.le (sq_nonneg l)]

/-- `lam = (z - l)/(z + l)`; larger `Re z/(|z|^2 + l^2)` means smaller modulus. -/
lemma mobius_lt {l z₁ : ℝ} {z : ℂ} (hl : 0 < l) (hz : 0 < z.re) (hz₁ : l < z₁)
    (h : z₁ * (z.re ^ 2 + z.im ^ 2 + l ^ 2) < z.re * (z₁ ^ 2 + l ^ 2)) :
    ‖(z - l) / (z + l)‖ < (z₁ - l) / (z₁ + l) := by
  have hzl : z + (l : ℂ) ≠ 0 := by
    intro h0
    have h0' := congrArg Complex.re h0
    simp at h0'
    linarith
  have hp : 0 < ‖z + (l : ℂ)‖ := norm_pos_iff.2 hzl
  have hq : 0 < z₁ + l := by linarith
  rw [norm_div, div_lt_div_iff₀ hp hq]
  have e1 : ‖z - (l : ℂ)‖ ^ 2 = (z.re - l) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have e2 : ‖z + (l : ℂ)‖ ^ 2 = (z.re + l) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hp.le) ?_
  rw [mul_pow, mul_pow, e1, e2]
  nlinarith [mul_lt_mul_of_pos_left h hl]

/-! ### D.4 The criterion -/

/-- The pencil conclusion: the same shape as `DomReal`. -/
def PencilDom (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Pencil W (r : ℂ) ∧
    ∀ lam : ℂ, Pencil W lam → lam ≠ (r : ℂ) → ‖lam‖ < r

/-- Change of variable `lam = (z - l)/(z + l)` between the two pencils:
`(z + l)((lam - 1) low W + W) = z W - Q`. -/
lemma pencil_iff (hl : l ≠ 0) (z : ℂ) (hz : z + l ≠ 0) :
    Pencil W ((z - l) / (z + l)) ↔
      ∃ y : Fin d → ℂ, y ≠ 0 ∧ (z • cx W - cx (Qmat W l)) *ᵥ y = 0 := by
  have hlam : (z + l) * ((z - l) / (z + l) - 1) = -(2 * (l : ℂ)) := by
    have h1 : (z - l) / (z + l) * (z + l) = z - l := div_mul_cancel₀ _ hz
    linear_combination h1
  have hmat : (z + l) • (((z - l) / (z + l) - 1) • cx (low W) + cx W) =
      z • cx W - cx (Qmat W l) := by
    ext i j
    have hQ : cx (Qmat W l) i j = (l : ℂ) * (2 * (low W i j : ℂ) - (W i j : ℂ)) := by
      have h1 : Qmat W l i j = l * (2 * low W i j - W i j) := rfl
      rw [cx_apply, h1]
      push_cast
      ring
    rw [Matrix.sub_apply, hQ]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, cx_apply]
    linear_combination (low W i j : ℂ) * hlam
  unfold Pencil
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [← hmat, Matrix.smul_mulVec, smul_eq_zero]
  exact ⟨Or.inr, fun h0 => h0.resolve_left hz⟩

/-- `lam = 1` is excluded because `W` is invertible, so every `lam` has the form above, with
`z = l (1 + lam)/(1 - lam)`; then `z + l = 2 l/(1 - lam) ≠ 0`. -/
lemma exists_z_of_pencil (hW : W.PosDef) (hl : 0 < l) (lam : ℂ) (h : Pencil W lam) :
    ∃ z : ℂ, z + l ≠ 0 ∧ lam = (z - l) / (z + l) := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hne : 1 - lam ≠ 0 := by
    intro h0
    have hlam : lam = 1 := (sub_eq_zero.1 h0).symm
    obtain ⟨y, hy, hy0⟩ := h
    rw [hlam, sub_self, zero_smul, zero_add] at hy0
    obtain ⟨t, ht, htt⟩ := det_posDef_sesq hW hy
    unfold sesq at htt
    rw [hy0, dotProduct_zero] at htt
    exact Complex.ofReal_ne_zero.2 ht.ne' htt.symm
  have hi : (1 - lam) * (1 - lam)⁻¹ = 1 := mul_inv_cancel₀ hne
  have h1 : (l : ℂ) * (1 + lam) / (1 - lam) + l = 2 * l / (1 - lam) := by
    linear_combination (-(l : ℂ)) * hi
  have h2 : (l : ℂ) * (1 + lam) / (1 - lam) - l = 2 * l * lam / (1 - lam) := by
    linear_combination (l : ℂ) * hi
  have h3 : (2 * l / (1 - lam) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hlC) hne
  refine ⟨(l : ℂ) * (1 + lam) / (1 - lam), ?_, ?_⟩
  · rw [h1]
    exact h3
  · rw [h1, h2, eq_div_iff h3]
    ring

/-- **Part (d), main version.** One threshold line covers both sources: it is implied by the
draft's constants, and differs from proof.md (2) only by the extra term `2ρ`. -/
theorem criterion (h : CritData W l δ ρ η k w m) (hs1 : ρ + η < δ / 4)
    (hs2 : 2 * ρ + 2 * k / m * η + l * w / m ≤ δ / 2) : PencilDom W := by
  obtain ⟨z₁, hz₁, u, hu, hu0⟩ := exists_real_root h hs1
  have hl := h.l_pos
  have hδ := h.δ_pos
  have hδ1 := h.δ_lt
  have hzlow : 1 - δ / 4 < z₁ := by linarith [(abs_lt.1 hz₁).1]
  have hz0 : 0 < z₁ := by linarith
  have hlw : l ≤ l * w / m := by
    rw [le_div_iff₀ h.m_pos]
    exact mul_le_mul_of_nonneg_left h.m_le_w hl.le
  have hkη : 0 ≤ 2 * k / m * η :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two h.k_nonneg) h.m_pos.le) h.η_nonneg
  have hlz : l < z₁ := by linarith [h.ρ_nonneg]
  have hq : 0 < z₁ + l := by linarith
  have hqC : (z₁ : ℂ) + (l : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨(z₁ - l) / (z₁ + l), div_pos (by linarith) hq, (div_lt_one hq).2 (by linarith), ?_, ?_⟩
  · push_cast
    refine (pencil_iff hl.ne' (z₁ : ℂ) hqC).2 ⟨fun i => (u i : ℂ), ?_, ?_⟩
    · intro h0
      exact hu (funext fun i => by simpa using congrFun h0 i)
    · exact det_eigen_cast (Qmat W l) z₁ u hu0
  · intro lam hlam hne
    obtain ⟨z, hz, rfl⟩ := exists_z_of_pencil h.posDef hl lam hlam
    obtain ⟨y, hy, hy0⟩ := (pencil_iff hl.ne' z hz).1 hlam
    have hzz : z ≠ (z₁ : ℂ) := by
      rintro rfl
      exact hne (by push_cast; rfl)
    obtain ⟨ha, hsum, hb, hl2⟩ := other_root_bounds h z₁ z hzz u hu hu0 y hy hy0
    exact mobius_lt hl ha hlz (comparison_arith ha hb hl2 hs2 hsum hzlow hz0)

/-- The draft's section A, with its own constants. -/
theorem criterion_draft (h : CritData W l δ ρ η k w m) (h1 : ρ ≤ δ / 16) (h2 : ρ + η < δ / 4)
    (h3 : 2 * k / m * η + l * w / m ≤ δ / 8) : PencilDom W :=
  criterion h h2 (by linarith [h.δ_pos])

end Criterion

/-! ### D.5 Interface with the probability half -/

section Interface

open OMA.S_mo_485413_large_power

theorem domReal_of_pencilDom {d : ℕ} (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (v : Fin d → UnitSphere d) (hx : HasDirections x c v) (h : PencilDom (wish x)) :
    DomReal (matA v) := by
  obtain ⟨r, h0, h1, hr, hd⟩ := h
  refine ⟨r, h0, h1, (mem_spectrum_matA_iff x c v hx _).2 hr, fun z hz hne => ?_⟩
  exact hd z ((mem_spectrum_matA_iff x c v hx z).1 hz) hne

/-- What the probability half must deliver: for each `d` a set of directions `v`, each coming from
some columns `x` with `PencilDom (wish x)`, whose complement has outer measure tending to 0. -/
theorem registry_of_pencil (Good : ∀ d, Set (Fin d → UnitSphere d))
    (hG : ∀ d, ∀ v ∈ Good d, ∃ x c, HasDirections x c v ∧ PencilDom (wish x))
    (hP : Tendsto (fun d => law d (Good d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) :=
  registry_of_good Good (fun d v hv => by
    obtain ⟨x, c, hx, h⟩ := hG d v hv
    exact domReal_of_pencilDom x c v hx h) hP

end Interface

end B301
end

/-! # Module ProbLaw -/
section
/- B3-01 probability half: Parts 0 to 3: model, registry law, invertibility, tails -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

/-- The ambient space. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A `d x d` real matrix, stored as its `d` columns. Using columns avoids any need for a
`MeasurableSpace` instance on `Matrix`. -/
abbrev Cols (d : ℕ) : Type := Fin d → E d

/-- Independent standard Gaussian columns. -/
def gaussCols (d : ℕ) : Measure (Cols d) := Measure.pi fun _ => stdGaussian (E d)

instance (d : ℕ) : IsProbabilityMeasure (gaussCols d) := by
  unfold gaussCols; infer_instance

/-- One-dimensional standard Gaussian. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The matrix with columns `x j`: entry (row `i`, column `j`) is `x j i`. -/
def colMat {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => x j i

/-- `M = Xᵀ X`, as Mathlib's Gram matrix of the columns. `W = M / d`. -/
abbrev gramM {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := Matrix.gram ℝ x

/-- `R = M⁻¹` (Mathlib's total inverse; only meaningful when the columns are independent). -/
def invM {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := (gramM x)⁻¹

/-- Smallest eigenvalue of `M`, in variational form, so no spectral choice is needed. -/
def lamMin {d : ℕ} (x : Cols d) : ℝ :=
  sInf ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1)

/-- Largest eigenvalue of `M` (`= ‖M‖`), in variational form. -/
def lamMax {d : ℕ} (x : Cols d) : ℝ :=
  sSup ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1)

/-- `Sig = ∑ l_1 / l_i = l_1 tr M⁻¹` (scale invariant, so `M` and `W` agree). -/
def Sig {d : ℕ} (x : Cols d) : ℝ := lamMin x * (invM x).trace

/-- Bridge to the deterministic half. -/
theorem gramM_eq {d : ℕ} (x : Cols d) : gramM x = (colMat x).transpose * colMat x := by
  ext i j
  simp [gramM, colMat, Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

theorem pl_continuous_coord {d : ℕ} (i : Fin d) : Continuous fun y : E d => y i := by
  first
    | exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
    | fun_prop

theorem pl_continuous_entry {d : ℕ} (i j : Fin d) : Continuous fun x : Cols d => x j i :=
  (pl_continuous_coord i).comp (continuous_apply j)

/-- Joint continuity of the quadratic form behind `lamMin` and `lamMax`. -/
theorem pl_continuous_form (d : ℕ) :
    Continuous fun p : Cols d × E d => ‖∑ j, p.2 j • p.1 j‖ ^ 2 := by
  have h : Continuous fun p : Cols d × E d => ∑ j, p.2 j • p.1 j :=
    continuous_finsetSum _ fun j _ =>
      ((pl_continuous_coord j).comp continuous_snd).smul
        ((continuous_apply j).comp continuous_fst)
  exact h.norm.pow 2

/-- Used for every measurability claim about `lamMin`. -/
theorem continuous_lamMin (d : ℕ) : Continuous (lamMin : Cols d → ℝ) := by
  have h := IsCompact.continuous_sInf
    (f := fun (x : Cols d) (c : E d) => ‖∑ j, c j • x j‖ ^ 2)
    (isCompact_sphere (0 : E d) 1) (by have h := pl_continuous_form d; exact h)
  exact h

theorem continuous_lamMax (d : ℕ) : Continuous (lamMax : Cols d → ℝ) := by
  have h := IsCompact.continuous_sSup
    (f := fun (x : Cols d) (c : E d) => ‖∑ j, c j • x j‖ ^ 2)
    (isCompact_sphere (0 : E d) 1) (by have h := pl_continuous_form d; exact h)
  exact h

theorem pl_continuous_gramM (d : ℕ) : Continuous fun x : Cols d => gramM x := by
  refine continuous_matrix fun i j => ?_
  have hi : Continuous fun x : Cols d => x i := continuous_apply i
  have hj : Continuous fun x : Cols d => x j := continuous_apply j
  have h : Continuous fun x : Cols d => ⟪x i, x j⟫ := by fun_prop
  exact h

theorem measurable_invM_entry {d : ℕ} (a b : Fin d) :
    Measurable (fun x : Cols d => invM x a b) := by
  have h : (fun x : Cols d => invM x a b)
      = fun x : Cols d => ((gramM x).det)⁻¹ * (gramM x).adjugate a b := by
    funext x
    rw [invM, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have h1 : Measurable fun x : Cols d => (gramM x).det :=
    (pl_continuous_gramM d).matrix_det.measurable
  have h2 : Measurable fun x : Cols d => (gramM x).adjugate a b :=
    ((pl_continuous_gramM d).matrix_adjugate.matrix_elem a b).measurable
  rw [h]
  exact h1.inv.mul h2

/-! ## Part 1 (a). Normalised Gaussian columns have the registry law. BOTH ROUTES -/

/-- Direction of a vector, with a fallback `e` at the origin. Taking `e : UnitSphere d` as an
argument encodes `d ≥ 1` (the sphere is empty for `d = 0`). -/
def dir {d : ℕ} (e : UnitSphere d) (x : E d) : UnitSphere d :=
  if h : x = 0 then e
  else ⟨‖x‖⁻¹ • x, by
    have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [norm_smul, hx]⟩

theorem measurable_dir {d : ℕ} (e : UnitSphere d) : Measurable (dir e) := by
  have hval : Measurable (fun x : E d => if x = 0 then (e : E d) else ‖x‖⁻¹ • x) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hmem : ∀ x : E d, (if x = 0 then (e : E d) else ‖x‖⁻¹ • x) ∈ Metric.sphere (0 : E d) 1 := by
    intro x
    have h := (dir e x).2
    unfold dir at h
    split_ifs at h ⊢ <;> simpa using h
  have hdir : dir e = fun x => ⟨_, hmem x⟩ := by
    funext x
    apply Subtype.ext
    unfold dir
    split_ifs <;> rfl
  rw [hdir]
  exact hval.subtype_mk

/-- Absolute continuity passes to finite products of one measure.
No ready `Measure.pi` version was found at the pin; `AbsolutelyContinuous.prod` was. -/
theorem pi_absolutelyContinuous {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have e1 := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) (fun _ => μ) 0
    have e2 := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) (fun _ => ν) 0
    have hp := h.prod ih
    rw [← (MeasurePreserving.symm _ e1).map_eq, ← (MeasurePreserving.symm _ e2).map_eq]
    exact hp.map (MeasurableEquiv.measurable _)

theorem stdGaussian_ac_volume (d : ℕ) : stdGaussian (E d) ≪ (volume : Measure (E d)) := by
  have h1 : (Measure.pi fun _ : Fin d => γ) ≪ Measure.pi fun _ : Fin d => (volume : Measure ℝ) :=
    pi_absolutelyContinuous _ _ (gaussianReal_absolutelyContinuous 0 one_ne_zero) d
  have h2 := h1.map (WithLp.measurable_toLp 2 (Fin d → ℝ))
  rw [map_pi_eq_stdGaussian, ← volume_pi, (PiLp.volume_preserving_toLp (Fin d)).map_eq] at h2
  exact h2

/-- Almost-sure non-vanishing of one column. Needs `d ≥ 1`: for `d = 0` it is false. -/
theorem stdGaussian_ne_zero {d : ℕ} (hd : 0 < d) : ∀ᵐ x ∂stdGaussian (E d), x ≠ 0 := by
  haveI : Nontrivial (E d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hvol : (volume : Measure (E d)) {0} = 0 := measure_singleton _
  have hstd : stdGaussian (E d) {0} = 0 := stdGaussian_ac_volume d hvol
  exact compl_mem_ae_iff.mpr hstd

theorem gaussCols_ne_zero {d : ℕ} (hd : 0 < d) : ∀ᵐ x ∂gaussCols d, ∀ j, x j ≠ 0 := by
  refine ae_all_iff.mpr fun j => ?_
  exact (measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j).quasiMeasurePreserving.ae
    (stdGaussian_ne_zero hd)

/-- Radial density of the standard Gaussian on `ℝ^d`. -/
def radialPDF (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-r ^ 2 / 2))

theorem pl_measurable_radialPDF (d : ℕ) : Measurable (radialPDF d) := by
  unfold radialPDF
  exact Measurable.ennreal_ofReal (by fun_prop)

/-- Tonelli for a finite product of one-variable functions. No ready version was found. -/
theorem pl_lintegral_pi_prod {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : Fin n → Measure α)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty]
    simp
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) μ 0
    have hg : Measurable fun z : Fin n → α => ∏ j, f j.succ (z j) :=
      Finset.measurable_fun_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have hG : Measurable fun p : α × (Fin n → α) => f 0 p.1 * ∏ j, f j.succ (p.2 j) :=
      ((hf 0).comp measurable_fst).mul (hg.comp measurable_snd)
    have hpt : ∀ x : Fin (n + 1) → α, ∏ i, f i (x i)
        = f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).1
          * ∏ j, f j.succ
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).2 j) := by
      intro x
      have h1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).1 = x 0 := rfl
      have h2 : ∀ j : Fin n,
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).2 j = x j.succ := by
        intro j
        change x ((0 : Fin (n + 1)).succAbove j) = x j.succ
        rw [Fin.zero_succAbove]
      rw [Fin.prod_univ_succ, h1]
      congr 1
    have hih : ∫⁻ z : Fin n → α, ∏ j, f j.succ (z j)
          ∂(Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j))
        = ∏ j, ∫⁻ y, f j.succ y ∂μ ((0 : Fin (n + 1)).succAbove j) := ih (fun j => μ ((0 : Fin (n + 1)).succAbove j)) (fun j => f j.succ)
      (fun j => hf j.succ)
    calc ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ
        = ∫⁻ x, f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).1
            * ∏ j, f j.succ
              (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).2 j)
            ∂Measure.pi μ := lintegral_congr hpt
      _ = ∫⁻ p : α × (Fin n → α), f 0 p.1 * ∏ j, f j.succ (p.2 j)
            ∂((μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j))) :=
          hmp.lintegral_comp hG
      _ = (∫⁻ y, f 0 y ∂μ 0) * ∫⁻ z : Fin n → α, ∏ j, f j.succ (z j)
            ∂(Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
          lintegral_prod_mul (f := f 0) (g := fun z : Fin n → α => ∏ j, f j.succ (z j))
            (hf 0).aemeasurable hg.aemeasurable
      _ = ∏ i, ∫⁻ y, f i y ∂μ i := by
          rw [hih, Fin.prod_univ_succ]
          simp only [Fin.zero_succAbove]

/-- A product of measures with densities has the product density. -/
theorem pl_pi_withDensity {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (ν.withDensity f)] (n : ℕ) :
    (Measure.pi fun _ : Fin n => ν.withDensity f)
      = (Measure.pi fun _ : Fin n => ν).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  calc ((Measure.pi fun _ : Fin n => ν).withDensity fun x => ∏ i, f (x i)) (Set.pi Set.univ s)
      = ∫⁻ x in Set.pi Set.univ s, ∏ i, f (x i) ∂(Measure.pi fun _ : Fin n => ν) :=
        withDensity_apply _ (MeasurableSet.univ_pi hs)
    _ = ∫⁻ x, ∏ i, f (x i) ∂(Measure.pi fun i : Fin n => ν.restrict (s i)) := by
        rw [Measure.restrict_pi_pi]
    _ = ∏ i, ∫⁻ y, f y ∂(ν.restrict (s i)) :=
        pl_lintegral_pi_prod n (fun i => ν.restrict (s i)) (fun _ => f) (fun _ => hf)
    _ = ∏ i, (ν.withDensity f) (s i) :=
        Finset.prod_congr rfl fun i _ => (withDensity_apply f (hs i)).symm

theorem pl_pdf (y : ℝ) :
    gaussianPDFReal 0 1 y = (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero]

theorem pl_norm_sq_toLp {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : E d)‖ ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : E d)

theorem pl_prod_pdf {d : ℕ} (x : Fin d → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) = radialPDF d ‖(WithLp.toLp 2 x : E d)‖ := by
  have hsum : ∑ i, -x i ^ 2 / 2 = -‖(WithLp.toLp 2 x : E d)‖ ^ 2 / 2 := by
    rw [pl_norm_sq_toLp, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hreal : ∏ i, gaussianPDFReal 0 1 (x i)
      = (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖(WithLp.toLp 2 x : E d)‖ ^ 2 / 2) := by
    simp only [pl_pdf]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, hsum]
  unfold radialPDF
  rw [← hreal, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)]
  rfl

theorem pl_stdGaussian_eq_map (d : ℕ) :
    stdGaussian (E d) = (Measure.pi fun _ : Fin d => γ).map (WithLp.toLp 2) :=
  map_pi_eq_stdGaussian.symm

theorem pl_gamma_eq : γ = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
  gaussianReal_of_var_ne_zero 0 one_ne_zero

theorem pl_pi_gamma_eq (d : ℕ) : (Measure.pi fun _ : Fin d => γ)
    = (volume : Measure (Fin d → ℝ)).withDensity fun x => ∏ i, gaussianPDF 0 1 (x i) := by
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← pl_gamma_eq]
    infer_instance
  rw [pl_gamma_eq]
  exact pl_pi_withDensity (volume : Measure ℝ) (measurable_gaussianPDF 0 1) d

theorem stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian (E d) = (volume : Measure (E d)).withDensity (fun x => radialPDF d ‖x‖) := by
  have hT : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hR : Measurable fun x : E d => radialPDF d ‖x‖ :=
    (pl_measurable_radialPDF d).comp measurable_norm
  ext s hs
  have hvol : ∫⁻ x in (WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' s,
        radialPDF d ‖(WithLp.toLp 2 x : E d)‖
      = ∫⁻ y in s, radialPDF d ‖y‖ :=
    (PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_preimage hs hR
  rw [pl_stdGaussian_eq_map, pl_pi_gamma_eq, Measure.map_apply hT hs,
    withDensity_apply _ (hT hs), withDensity_apply _ hs, ← hvol]
  exact lintegral_congr fun x => pl_prod_pdf x

/-- The radial integral; its value is never needed, only that it is a constant in `s`. -/
def radialMass (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : Set.Ioi (0 : ℝ), radialPDF d r ∂Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)

/-- `dir` and the norm are the two polar coordinates of a non-zero vector. -/
theorem pl_dir_eq_fst {d : ℕ} (e : UnitSphere d) (x : ({0}ᶜ : Set (E d))) :
    dir e (x : E d) = (homeomorphUnitSphereProd (E d) x).1 := by
  have hx : (x : E d) ≠ 0 := x.2
  apply Subtype.ext
  have h1 : ((dir e (x : E d) : UnitSphere d) : E d) = ‖(x : E d)‖⁻¹ • (x : E d) := by
    simp only [dir, dif_neg hx]
  have h2 : ((homeomorphUnitSphereProd (E d) x).1 : E d) = ‖(x : E d)‖⁻¹ • (x : E d) := by
    simp
  exact h1.trans h2.symm

theorem pl_norm_eq_snd {d : ℕ} (x : ({0}ᶜ : Set (E d))) :
    ((homeomorphUnitSphereProd (E d) x).2 : ℝ) = ‖(x : E d)‖ := by
  simp

/-- Polar coordinates: the direction law is a multiple of `toSphere`. -/
theorem map_dir_apply {d : ℕ} (e : UnitSphere d) {s : Set (UnitSphere d)} (hs : MeasurableSet s) :
    (stdGaussian (E d)).map (dir e) s
      = (volume : Measure (E d)).toSphere s * radialMass d := by
  haveI : Nontrivial (E d) := by
    refine ⟨⟨(e : E d), 0, fun h => ?_⟩⟩
    have h1 : ‖(e : E d)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hpre : MeasurableSet (dir e ⁻¹' s) := measurable_dir e hs
  have hcompl : MeasurableSet ({0}ᶜ : Set (E d)) := (measurableSet_singleton 0).compl
  have hS : Measurable (s.indicator fun _ : UnitSphere d => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hr : Measurable fun r : Set.Ioi (0 : ℝ) => radialPDF d (r : ℝ) :=
    (pl_measurable_radialPDF d).comp measurable_subtype_coe
  have hH : Measurable fun p : UnitSphere d × Set.Ioi (0 : ℝ) =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * radialPDF d (p.2 : ℝ) :=
    (hS.comp measurable_fst).mul (hr.comp measurable_snd)
  have hpt : ∀ x : ({0}ᶜ : Set (E d)),
      (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) (x : E d)
        = s.indicator (fun _ => (1 : ℝ≥0∞)) (homeomorphUnitSphereProd (E d) x).1
          * radialPDF d ((homeomorphUnitSphereProd (E d) x).2 : ℝ) := by
    intro x
    rw [← pl_dir_eq_fst e x, pl_norm_eq_snd x]
    by_cases hxs : dir e (x : E d) ∈ s
    · have hxs' : (x : E d) ∈ dir e ⁻¹' s := hxs
      rw [Set.indicator_of_mem hxs', Set.indicator_of_mem hxs, one_mul]
    · have hxs' : (x : E d) ∉ dir e ⁻¹' s := hxs
      rw [Set.indicator_of_notMem hxs', Set.indicator_of_notMem hxs, zero_mul]
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  calc (stdGaussian (E d)).map (dir e) s
      = ∫⁻ x in dir e ⁻¹' s, radialPDF d ‖x‖ := by
        rw [Measure.map_apply (measurable_dir e) hs, stdGaussian_eq_withDensity,
          withDensity_apply _ hpre]
    _ = ∫⁻ x : E d, (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) x :=
        (lintegral_indicator hpre _).symm
    _ = ∫⁻ x in ({0}ᶜ : Set (E d)),
          (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (E d)),
          (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) (x : E d)
          ∂((volume : Measure (E d)).comap Subtype.val) :=
        (lintegral_subtype_comap hcompl _).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (E d)),
          s.indicator (fun _ => (1 : ℝ≥0∞)) (homeomorphUnitSphereProd (E d) x).1
            * radialPDF d ((homeomorphUnitSphereProd (E d) x).2 : ℝ)
          ∂((volume : Measure (E d)).comap Subtype.val) := lintegral_congr hpt
    _ = ∫⁻ p : UnitSphere d × Set.Ioi (0 : ℝ),
          s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * radialPDF d (p.2 : ℝ)
          ∂((volume : Measure (E d)).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))) :=
        hmp.lintegral_comp hH
    _ = (∫⁻ y : UnitSphere d, s.indicator (fun _ => (1 : ℝ≥0∞)) y
            ∂(volume : Measure (E d)).toSphere) * radialMass d :=
        lintegral_prod_mul (f := s.indicator fun _ : UnitSphere d => (1 : ℝ≥0∞))
          (g := fun r : Set.Ioi (0 : ℝ) => radialPDF d (r : ℝ))
          hS.aemeasurable hr.aemeasurable
    _ = (volume : Measure (E d)).toSphere s * radialMass d := by
        rw [lintegral_indicator_const hs, one_mul]

/-- A probability measure that is a multiple of `ν` is `ν` divided by its total mass. This is the
"total mass constant" step: no value for the sphere's area is required. -/
theorem eq_normalised {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    (C : ℝ≥0∞) (h : ∀ s, MeasurableSet s → μ s = ν s * C) :
    μ = (ν Set.univ)⁻¹ • ν := by
  have h1 : C * ν Set.univ = 1 := by
    rw [mul_comm, ← h _ MeasurableSet.univ, measure_univ]
  have hC : C = (ν Set.univ)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left h1
  ext s hs
  rw [h s hs, hC, Measure.smul_apply, smul_eq_mul, mul_comm]

/-- One normalised Gaussian vector is exactly `uniformSphere d`, for every `d ≥ 1`
(including `d = 1`, two points). -/
theorem map_dir_eq_uniformSphere {d : ℕ} (e : UnitSphere d) :
    (stdGaussian (E d)).map (dir e) = uniformSphere d := by
  haveI : IsProbabilityMeasure ((stdGaussian (E d)).map (dir e)) :=
    Measure.isProbabilityMeasure_map (measurable_dir e).aemeasurable
  exact eq_normalised _ _ (radialMass d) fun s hs => map_dir_apply e hs

/-- **(a)** The registry law is the pushforward of independent Gaussian columns. -/
theorem law_eq_map_gaussCols {d : ℕ} (e : UnitSphere d) :
    law d = (gaussCols d).map (fun x j => dir e (x j)) := by
  haveI : ∀ _ : Fin d, SigmaFinite ((stdGaussian (E d)).map (dir e)) := fun _ => by
    haveI : IsProbabilityMeasure ((stdGaussian (E d)).map (dir e)) :=
      Measure.isProbabilityMeasure_map (measurable_dir e).aemeasurable
    infer_instance
  unfold law gaussCols
  rw [Measure.pi_map_pi fun _ => (measurable_dir e).aemeasurable]
  simp only [map_dir_eq_uniformSphere]

/-- Transfer of a probability bound. `s` is the registry failure set in the application; it is
measurable because it is cut out by polynomials in the entries. -/
theorem law_apply {d : ℕ} (e : UnitSphere d) {s : Set (Fin d → UnitSphere d)}
    (hs : MeasurableSet s) : law d s = gaussCols d {x | (fun j => dir e (x j)) ∈ s} := by
  rw [law_eq_map_gaussCols e, Measure.map_apply _ hs]
  · rfl
  · exact measurable_pi_lambda _ fun j => (measurable_dir e).comp (measurable_pi_apply j)

/-! ## Part 2 (b). Almost-sure invertibility. BOTH ROUTES -/

theorem gaussCols_ac_volume (d : ℕ) : gaussCols d ≪ (volume : Measure (Cols d)) :=
  pi_absolutelyContinuous _ _ (stdGaussian_ac_volume d) d

/-- `X + t I` is singular for finitely many `t` only. -/
theorem finite_singular_shift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    {t : ℝ | (A + Matrix.scalar (Fin d) t).det = 0}.Finite := by
  have h := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  refine h.subset fun t ht => ?_
  simpa [Polynomial.IsRoot, Matrix.eval_charpoly, sub_neg_eq_add, add_comm] using ht

theorem pl_continuous_det (d : ℕ) : Continuous fun x : Cols d => (colMat x).det := by
  have h : Continuous fun x : Cols d => colMat x :=
    continuous_matrix fun i j => pl_continuous_entry i j
  exact h.matrix_det

/-- Moving the columns along the diagonal direction adds a scalar matrix. -/
theorem pl_colMat_shift {d : ℕ} (y : Cols d) (t : ℝ) :
    colMat (y + t • fun j : Fin d => (EuclideanSpace.single j (1 : ℝ) : E d))
      = colMat y + Matrix.scalar (Fin d) t := by
  ext i j
  change y j i + t * (EuclideanSpace.single j (1 : ℝ) : E d) i
    = y j i + Matrix.diagonal (fun _ : Fin d => t) i j
  rw [PiLp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, mul_one]
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- Lebesgue-almost every matrix is invertible. Fubini along the line `t ↦ X + t I`; no induction
over minors and no polynomial-zero-set theorem is needed. -/
theorem volume_ae_det_ne_zero (d : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Cols d)), (colMat x).det ≠ 0 := by
  have hs : MeasurableSet {x : Cols d | (colMat x).det ≠ 0} :=
    (isOpen_ne_fun (pl_continuous_det d) continuous_const).measurableSet
  refine ae_mem_of_ae_add_linearMap_mem
    (LinearMap.toSpanSingleton ℝ (Cols d)
      fun j : Fin d => (EuclideanSpace.single j (1 : ℝ) : E d))
    (volume : Measure ℝ) (volume : Measure (Cols d)) hs fun y => ?_
  have hz : (volume : Measure ℝ)
      {t : ℝ | (colMat y + Matrix.scalar (Fin d) t).det = 0} = 0 :=
    (finite_singular_shift (colMat y)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hz] with t ht
  change (colMat (y + t • fun j : Fin d => (EuclideanSpace.single j (1 : ℝ) : E d))).det ≠ 0
  rw [pl_colMat_shift]
  exact ht

/-- **(b)** -/
theorem gaussCols_ae_det_ne_zero (d : ℕ) : ∀ᵐ x ∂gaussCols d, (colMat x).det ≠ 0 :=
  (gaussCols_ac_volume d).ae_le (volume_ae_det_ne_zero d)

theorem linearIndependent_iff_det {d : ℕ} (x : Cols d) :
    LinearIndependent ℝ x ↔ (colMat x).det ≠ 0 := by
  have h1 : LinearIndependent ℝ (colMat x).col ↔ LinearIndependent ℝ x :=
    LinearMap.linearIndependent_iff (v := x)
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap (LinearEquiv.ker _)
  rw [← h1, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

theorem gaussCols_ae_posDef (d : ℕ) : ∀ᵐ x ∂gaussCols d, (gramM x).PosDef := by
  filter_upwards [gaussCols_ae_det_ne_zero d] with x hx
  exact Matrix.posDef_gram_of_linearIndependent ((linearIndependent_iff_det x).mpr hx)

/-! ## Part 3 (c). Projections, small balls, tails and union bounds. BOTH ROUTES -/

/-- `⟪y, x⟫` is `N(0, ‖y‖²)`. -/
theorem map_inner_stdGaussian {d : ℕ} (y : E d) :
    (stdGaussian (E d)).map (fun x => ⟪y, x⟫) = gaussianReal 0 (‖y‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (E d)) (innerSL ℝ y)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have hv : (‖y‖ ^ 2).toNNReal = ‖y‖₊ ^ 2 := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg ‖y‖)]
  rw [hv] at h
  exact h

/-- Two different coordinates of an i.i.d. family are an independent pair. -/
theorem pl_map_eval_pair {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    (Measure.pi fun _ : ι => μ).map (fun x => (x i, x j)) = μ.prod μ := by
  have hI : iIndepFun (fun (k : ι) (x : ι → α) => x k) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun (_ : ι) (y : α) => y) fun _ => measurable_id.aemeasurable
  have mi : AEMeasurable (fun x : ι → α => x i) (Measure.pi fun _ : ι => μ) :=
    (measurable_pi_apply i).aemeasurable
  have mj : AEMeasurable (fun x : ι → α => x j) (Measure.pi fun _ : ι => μ) :=
    (measurable_pi_apply j).aemeasurable
  have ei : (Measure.pi fun _ : ι => μ).map (fun x : ι → α => x i) = μ :=
    (measurePreserving_eval (fun _ : ι => μ) i).map_eq
  have ej : (Measure.pi fun _ : ι => μ).map (fun x : ι → α => x j) = μ :=
    (measurePreserving_eval (fun _ : ι => μ) j).map_eq
  have h := (indepFun_iff_map_prod_eq_prod_map_map mi mj).mp (hI.indepFun hij)
  rw [ei, ej] at h
  exact h

theorem pl_orthonormal_pair {d : ℕ} (w₀ w₁ : E d) (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h : ⟪w₀, w₁⟫ = 0) :
    w₀ ≠ w₁ ∧ Orthonormal ℝ ((↑) : ({w₀, w₁} : Set (E d)) → E d) := by
  classical
  have s₀ : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have s₁ : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h' : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm]; exact h
  have hne : w₀ ≠ w₁ := by
    intro heq
    rw [← heq, s₀] at h
    exact one_ne_zero h
  refine ⟨hne, orthonormal_subtype_iff_ite.mpr ?_⟩
  intro v hv w hw
  rcases (Set.mem_insert_iff.mp hv) with hv0 | hv1
  · rcases (Set.mem_insert_iff.mp hw) with hw0 | hw1
    · rw [hv0, hw0, if_pos rfl, s₀]
    · rw [hv0, Set.mem_singleton_iff.mp hw1, if_neg hne, h]
  · rcases (Set.mem_insert_iff.mp hw) with hw0 | hw1
    · rw [Set.mem_singleton_iff.mp hv1, hw0, if_neg hne.symm, h']
    · rw [Set.mem_singleton_iff.mp hv1, Set.mem_singleton_iff.mp hw1, if_pos rfl, s₁]

/-- Two orthonormal projections are independent standard Gaussians. -/
theorem map_pair_stdGaussian {d : ℕ} (w₀ w₁ : E d) (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h : ⟪w₀, w₁⟫ = 0) :
    (stdGaussian (E d)).map (fun x => (⟪w₀, x⟫, ⟪w₁, x⟫)) = γ.prod γ := by
  obtain ⟨hne, hv⟩ := pl_orthonormal_pair w₀ w₁ h₀ h₁ h
  obtain ⟨u, b, hu, hb⟩ := hv.exists_orthonormalBasis_extension
  have m₀ : w₀ ∈ u := Finset.mem_coe.mp (hu (Set.mem_insert w₀ {w₁}))
  have m₁ : w₁ ∈ u :=
    Finset.mem_coe.mp (hu (Set.mem_insert_of_mem w₀ (Set.mem_singleton w₁)))
  have b₀ : b ⟨w₀, m₀⟩ = w₀ := congrFun hb ⟨w₀, m₀⟩
  have b₁ : b ⟨w₁, m₁⟩ = w₁ := congrFun hb ⟨w₁, m₁⟩
  have hij : (⟨w₀, m₀⟩ : u) ≠ ⟨w₁, m₁⟩ := fun heq => hne (congrArg Subtype.val heq)
  have c₀ : ∀ y : u → ℝ, ⟪w₀, ∑ i, y i • b i⟫ = y ⟨w₀, m₀⟩ := by
    intro y
    have := b.orthonormal.inner_right_fintype y ⟨w₀, m₀⟩
    rwa [b₀] at this
  have c₁ : ∀ y : u → ℝ, ⟪w₁, ∑ i, y i • b i⟫ = y ⟨w₁, m₁⟩ := by
    intro y
    have := b.orthonormal.inner_right_fintype y ⟨w₁, m₁⟩
    rwa [b₁] at this
  have hm1 : Measurable fun x : E d => (⟪w₀, x⟫, ⟪w₁, x⟫) :=
    Continuous.measurable (by fun_prop)
  have hm2 : Measurable fun y : u → ℝ => ∑ i, y i • b i :=
    Continuous.measurable (by fun_prop)
  have hcomp : (fun x : E d => (⟪w₀, x⟫, ⟪w₁, x⟫)) ∘ (fun y : u → ℝ => ∑ i, y i • b i)
      = fun y : u → ℝ => (y ⟨w₀, m₀⟩, y ⟨w₁, m₁⟩) := by
    funext y
    exact Prod.ext (c₀ y) (c₁ y)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map hm1 hm2, hcomp]
  exact pl_map_eval_pair γ hij

theorem gaussian_tail (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 v {z | a ≤ |z|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
  have hsg : HasSubgaussianMGF (fun z : ℝ => z) v (gaussianReal 0 v) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by
      rw [mgf_fun_id_gaussianReal]
      exact le_of_eq (by simp)⟩
  have hpos : 0 ≤ Real.exp (-a ^ 2 / (2 * v)) := (Real.exp_pos _).le
  have h1 : gaussianReal 0 v {z | a ≤ z} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hpos).mpr (hsg.measure_ge_le ha)
  have h2 : gaussianReal 0 v {z | a ≤ -z} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hpos).mpr (hsg.neg.measure_ge_le ha)
  calc gaussianReal 0 v {z | a ≤ |z|}
      ≤ gaussianReal 0 v ({z | a ≤ z} ∪ {z | a ≤ -z}) :=
        measure_mono fun z hz => (le_abs.mp (show a ≤ |z| from hz)).elim
          (fun h => Or.inl h) (fun h => Or.inr h)
    _ ≤ gaussianReal 0 v {z | a ≤ z} + gaussianReal 0 v {z | a ≤ -z} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v)))
          + ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add hpos hpos, two_mul (Real.exp _)]

/-- Small-ball bound; the true constant is `2/√(2π) < 1`. -/
theorem gaussian_small_ball {a : ℝ} (ha : 0 ≤ a) :
    γ {z | |z| < a} ≤ ENNReal.ofReal a := by
  have hset : {z : ℝ | |z| < a} = Set.Ioo (-a) a := by
    ext z
    exact (abs_lt : |z| < a ↔ -a < z ∧ z < a)
  have hsqrt : 2 ≤ √(2 * Real.pi) :=
    (Real.le_sqrt' (by norm_num)).mpr (by nlinarith [Real.pi_gt_three])
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc2 : (√(2 * Real.pi))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hsqrt
  have hpt : ∀ z : ℝ, gaussianPDF 0 1 z ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
    intro z
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pl_pdf]
    refine mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg z
    linarith
  calc γ {z | |z| < a} = ∫⁻ z in Set.Ioo (-a) a, gaussianPDF 0 1 z := by
        rw [hset]
        exact gaussianReal_apply 0 one_ne_zero _
    _ ≤ ∫⁻ _z in Set.Ioo (-a) a, ENNReal.ofReal (√(2 * Real.pi))⁻¹ :=
        lintegral_mono fun z => hpt z
    _ = ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ENNReal.ofReal (a - -a) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (a - -a)) := (ENNReal.ofReal_mul hc).symm
    _ ≤ ENNReal.ofReal a := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (√(2 * Real.pi))⁻¹ * (a - -a) ≤ 2⁻¹ * (a - -a) :=
          mul_le_mul_of_nonneg_right hc2 (by linarith)
        linarith

theorem pl_integrable_sq : Integrable (fun z : ℝ => z ^ 2) γ :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq

theorem pl_integral_sq : ∫ z : ℝ, z ^ 2 ∂γ = 1 := by
  have h := variance_of_integral_eq_zero (X := fun x : ℝ => x) (μ := γ)
    measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_fun_id_gaussianReal, NNReal.coe_one] at h
  exact h.symm

theorem lintegral_abs_gaussian_le : ∫⁻ z, ENNReal.ofReal |z| ∂γ ≤ 1 := by
  have h1 : ∫ _z : ℝ, (1 : ℝ) ∂γ = 1 := by simp
  have hI : Integrable (fun z : ℝ => (1 + z ^ 2) / 2) γ :=
    ((integrable_const (1 : ℝ)).add pl_integrable_sq).div_const 2
  have hi : ∫ z : ℝ, (1 + z ^ 2) / 2 ∂γ = 1 := by
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) pl_integrable_sq, h1,
      pl_integral_sq]
    norm_num
  have hnn : ∀ z : ℝ, 0 ≤ (1 + z ^ 2) / 2 := fun z => by positivity
  calc ∫⁻ z, ENNReal.ofReal |z| ∂γ
      ≤ ∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2) / 2) ∂γ := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        have h2 := sq_nonneg (|z| - 1)
        have h3 := sq_abs z
        nlinarith [h2, h3]
    _ = ENNReal.ofReal (∫ z : ℝ, (1 + z ^ 2) / 2 ∂γ) :=
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn)).symm
    _ = 1 := by rw [hi, ENNReal.ofReal_one]

/-- `Pr(|b₁| < t |b₀|) ≤ t`. Replaces the arcsine/Cauchy computation. -/
theorem gaussian_ratio {t : ℝ} (ht : 0 ≤ t) :
    (γ.prod γ) {p : ℝ × ℝ | |p.2| < t * |p.1|} ≤ ENNReal.ofReal t := by
  have hm : MeasurableSet {p : ℝ × ℝ | |p.2| < t * |p.1|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.prod_apply hm]
  calc ∫⁻ z, γ (Prod.mk z ⁻¹' {p : ℝ × ℝ | |p.2| < t * |p.1|}) ∂γ
      ≤ ∫⁻ z, ENNReal.ofReal t * ENNReal.ofReal |z| ∂γ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul ht]
        exact gaussian_small_ball (by positivity)
    _ = ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal |z| ∂γ :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal t := by
        calc _ ≤ ENNReal.ofReal t * 1 := by gcongr; exact lintegral_abs_gaussian_le
          _ = _ := mul_one _

/-- `-log(1 - y) ≤ y + y²` for `|y| ≤ 1/2`, in exponential form. -/
theorem pl_exp_bound {y : ℝ} (h1 : -(1 / 2) ≤ y) (h2 : y ≤ 1 / 2) :
    1 ≤ (1 - y) * Real.exp (y + y ^ 2) := by
  have h1y : 0 ≤ 1 - y := by linarith
  rcases le_total 0 y with hy | hy
  · have hw : 0 ≤ y + y ^ 2 := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hw
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
    have hy3 : y ^ 3 ≤ 1 / 8 := by
      have h := mul_le_mul h2 hy2 (sq_nonneg y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc y ^ 3 = y * y ^ 2 := by ring
        _ ≤ 1 / 2 * (1 / 4) := h
        _ = 1 / 8 := by norm_num
    have hnn : 0 ≤ y ^ 2 / 2 * (1 - y - y ^ 2 - y ^ 3) :=
      mul_nonneg (by positivity) (by linarith)
    calc (1 : ℝ) ≤ 1 + y ^ 2 / 2 * (1 - y - y ^ 2 - y ^ 3) := by linarith
      _ = (1 - y) * (1 + (y + y ^ 2) + (y + y ^ 2) ^ 2 / 2) := by ring
      _ ≤ (1 - y) * Real.exp (y + y ^ 2) := mul_le_mul_of_nonneg_left hq h1y
  · have hq := Real.add_one_le_exp (y + y ^ 2)
    have hy3 : 0 ≤ -y * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    calc (1 : ℝ) ≤ 1 + -y * y ^ 2 := by linarith
      _ = (1 - y) * (y + y ^ 2 + 1) := by ring
      _ ≤ (1 - y) * Real.exp (y + y ^ 2) := mul_le_mul_of_nonneg_left hq h1y

theorem pl_sqrt_bound {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - t)) ≤ Real.exp (t + 2 * t ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hb : 0 < 1 / 2 - t := by linarith
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hb' : 1 / 2 - t ≠ 0 := hb.ne'
  have halg : ∀ b : ℝ, b ≠ 0 → (2 * Real.pi)⁻¹ * (Real.pi / b) = 1 / (2 * b) := by
    intro b hb0
    field_simp
  have hkey : 1 ≤ (1 - 2 * t) * Real.exp (2 * t + (2 * t) ^ 2) :=
    pl_exp_bound (by linarith) (by linarith)
  have hexp : Real.exp (t + 2 * t ^ 2) ^ 2 = Real.exp (2 * t + (2 * t) ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), halg _ hb']
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  rw [hexp, div_le_iff₀ (by linarith)]
  calc (1 : ℝ) ≤ (1 - 2 * t) * Real.exp (2 * t + (2 * t) ^ 2) := hkey
    _ = Real.exp (2 * t + (2 * t) ^ 2) * (2 * (1 / 2 - t)) := by ring

theorem pl_measurable_exp_sq (t : ℝ) :
    Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (t * z ^ 2)) :=
  Measurable.ennreal_ofReal (by fun_prop)

/-- Moment generating function of the square of one standard Gaussian. -/
theorem pl_mgf_sq {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z ^ 2)) ∂γ
      ≤ ENNReal.ofReal (Real.exp (t + 2 * t ^ 2)) := by
  have hb : 0 < 1 / 2 - t := by linarith [(abs_le.mp ht).2]
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpt : ∀ z : ℝ,
      (gaussianPDF 0 1 * fun z : ℝ => ENNReal.ofReal (Real.exp (t * z ^ 2))) z
        = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * z ^ 2)) := by
    intro z
    have he : -z ^ 2 / 2 + t * z ^ 2 = -(1 / 2 - t) * z ^ 2 := by ring
    change ENNReal.ofReal (gaussianPDFReal 0 1 z) * ENNReal.ofReal (Real.exp (t * z ^ 2)) = _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z), pl_pdf, mul_assoc,
      ← Real.exp_add, he]
  have hint : Integrable
      (fun z : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hnn : ∀ z : ℝ, 0 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * z ^ 2) :=
    fun z => mul_nonneg hc (Real.exp_pos _).le
  rw [pl_gamma_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (pl_measurable_exp_sq t), lintegral_congr hpt,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), integral_const_mul,
    integral_gaussian]
  exact ENNReal.ofReal_le_ofReal (pl_sqrt_bound ht)

theorem pl_measurable_exp_normSq (d : ℕ) (t : ℝ) :
    Measurable fun x : E d => ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2)) :=
  Measurable.ennreal_ofReal (by fun_prop)

/-- Moment generating function of `‖x‖²` in dimension `d`. -/
theorem pl_mgf_normSq (d : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2)) ∂stdGaussian (E d)
      ≤ ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) := by
  have hT : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hpt : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (t * ‖(WithLp.toLp 2 x : E d)‖ ^ 2))
        = ∏ i, ENNReal.ofReal (Real.exp (t * x i ^ 2)) := by
    intro x
    rw [pl_norm_sq_toLp, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have h1 := pl_mgf_sq ht
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2)) ∂stdGaussian (E d)
      = ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (t * ‖(WithLp.toLp 2 x : E d)‖ ^ 2))
          ∂(Measure.pi fun _ : Fin d => γ) := by
        rw [pl_stdGaussian_eq_map]
        exact lintegral_map (pl_measurable_exp_normSq d t) hT
    _ = ∫⁻ x : Fin d → ℝ, ∏ i, ENNReal.ofReal (Real.exp (t * x i ^ 2))
          ∂(Measure.pi fun _ : Fin d => γ) := lintegral_congr hpt
    _ = ∏ _i : Fin d, ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z ^ 2)) ∂γ :=
        pl_lintegral_pi_prod d (fun _ => γ)
          (fun _ z => ENNReal.ofReal (Real.exp (t * z ^ 2))) (fun _ => pl_measurable_exp_sq t)
    _ = (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z ^ 2)) ∂γ) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ENNReal.ofReal (Real.exp (t + 2 * t ^ 2)) ^ d := by gcongr
    _ = ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

/-- Chernoff bound for `t ‖x‖²`, for either sign of `t`. -/
theorem pl_chernoff (d : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) (c : ℝ) :
    stdGaussian (E d) {x | c ≤ t * ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2) - c)) := by
  have hM : ENNReal.ofReal (Real.exp c) * stdGaussian (E d)
        {x | ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))}
      ≤ ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) :=
    (mul_meas_ge_le_lintegral (pl_measurable_exp_normSq d t) _).trans (pl_mgf_normSq d ht)
  have hone : ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp c) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc stdGaussian (E d) {x | c ≤ t * ‖x‖ ^ 2}
      ≤ stdGaussian (E d)
          {x | ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))} :=
        measure_mono fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
    _ = ENNReal.ofReal (Real.exp (-c)) * (ENNReal.ofReal (Real.exp c) * stdGaussian (E d)
          {x | ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))}) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-c))
          * ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) := mul_le_mul' le_rfl hM
    _ = ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2) - c)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_eq_sub]

/-- Chi-square tail, with the constant used in [P] step 5, item 3. -/
theorem chiSquare_tail {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    stdGaussian (E d) {x | u ≤ |‖x‖ ^ 2 / d - 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have t1 : |u / 4| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have t2 : |-(u / 4)| ≤ 1 / 4 := by rw [abs_neg]; exact t1
  have hpos : 0 ≤ Real.exp (-(d * u ^ 2) / 8) := (Real.exp_pos _).le
  have hA : stdGaussian (E d) {x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8)) := by
    have h := pl_chernoff d t1 (u / 4 * ((1 + u) * d))
    have he : (d : ℝ) * (u / 4 + 2 * (u / 4) ^ 2) - u / 4 * ((1 + u) * d)
        = -(d * u ^ 2) / 8 := by ring
    rwa [he] at h
  have hB : stdGaussian (E d) {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8)) := by
    have h := pl_chernoff d t2 (-(u / 4) * ((1 - u) * d))
    have he : (d : ℝ) * (-(u / 4) + 2 * (-(u / 4)) ^ 2) - -(u / 4) * ((1 - u) * d)
        = -(d * u ^ 2) / 8 := by ring
    rwa [he] at h
  have hsub : {x : E d | u ≤ |‖x‖ ^ 2 / d - 1|}
      ⊆ {x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
        ∪ {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2} := by
    intro x hx
    rcases le_abs.mp (show u ≤ |‖x‖ ^ 2 / d - 1| from hx) with h | h
    · refine Or.inl ?_
      have h1 : 1 + u ≤ ‖x‖ ^ 2 / d := by linarith
      have h2 : (1 + u) * d ≤ ‖x‖ ^ 2 := (le_div_iff₀ hd').mp h1
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    · refine Or.inr ?_
      have h1 : ‖x‖ ^ 2 / d ≤ 1 - u := by linarith
      have h2 : ‖x‖ ^ 2 ≤ (1 - u) * d := (div_le_iff₀ hd').mp h1
      exact mul_le_mul_of_nonpos_left h2 (by linarith)
  calc stdGaussian (E d) {x | u ≤ |‖x‖ ^ 2 / d - 1|}
      ≤ stdGaussian (E d) ({x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
        ∪ {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2}) := measure_mono hsub
    _ ≤ stdGaussian (E d) {x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
        + stdGaussian (E d) {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8))
        + ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8)) := add_le_add hA hB
    _ = ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
        rw [← ENNReal.ofReal_add hpos hpos, two_mul]

/-- `rho → 0`: all diagonal entries of `W` are near 1. -/
theorem diag_union {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    gaussCols d {x | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|}
      ≤ ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  have hS : MeasurableSet {y : E d | u ≤ |‖y‖ ^ 2 / d - 1|} :=
    measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
  have hcol : ∀ j : Fin d, gaussCols d {x | u ≤ |‖x j‖ ^ 2 / d - 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
    intro j
    have h : gaussCols d {x | u ≤ |‖x j‖ ^ 2 / d - 1|}
        = stdGaussian (E d) {y | u ≤ |‖y‖ ^ 2 / d - 1|} :=
      (measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j).measure_preimage
        hS.nullMeasurableSet
    rw [h]
    exact chiSquare_tail hd hu hu1
  have hset : {x : Cols d | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|}
      = ⋃ j, {x : Cols d | u ≤ |‖x j‖ ^ 2 / d - 1|} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [hset]
  calc gaussCols d (⋃ j, {x : Cols d | u ≤ |‖x j‖ ^ 2 / d - 1|})
      ≤ ∑ j, gaussCols d {x : Cols d | u ≤ |‖x j‖ ^ 2 / d - 1|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) :=
        Finset.sum_le_sum fun j _ => hcol j
    _ = ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1
        ring

theorem pl_tendsto_nat_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => (d : ℝ) * Real.exp (-(c * d))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun d : ℕ => c * (d : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul c⁻¹
  rw [mul_zero] at h
  refine h.congr fun d => ?_
  change c⁻¹ * ((c * (d : ℝ)) ^ 1 * Real.exp (-(c * d))) = d * Real.exp (-(c * d))
  rw [pow_one, mul_assoc, inv_mul_cancel_left₀ hc.ne']

theorem diag_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun d : ℕ => gaussCols d {x | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|}) atTop (𝓝 0) := by
  have hv : 0 < min u 1 := lt_min hu one_pos
  have hv1 : min u 1 ≤ 1 := min_le_right u 1
  have hreal : Tendsto
      (fun d : ℕ => 2 * (d : ℝ) * Real.exp (-(d * (min u 1) ^ 2) / 8)) atTop (𝓝 0) := by
    have hc : 0 < (min u 1) ^ 2 / 8 := div_pos (pow_pos hv 2) (by norm_num)
    have h := (pl_tendsto_nat_mul_exp hc).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun d => ?_
    have he : -((min u 1) ^ 2 / 8 * (d : ℝ)) = -(d * (min u 1) ^ 2) / 8 := by ring
    change 2 * ((d : ℝ) * Real.exp (-((min u 1) ^ 2 / 8 * (d : ℝ))))
      = 2 * (d : ℝ) * Real.exp (-(d * (min u 1) ^ 2) / 8)
    rw [he, mul_assoc]
  have hlim := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun d => by simp) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  refine le_trans (measure_mono ?_) (diag_union hd hv hv1)
  rintro x ⟨j, hj⟩
  exact ⟨j, (min_le_left u 1).trans hj⟩

/-- The bound of `inner_tail` for one fixed value `y` of the first column. -/
theorem pl_inner_tail_slice {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) (y : E d) :
    stdGaussian (E d) {z | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hy : ‖y‖ ^ 2 ≤ 2 * d
  swap
  · have h0 : {z : E d | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => hy hz.2
    rw [h0, measure_empty]
    simp
  by_cases hy0 : y = 0
  · rcases hu.eq_or_lt with hu0 | hu0
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
      rw [← hu0]
      norm_num
    · have h0 : {z : E d | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        have h1 : u ≤ |⟪y, z⟫| / d := hz.1
        rw [hy0, inner_zero_left, abs_zero, zero_div] at h1
        linarith
      rw [h0, measure_empty]
      simp
  · have hn : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy0) 2
    have hv : (‖y‖₊ ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 (nnnorm_ne_zero_iff.mpr hy0)
    have hcast : ((‖y‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖y‖ ^ 2 := by
      rw [NNReal.coe_pow, coe_nnnorm]
    have hm : Measurable fun z : E d => ⟪y, z⟫ := Continuous.measurable (by fun_prop)
    have hW : MeasurableSet {w : ℝ | u * d ≤ |w|} :=
      measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
    have hexp : -(u * d) ^ 2 / (2 * ‖y‖ ^ 2) ≤ -(d * u ^ 2) / 4 := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by linarith)]
      have h1 : 2 * (d * u ^ 2) * ‖y‖ ^ 2 ≤ 2 * (d * u ^ 2) * (2 * d) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      calc (d : ℝ) * u ^ 2 * (2 * ‖y‖ ^ 2) = 2 * (d * u ^ 2) * ‖y‖ ^ 2 := by ring
        _ ≤ 2 * (d * u ^ 2) * (2 * d) := h1
        _ = (u * d) ^ 2 * 4 := by ring
    have htail := gaussian_tail (‖y‖₊ ^ 2) hv (mul_nonneg hu hd'.le)
    rw [hcast, ← map_inner_stdGaussian y, Measure.map_apply hm hW] at htail
    calc stdGaussian (E d) {z | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d}
        ≤ stdGaussian (E d) ((fun z : E d => ⟪y, z⟫) ⁻¹' {w : ℝ | u * d ≤ |w|}) :=
          measure_mono fun z hz => (le_div_iff₀ hd').mp hz.1
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(u * d) ^ 2 / (2 * ‖y‖ ^ 2))) := htail
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))

/-- One off-diagonal pair, conditioning on `x a`. -/
theorem inner_tail {d : ℕ} (hd : 0 < d) {a b : Fin d} (hab : a ≠ b) {u : ℝ} (hu : 0 ≤ u) :
    gaussCols d {x | u ≤ |⟪x a, x b⟫| / d ∧ ‖x a‖ ^ 2 ≤ 2 * d}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) := by
  have hT : MeasurableSet
      {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d ∧ ‖p.1‖ ^ 2 ≤ 2 * d} := by
    have h1 : MeasurableSet {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d} :=
      measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
    have h2 : MeasurableSet {p : E d × E d | ‖p.1‖ ^ 2 ≤ 2 * d} :=
      measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
    exact h1.inter h2
  have hm : Measurable fun x : Cols d => (x a, x b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hjoint : (gaussCols d).map (fun x : Cols d => (x a, x b))
      = (stdGaussian (E d)).prod (stdGaussian (E d)) :=
    pl_map_eval_pair (stdGaussian (E d)) hab
  calc gaussCols d {x | u ≤ |⟪x a, x b⟫| / d ∧ ‖x a‖ ^ 2 ≤ 2 * d}
      = (gaussCols d).map (fun x : Cols d => (x a, x b))
          {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d ∧ ‖p.1‖ ^ 2 ≤ 2 * d} :=
        (Measure.map_apply hm hT).symm
    _ = ∫⁻ y, stdGaussian (E d) (Prod.mk y ⁻¹'
          {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d ∧ ‖p.1‖ ^ 2 ≤ 2 * d}) ∂stdGaussian (E d) := by
        rw [hjoint, Measure.prod_apply hT]
    _ ≤ ∫⁻ _y, ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) ∂stdGaussian (E d) :=
        lintegral_mono fun y => pl_inner_tail_slice hd hu y
    _ = ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- The level used in `offDiag_tendsto`, for which `d u² = 12 log d`. -/
def pl_level (d : ℕ) : ℝ := √(12 * Real.log d / d)

/-- `d²` pairs, each failing with probability at most `2 d⁻³`. -/
theorem pl_pairs_bound {d : ℕ} (hd : 0 < d) :
    gaussCols d (⋃ p : Fin d × Fin d, {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d})
      ≤ ENNReal.ofReal (2 / d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hu : 0 ≤ pl_level d := Real.sqrt_nonneg _
  have husq : pl_level d ^ 2 = 12 * Real.log d / d :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hlog) hd'.le)
  have hcancel : (d : ℝ) * (12 * Real.log d / d) = 12 * Real.log d := by
    have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
    field_simp
  have hexp : Real.exp (-(d * pl_level d ^ 2) / 4) = ((d : ℝ) ^ 3)⁻¹ := by
    have h1 : -(d * pl_level d ^ 2) / 4
        = -(Real.log d + Real.log d + Real.log d) := by
      rw [husq, hcancel]
      ring
    rw [h1, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log hd']
    congr 1
    ring
  have hp : ∀ p : Fin d × Fin d, gaussCols d {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d}
      ≤ ENNReal.ofReal (2 * ((d : ℝ) ^ 3)⁻¹) := by
    intro p
    by_cases hne : p.1 = p.2
    · have h0 : {x : Cols d | p.1 ≠ p.2 ∧
          pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 hne
      rw [h0, measure_empty]
      simp
    · have h := inner_tail hd hne hu
      rw [hexp] at h
      exact (measure_mono fun x hx => hx.2).trans h
  calc gaussCols d (⋃ p : Fin d × Fin d, {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d})
      ≤ ∑ p : Fin d × Fin d, gaussCols d {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin d × Fin d, ENNReal.ofReal (2 * ((d : ℝ) ^ 3)⁻¹) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = ENNReal.ofReal (2 / d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast (d * d),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg (d * d)), Nat.cast_mul]
        congr 1
        have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
        field_simp

/-- If no diagonal entry is off by `1`, a large off-diagonal entry lies in the pair event. -/
theorem pl_offDiag_subset {d : ℕ} (hd : 0 < d) :
    {x : Cols d | ∃ a b, a ≠ b ∧ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2}
      ⊆ {x : Cols d | ∃ j, 1 ≤ |‖x j‖ ^ 2 / d - 1|}
        ∪ ⋃ p : Fin d × Fin d, {x : Cols d | p.1 ≠ p.2 ∧
          pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d} := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rintro x ⟨a, b, hab, hlt⟩
  by_cases h : ∃ j, 1 ≤ |‖x j‖ ^ 2 / d - 1|
  · exact Or.inl h
  · refine Or.inr ?_
    have h1 : |‖x a‖ ^ 2 / d - 1| < 1 := not_le.mp fun hh => h ⟨a, hh⟩
    have h2 : ‖x a‖ ^ 2 / d < 2 := by linarith [(abs_lt.mp h1).2]
    have h3 : ‖x a‖ ^ 2 < 2 * d := (div_lt_iff₀ hd').mp h2
    have h4 : pl_level d ≤ |⟪x a, x b⟫| / d := by
      have h5 : pl_level d ≤ √((⟪x a, x b⟫ / d) ^ 2) := Real.sqrt_le_sqrt hlt.le
      rwa [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hd'] at h5
    exact Set.mem_iUnion.mpr ⟨(a, b), hab, h4, h3.le⟩

/-- `max_{a≠b} U_ab² = O(log d / d)` in probability. The union bound gives failure probability at
most `2/d + 2 d exp(-d/8)`. -/
theorem offDiag_tendsto :
    Tendsto (fun d : ℕ => gaussCols d
      {x | ∃ a b, a ≠ b ∧ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2}) atTop (𝓝 0) := by
  have h2 := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [ENNReal.ofReal_zero] at h2
  have hlim := (diag_tendsto (u := 1) one_pos).add h2
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun d => by simp) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (measure_mono (pl_offDiag_subset hd)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (pl_pairs_bound hd)))

end

end B301
end

/-! # Module ProbResolvent -/
section
/- B3-01 probability half: Part 4: integration by parts and the resolvent -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

/-! ## Part 4 (d). Gaussian integration by parts. ELEMENTARY ROUTE -/

theorem integrable_gaussian_iff {f : ℝ → ℝ} :
    Integrable f γ ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) volume := by
  rw [pl_gamma_eq,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, smul_eq_mul]

theorem hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  rw [gaussianPDFReal_def]
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have h0 := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine HasDerivAt.congr_deriv (f := fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) h0 ?_
    simp only [NNReal.coe_one, id]
    norm_num
    ring
  refine HasDerivAt.congr_deriv (h.exp.const_mul (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹) ?_
  simp only
  ring

/-- One-variable Gaussian integration by parts. -/
theorem gaussian_ibp {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hxf : Integrable (fun x => x * f x) γ) (hf' : Integrable f' γ) (hfi : Integrable f γ) :
    ∫ x, x * f x ∂γ = ∫ x, f' x ∂γ := by
  have h1 := integrable_gaussian_iff.mp hxf
  have h2 := integrable_gaussian_iff.mp hf'
  have h3 := integrable_gaussian_iff.mp hfi
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := gaussianPDFReal 0 1)
    (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => hf x) (fun x _ => hasDerivAt_gaussianPDFReal x)
    (by refine h1.neg.congr (ae_of_all _ fun x => ?_); simp; ring)
    (by refine h2.congr (ae_of_all _ fun x => ?_); simp; ring)
    (by refine h3.congr (ae_of_all _ fun x => ?_); simp; ring)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x)
      = -∫ x, f x * -(x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [e1, key, neg_neg]
  congr 1; ext x; ring

/-- Replacing one coordinate of a product sample by a fresh sample preserves the product law. -/
theorem rsv_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨z, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      by_cases hk : k = i
      · subst hk
        simp
      · simpa [hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk
        simpa using h2
      · simpa [hk] using h1 k
  have e1 : ∏ k, μ (Function.update s i Set.univ k) = ∏ k ∈ Finset.univ.erase i, μ (s k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => μ (Function.update s i Set.univ k))
      (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    e1, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun k => μ (s k)) (Finset.mem_univ i)

theorem rsv_integral_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) {g : (ι → α) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : ι => μ)) :
    ∫ z, g z ∂(Measure.pi fun _ : ι => μ)
      = ∫ z, ∫ y, g (Function.update z i y) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  have h := rsv_resample μ i
  have hc : Integrable (fun p : (ι → α) × α => g (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => μ).prod μ) := h.integrable_comp_of_integrable hg
  have hs : AEStronglyMeasurable g (Measure.map
      (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ)) := by
    rw [h.map_eq]; exact hg.aestronglyMeasurable
  have h1 := integral_map h.measurable.aemeasurable hs
  rw [h.map_eq] at h1
  exact h1.trans (integral_prod _ hc)

theorem rsv_ae_integrable_slice {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) {g : (ι → α) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : ι => μ)) :
    ∀ᵐ z ∂(Measure.pi fun _ : ι => μ), Integrable (fun y => g (Function.update z i y)) μ := by
  have hc : Integrable (fun p : (ι → α) × α => g (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => μ).prod μ) :=
    (rsv_resample μ i).integrable_comp_of_integrable hg
  exact hc.prod_right_ae

/-- Coordinate version on a finite product. The slices are integrable only almost everywhere; that
is where the three hypotheses are used. -/
theorem pi_ibp {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {F F' : (ι → ℝ) → ℝ}
    (hF : ∀ z, HasDerivAt (fun s => F (Function.update z i s)) (F' z) (z i))
    (h1 : Integrable (fun z => z i * F z) (Measure.pi fun _ : ι => γ))
    (h2 : Integrable F' (Measure.pi fun _ : ι => γ))
    (h3 : Integrable F (Measure.pi fun _ : ι => γ)) :
    ∫ z, z i * F z ∂(Measure.pi fun _ : ι => γ) = ∫ z, F' z ∂(Measure.pi fun _ : ι => γ) := by
  refine (rsv_integral_resample γ i h1).trans (Eq.trans ?_ (rsv_integral_resample γ i h2).symm)
  refine integral_congr_ae ?_
  filter_upwards [rsv_ae_integrable_slice γ i h1, rsv_ae_integrable_slice γ i h2,
    rsv_ae_integrable_slice γ i h3] with z k1 k2 k3
  simp only [Function.update_self] at k1 ⊢
  have hd : ∀ s, HasDerivAt (fun y => F (Function.update z i y))
      (F' (Function.update z i s)) s := fun s => by
    have h := hF (Function.update z i s)
    simpa only [Function.update_idem, Function.update_self] using h
  exact gaussian_ibp hd k1 k2 k3

/-- Entries of `gaussCols` are i.i.d. `N(0,1)`, as a nested product. -/
theorem gaussCols_eq_map_entries (d : ℕ) :
    gaussCols d = (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => γ).map
      (fun z j => WithLp.toLp 2 (z j)) := by
  haveI : ∀ _ : Fin d, SigmaFinite ((Measure.pi fun _ : Fin d => γ).map
      (WithLp.toLp 2 : (Fin d → ℝ) → E d)) := fun _ => by
    rw [map_pi_eq_stdGaussian]; infer_instance
  rw [Measure.pi_map_pi fun _ => (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable]
  simp only [map_pi_eq_stdGaussian]
  rfl

/-- Perturb the entry in row `i`, column `j`. -/
def bump {d : ℕ} (x : Cols d) (i j : Fin d) (s : ℝ) : Cols d :=
  Function.update x j (x j + s • EuclideanSpace.single i (1 : ℝ))

theorem rsv_toLp_measurePreserving (d : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → E d)
      (Measure.pi fun _ : Fin d => γ) (stdGaussian (E d)) :=
  ⟨WithLp.measurable_toLp 2 (Fin d → ℝ), map_pi_eq_stdGaussian⟩

theorem rsv_integral_toLp {d : ℕ} {g : E d → ℝ} (hg : Integrable g (stdGaussian (E d))) :
    ∫ y, g y ∂stdGaussian (E d)
      = ∫ z, g (WithLp.toLp 2 z) ∂(Measure.pi fun _ : Fin d => γ) := by
  have h := rsv_toLp_measurePreserving d
  have hs : AEStronglyMeasurable g (Measure.map (WithLp.toLp 2 : (Fin d → ℝ) → E d)
      (Measure.pi fun _ : Fin d => γ)) := by
    rw [h.map_eq]; exact hg.aestronglyMeasurable
  have h1 := integral_map h.measurable.aemeasurable hs
  rw [h.map_eq] at h1
  exact h1

/-- Changing one coordinate of the fresh column is a `bump`. -/
theorem rsv_bump_toLp {d : ℕ} (x : Cols d) (i j : Fin d) (z : Fin d → ℝ) (s : ℝ) :
    Function.update x j (WithLp.toLp 2 (Function.update z i s) : E d)
      = bump (Function.update x j (WithLp.toLp 2 z : E d)) i j (s - z i) := by
  unfold bump
  rw [Function.update_self, Function.update_idem]
  refine congrArg (Function.update x j) ?_
  ext r
  by_cases hr : r = i
  · subst hr
    simp [Pi.single_apply]
  · simp [hr, Pi.single_apply]

/-- Integration by parts in one matrix entry. -/
theorem entry_ibp {d : ℕ} (i j : Fin d) {F F' : Cols d → ℝ}
    (hF : ∀ x, HasDerivAt (fun s => F (bump x i j s)) (F' x) 0)
    (h1 : Integrable (fun x => x j i * F x) (gaussCols d))
    (h2 : Integrable F' (gaussCols d)) (h3 : Integrable F (gaussCols d)) :
    ∫ x, x j i * F x ∂gaussCols d = ∫ x, F' x ∂gaussCols d := by
  have g1 : Integrable (fun x : Cols d => x j i * F x)
      (Measure.pi fun _ : Fin d => stdGaussian (E d)) := h1
  have g2 : Integrable F' (Measure.pi fun _ : Fin d => stdGaussian (E d)) := h2
  have g3 : Integrable F (Measure.pi fun _ : Fin d => stdGaussian (E d)) := h3
  have hT := rsv_toLp_measurePreserving d
  refine (rsv_integral_resample (stdGaussian (E d)) j g1).trans
    (Eq.trans ?_ (rsv_integral_resample (stdGaussian (E d)) j g2).symm)
  refine integral_congr_ae ?_
  filter_upwards [rsv_ae_integrable_slice (stdGaussian (E d)) j g1,
    rsv_ae_integrable_slice (stdGaussian (E d)) j g2,
    rsv_ae_integrable_slice (stdGaussian (E d)) j g3] with x k1 k2 k3
  have m1 : Integrable (fun z : Fin d → ℝ =>
      z i * F (Function.update x j (WithLp.toLp 2 z : E d)))
      (Measure.pi fun _ : Fin d => γ) := by
    refine (hT.integrable_comp_of_integrable k1).congr (ae_of_all _ fun z => ?_)
    simp
  have m2 : Integrable (fun z : Fin d → ℝ => F' (Function.update x j (WithLp.toLp 2 z : E d)))
      (Measure.pi fun _ : Fin d => γ) := hT.integrable_comp_of_integrable k2
  have m3 : Integrable (fun z : Fin d → ℝ => F (Function.update x j (WithLp.toLp 2 z : E d)))
      (Measure.pi fun _ : Fin d => γ) := hT.integrable_comp_of_integrable k3
  have hd : ∀ z : Fin d → ℝ, HasDerivAt
      (fun s => F (Function.update x j (WithLp.toLp 2 (Function.update z i s) : E d)))
      (F' (Function.update x j (WithLp.toLp 2 z : E d))) (z i) := fun z => by
    have h' : HasDerivAt
        (fun s => F (bump (Function.update x j (WithLp.toLp 2 z : E d)) i j (s - z i)))
        (F' (Function.update x j (WithLp.toLp 2 z : E d))) (z i) :=
      HasDerivAt.comp_sub_const
        (f := fun s => F (bump (Function.update x j (WithLp.toLp 2 z : E d)) i j s))
        (z i) (z i) (by rw [sub_self]; exact hF _)
    have hf : (fun s => F (Function.update x j (WithLp.toLp 2 (Function.update z i s) : E d)))
        = fun s => F (bump (Function.update x j (WithLp.toLp 2 z : E d)) i j (s - z i)) :=
      funext fun s => congrArg F (rsv_bump_toLp x i j z s)
    rw [hf]
    exact h'
  have key := pi_ibp i (F := fun z => F (Function.update x j (WithLp.toLp 2 z : E d)))
    (F' := fun z => F' (Function.update x j (WithLp.toLp 2 z : E d))) hd m1 m2 m3
  refine (rsv_integral_toLp k1).trans (Eq.trans ?_ (key.trans (rsv_integral_toLp k2).symm))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp

/-- The resolvent `(M + t)⁻¹`. -/
def res {d : ℕ} (t : ℝ) (x : Cols d) : Matrix (Fin d) (Fin d) ℝ :=
  (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹

/-- `X (M+t)⁻¹`, entry (row `i`, column `j`). -/
def XG {d : ℕ} (t : ℝ) (x : Cols d) (i j : Fin d) : ℝ := ∑ k, x k i * res t x k j

theorem posDef_shift {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (Matrix.posSemidef_gram ..) (Matrix.PosDef.one.smul ht)

/-! ### Entrywise algebra of the resolvent

Everything below is written with scalar sums, so no norm on matrices is ever chosen. -/

theorem rsv_gram_apply {d : ℕ} (x : Cols d) (a b : Fin d) :
    gramM x a b = ∑ i, x a i * x b i := by
  simp only [gramM, Matrix.gram_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.inner_apply _ _

theorem rsv_shift_apply {d : ℕ} (t : ℝ) (x : Cols d) (a b : Fin d) :
    (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) a b
      = ∑ i, x a i * x b i + (if a = b then t else 0) := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, rsv_gram_apply, smul_eq_mul]
  split_ifs <;> simp

theorem rsv_isUnit_det {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    IsUnit (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_shift ht x).isUnit

theorem rsv_mul_res {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * res t x = 1 :=
  Matrix.mul_nonsing_inv _ (rsv_isUnit_det ht x)

theorem rsv_res_mul {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    res t x * (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 :=
  Matrix.nonsing_inv_mul _ (rsv_isUnit_det ht x)

/-- The resolvent is symmetric. -/
theorem rsv_symm {d : ℕ} (t : ℝ) (x : Cols d) (a b : Fin d) :
    res t x a b = res t x b a := by
  have hA : (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).transpose
      = gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext p q
    rw [Matrix.transpose_apply, rsv_shift_apply, rsv_shift_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · by_cases h : p = q
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
  have h : (res t x).transpose = res t x := by
    unfold res
    rw [Matrix.transpose_nonsing_inv, hA]
  calc res t x a b = (res t x).transpose b a := rfl
    _ = res t x b a := by rw [h]

/-- `Xᵀ (X G) + t G = 1`, entrywise. -/
theorem rsv_col {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a b : Fin d) :
    ∑ i, x a i * XG t x i b + t * res t x a b = if a = b then 1 else 0 := by
  have h : ((gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * res t x) a b
      = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by rw [rsv_mul_res ht x]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  refine Eq.trans ?_ h
  simp only [rsv_shift_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  simp only [XG, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `X G Xᵀ` is symmetric. -/
theorem rsv_P_symm {d : ℕ} (t : ℝ) (x : Cols d) (i i0 : Fin d) :
    ∑ b, XG t x i b * x b i0 = ∑ a, XG t x i0 a * x a i := by
  simp only [XG, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rsv_symm t x a b]
  ring

/-- `Xᵀ (X G Xᵀ) + t G Xᵀ = Xᵀ`, entrywise. -/
theorem rsv_row {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a i0 : Fin d) :
    ∑ i, x a i * (∑ b, XG t x i b * x b i0) + t * XG t x i0 a = x a i0 := by
  have h : ∑ b, (∑ i, x a i * XG t x i b + t * res t x a b) * x b i0 = x a i0 := by
    simp only [rsv_col ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  refine Eq.trans ?_ h
  have h1 : ∑ i, x a i * (∑ b, XG t x i b * x b i0)
      = ∑ b, (∑ i, x a i * XG t x i b) * x b i0 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : t * XG t x i0 a = ∑ b, t * res t x a b * x b i0 := by
    simp only [XG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rsv_symm t x b a]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `G = (XG)ᵀ (XG) + t G²`, diagonal entry. -/
theorem rsv_quad_col {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (b : Fin d) :
    ∑ i, XG t x i b ^ 2 + t * ∑ a, res t x a b ^ 2 = res t x b b := by
  have h : ∑ a, (∑ i, x a i * XG t x i b + t * res t x a b) * res t x a b = res t x b b := by
    simp only [rsv_col ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  refine Eq.trans ?_ h
  have h1 : ∑ i, XG t x i b ^ 2 = ∑ a, (∑ i, x a i * XG t x i b) * res t x a b := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hX : XG t x i b = ∑ k, x k i * res t x k b := rfl
    calc XG t x i b ^ 2 = (∑ k, x k i * res t x k b) * XG t x i b := by rw [← hX]; ring
      _ = ∑ k, x k i * XG t x i b * res t x k b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `P = P² + t (XG)(XG)ᵀ` for `P = X G Xᵀ`, diagonal entry. -/
theorem rsv_quad_row {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i0 : Fin d) :
    ∑ i, (∑ b, XG t x i b * x b i0) ^ 2 + t * ∑ a, XG t x i0 a ^ 2
      = ∑ a, XG t x i0 a * x a i0 := by
  have h : ∑ a, XG t x i0 a * (∑ i, x a i * (∑ b, XG t x i b * x b i0) + t * XG t x i0 a)
      = ∑ a, XG t x i0 a * x a i0 := by
    simp only [rsv_row ht]
  refine Eq.trans ?_ h
  have h1 : ∑ i, (∑ b, XG t x i b * x b i0) ^ 2
      = ∑ a, XG t x i0 a * ∑ i, x a i * (∑ b, XG t x i b * x b i0) := by
    have h2 : ∀ i, (∑ b, XG t x i b * x b i0) ^ 2
        = ∑ a, XG t x i0 a * (x a i * (∑ b, XG t x i b * x b i0)) := fun i => by
      calc (∑ b, XG t x i b * x b i0) ^ 2
          = (∑ b, XG t x i b * x b i0) * (∑ b, XG t x i b * x b i0) := sq _
        _ = (∑ a, XG t x i0 a * x a i) * (∑ b, XG t x i b * x b i0) :=
            congrArg (fun r => r * (∑ b, XG t x i b * x b i0)) (rsv_P_symm t x i i0)
        _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### Continuity -/

theorem rsv_continuous_entry {d : ℕ} (a i : Fin d) : Continuous (fun x : Cols d => x a i) := by
  first
    | fun_prop
    | exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_apply a)

theorem continuous_res_entry {d : ℕ} {t : ℝ} (ht : 0 < t) (a b : Fin d) :
    Continuous (fun x : Cols d => res t x a b) := by
  have hA : Continuous (fun x : Cols d => gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    refine continuous_matrix fun p q => ?_
    simp only [rsv_shift_apply]
    exact (continuous_finsetSum _ fun i _ =>
      (rsv_continuous_entry p i).mul (rsv_continuous_entry q i)).add continuous_const
  have he : (fun x : Cols d => res t x a b) = fun x : Cols d =>
      ((gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹
        * (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).adjugate a b := by
    funext x
    unfold res
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [he]
  exact (hA.matrix_det.inv₀ fun x => (rsv_isUnit_det ht x).ne_zero).mul
    (hA.matrix_adjugate.matrix_elem a b)

theorem rsv_continuous_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    Continuous (fun x : Cols d => XG t x i j) := by
  unfold XG
  exact continuous_finsetSum _ fun k _ =>
    (rsv_continuous_entry k i).mul (continuous_res_entry ht k j)

/-! ### Bounds -/

theorem rsv_le_one {u : ℝ} (h : u ^ 2 ≤ u) : u ≤ 1 := by
  by_contra hc
  have hc' : 1 < u := not_le.mp hc
  nlinarith [sq_nonneg (u - 1)]

/-- The three facts about one column of `G` from which all bounds follow. -/
theorem rsv_col_bounds {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a i b : Fin d) :
    0 ≤ res t x b b ∧ t * res t x a b ^ 2 ≤ res t x b b
      ∧ XG t x i b ^ 2 + t * res t x b b ^ 2 ≤ res t x b b := by
  have hq := rsv_quad_col ht x b
  have p1 : 0 ≤ ∑ i, XG t x i b ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∑ a, res t x a b ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s1 : ∀ i, XG t x i b ^ 2 ≤ ∑ i, XG t x i b ^ 2 := fun i =>
    Finset.single_le_sum (f := fun i => XG t x i b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have s2 : ∀ a, res t x a b ^ 2 ≤ ∑ a, res t x a b ^ 2 := fun a =>
    Finset.single_le_sum (f := fun a => res t x a b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  have q0 := mul_nonneg ht.le p2
  have q1 := mul_le_mul_of_nonneg_left (s2 a) ht.le
  have q2 := mul_le_mul_of_nonneg_left (s2 b) ht.le
  have q3 := s1 i
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem rsv_diag_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (b : Fin d) :
    res t x b b ≤ 1 / t := by
  have h := (rsv_col_bounds ht x b b b).2.1
  have h1 : res t x b b * t ≤ 1 := by
    refine rsv_le_one ?_
    have h2 := mul_le_mul_of_nonneg_left h ht.le
    calc (res t x b b * t) ^ 2 = t * (t * res t x b b ^ 2) := by ring
      _ ≤ t * res t x b b := h2
      _ = res t x b b * t := mul_comm _ _
  exact (le_div_iff₀ ht).mpr h1

/-- Uniform bounds: these make every integrability side condition immediate, for fixed `t > 0`. -/
theorem abs_res_entry_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a b : Fin d) :
    |res t x a b| ≤ 1 / t := by
  have h1 := (rsv_col_bounds ht x a a b).2.1
  have h2 := rsv_diag_le ht x b
  have h3 : res t x a b ^ 2 ≤ (1 / t) / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact h1.trans h2
  have h4 : (1 / t) / t = (1 / t) ^ 2 := by ring
  rw [h4] at h3
  exact abs_le_of_sq_le_sq h3 (by positivity)

theorem abs_XG_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i j : Fin d) :
    |XG t x i j| ≤ 1 / (2 * √t) := by
  have h1 := (rsv_col_bounds ht x j i j).2.2
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * t by positivity)
  have h3 : XG t x i j ^ 2 * (4 * t) ≤ 1 := by
    nlinarith [sq_nonneg (2 * (t * res t x j j) - 1)]
  have h4 : XG t x i j ^ 2 ≤ 1 / (4 * t) := (le_div_iff₀ (by positivity)).mpr h3
  have h5 : (1 / (2 * √t)) ^ 2 = 1 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    norm_num
  rw [← h5] at h4
  exact abs_le_of_sq_le_sq h4 (by positivity)

theorem abs_XGXt_diag_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i : Fin d) :
    |∑ k, XG t x i k * x k i| ≤ 1 := by
  have hq := rsv_quad_row ht x i
  have p2 : 0 ≤ t * ∑ a, XG t x i a ^ 2 :=
    mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have s1 : (∑ b, XG t x i b * x b i) ^ 2 ≤ ∑ r, (∑ b, XG t x r b * x b i) ^ 2 :=
    Finset.single_le_sum (f := fun r => (∑ b, XG t x r b * x b i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : (∑ b, XG t x i b * x b i) ^ 2 ≤ ∑ b, XG t x i b * x b i := by linarith
  have h0 : 0 ≤ ∑ b, XG t x i b * x b i := (sq_nonneg _).trans h1
  rw [abs_of_nonneg h0]
  exact rsv_le_one h1

/-! ### The derivative, from `G(s) = G - G(s) (M(s) - M) G` -/

theorem rsv_bump_apply {d : ℕ} (x : Cols d) (i j : Fin d) (s : ℝ) (a r : Fin d) :
    bump x i j s a r = x a r + (if r = i then s * (if a = j then 1 else 0) else 0) := by
  unfold bump
  by_cases ha : a = j
  · subst ha
    rw [Function.update_self]
    by_cases hr : r = i <;> simp [hr, Pi.single_apply]
  · rw [Function.update_of_ne ha]
    simp [ha]

theorem rsv_bump_zero {d : ℕ} (x : Cols d) (i j : Fin d) : bump x i j 0 = x := by
  unfold bump
  rw [zero_smul, add_zero, Function.update_eq_self]

theorem rsv_continuous_bump {d : ℕ} (x : Cols d) (i j : Fin d) :
    Continuous (fun s : ℝ => bump x i j s) := by
  unfold bump
  exact continuous_const.update j (continuous_const.add (continuous_id.smul continuous_const))

theorem rsv_gram_bump {d : ℕ} (x : Cols d) (i j : Fin d) (s : ℝ) (a b : Fin d) :
    ∑ r, bump x i j s a r * bump x i j s b r
      = ∑ r, x a r * x b r + s * ((if a = j then 1 else 0) * x b i
          + x a i * (if b = j then 1 else 0)
          + s * (if a = j then 1 else 0) * (if b = j then 1 else 0)) := by
  have h : ∀ r, bump x i j s a r * bump x i j s b r = x a r * x b r
      + (if r = i then s * ((if a = j then 1 else 0) * x b r
          + x a r * (if b = j then 1 else 0)
          + s * (if a = j then 1 else 0) * (if b = j then 1 else 0)) else 0) := fun r => by
    rw [rsv_bump_apply, rsv_bump_apply]
    by_cases hr : r = i
    · rw [if_pos hr, if_pos hr, if_pos hr]
      ring
    · rw [if_neg hr, if_neg hr, if_neg hr]
      ring
  rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i)]

/-- `Σ_k f k * 1_{k=j} = f j`. -/
theorem rsv_sum_delta {d : ℕ} (f : Fin d → ℝ) (j : Fin d) :
    ∑ k, f k * (if k = j then 1 else 0) = f j := by
  simp

/-- Resolvent identity along a bump, entrywise. -/
theorem rsv_res_bump {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i j : Fin d) (s : ℝ)
    (a b : Fin d) :
    res t (bump x i j s) a b = res t x a b - s * (res t (bump x i j s) a j * XG t x i b
      + (∑ k, res t (bump x i j s) a k * x k i) * res t x j b
      + s * res t (bump x i j s) a j * res t x j b) := by
  set H := res t (bump x i j s) with hH
  -- the matrix identity
  have h0 : H = res t x - H * ((gramM (bump x i j s) + t • (1 : Matrix (Fin d) (Fin d) ℝ))
      - (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ))) * res t x := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hH, rsv_res_mul ht (bump x i j s), Matrix.one_mul,
      Matrix.mul_assoc, rsv_mul_res ht x, Matrix.mul_one]
    abel
  -- the entries of the perturbation
  have hD : ∀ k l, ((gramM (bump x i j s) + t • (1 : Matrix (Fin d) (Fin d) ℝ))
      - (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ))) k l
      = s * ((if k = j then 1 else 0) * x l i + x k i * (if l = j then 1 else 0)
          + s * (if k = j then 1 else 0) * (if l = j then 1 else 0)) := fun k l => by
    rw [Matrix.sub_apply, rsv_shift_apply, rsv_shift_apply, rsv_gram_bump]
    ring
  have hin : ∀ l, ∑ k, H a k * (s * ((if k = j then 1 else 0) * x l i
        + x k i * (if l = j then 1 else 0)
        + s * (if k = j then 1 else 0) * (if l = j then 1 else 0)))
      = s * (H a j * x l i + (∑ k, H a k * x k i) * (if l = j then 1 else 0)
          + s * H a j * (if l = j then 1 else 0)) := fun l => by
    generalize (if l = j then (1 : ℝ) else 0) = c
    have e : ∑ k, H a k * (s * ((if k = j then 1 else 0) * x l i + x k i * c
          + s * (if k = j then 1 else 0) * c))
        = (∑ k, H a k * (if k = j then 1 else 0)) * (s * x l i + s * s * c)
          + (∑ k, H a k * x k i) * (s * c) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e, rsv_sum_delta]
    ring
  have hout : ∑ l, s * (H a j * x l i + (∑ k, H a k * x k i) * (if l = j then 1 else 0)
        + s * H a j * (if l = j then 1 else 0)) * res t x l b
      = s * (H a j * XG t x i b + (∑ k, H a k * x k i) * res t x j b
          + s * H a j * res t x j b) := by
    generalize (∑ k, H a k * x k i) = q
    have hX : XG t x i b = ∑ l, x l i * res t x l b := rfl
    have e : ∑ l, s * (H a j * x l i + q * (if l = j then 1 else 0)
          + s * H a j * (if l = j then 1 else 0)) * res t x l b
        = (s * H a j) * (∑ l, x l i * res t x l b)
          + (s * q + s * s * H a j) * (∑ l, res t x l b * (if l = j then 1 else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e, rsv_sum_delta (fun l => res t x l b) j, ← hX]
    ring
  have h1 := congrArg (fun N : Matrix (Fin d) (Fin d) ℝ => N a b) h0
  simp only [Matrix.sub_apply (res t x), Matrix.mul_apply] at h1
  refine h1.trans ?_
  congr 1
  refine Eq.trans ?_ hout
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hin l]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg (fun r => H a k * r) (hD k l)

/-- If `f s = c + s φ(s)` with `φ` continuous at `0`, then `f'(0) = φ(0)`. -/
theorem rsv_deriv_of_factor {f φ : ℝ → ℝ} {c : ℝ} (h : ∀ s, f s = c + s * φ s)
    (hφ : ContinuousAt φ 0) : HasDerivAt f (φ 0) 0 := by
  have h0 : f 0 = c := by rw [h 0]; ring
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := hφ.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [slope_def_field, h0, h s, sub_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ hs']

theorem rsv_Q {d : ℕ} (t : ℝ) (x : Cols d) (i k : Fin d) :
    ∑ l, res t x k l * x l i = XG t x i k := by
  unfold XG
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rsv_symm t x k l, mul_comm]

/-- Derivative of the entry `(X G)_ij` in the variable `X_ij`. -/
theorem hasDerivAt_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i j : Fin d) :
    HasDerivAt (fun s => XG t (bump x i j s) i j)
      (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j) 0 := by
  let φ : ℝ → ℝ := fun s => res t (bump x i j s) j j
    - ∑ k, x k i * (res t (bump x i j s) k j * XG t x i j
      + (∑ l, res t (bump x i j s) k l * x l i) * res t x j j
      + s * res t (bump x i j s) k j * res t x j j)
  have hc : ∀ a b, Continuous (fun s : ℝ => res t (bump x i j s) a b) := fun a b =>
    (continuous_res_entry ht a b).comp (rsv_continuous_bump x i j)
  have hφ : Continuous φ := by
    refine (hc j j).sub (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
    refine (((hc k j).mul continuous_const).add ?_).add
      ((continuous_id.mul (hc k j)).mul continuous_const)
    exact (continuous_finsetSum _ fun l _ => (hc k l).mul continuous_const).mul continuous_const
  have hf : ∀ s, XG t (bump x i j s) i j = XG t x i j + s * φ s := fun s => by
    have e1 : XG t (bump x i j s) i j
        = ∑ k, x k i * res t (bump x i j s) k j + s * res t (bump x i j s) j j := by
      have hX : XG t (bump x i j s) i j
          = ∑ k, bump x i j s k i * res t (bump x i j s) k j := rfl
      rw [hX, ← rsv_sum_delta (fun k => res t (bump x i j s) k j) j, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rsv_bump_apply, if_pos rfl]
      ring
    have e2 : ∑ k, x k i * res t (bump x i j s) k j
        = XG t x i j - s * ∑ k, x k i * (res t (bump x i j s) k j * XG t x i j
          + (∑ l, res t (bump x i j s) k l * x l i) * res t x j j
          + s * res t (bump x i j s) k j * res t x j j) := by
      have hX : XG t x i j = ∑ k, x k i * res t x k j := rfl
      rw [eq_sub_iff_add_eq]
      refine Eq.trans ?_ hX.symm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := rsv_res_bump ht x i j s k j
      linear_combination (x k i) * hk
    have e3 : φ s = res t (bump x i j s) j j
        - ∑ k, x k i * (res t (bump x i j s) k j * XG t x i j
          + (∑ l, res t (bump x i j s) k l * x l i) * res t x j j
          + s * res t (bump x i j s) k j * res t x j j) := rfl
    rw [e1, e2, e3]
    ring
  have hd := rsv_deriv_of_factor hf hφ.continuousAt
  have hv : φ 0 = res t x j j - XG t x i j ^ 2
      - (∑ k, XG t x i k * x k i) * res t x j j := by
    have hX : ∑ k, x k i * res t x k j = XG t x i j := rfl
    have e : ∑ k, x k i * (res t x k j * XG t x i j + XG t x i k * res t x j j
          + 0 * res t x k j * res t x j j)
        = (∑ k, x k i * res t x k j) * XG t x i j
          + (∑ k, XG t x i k * x k i) * res t x j j := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    show res t (bump x i j 0) j j
      - ∑ k, x k i * (res t (bump x i j 0) k j * XG t x i j
        + (∑ l, res t (bump x i j 0) k l * x l i) * res t x j j
        + 0 * res t (bump x i j 0) k j * res t x j j) = _
    simp only [rsv_bump_zero, rsv_Q]
    rw [e, hX]
    ring
  rw [hv] at hd
  exact hd

/-! ### Traces -/

theorem rsv_trace {d : ℕ} (t : ℝ) (x : Cols d) : (res t x).trace = ∑ b, res t x b b := by
  simp only [Matrix.trace, Matrix.diag_apply]

theorem rsv_trace_sq {d : ℕ} (t : ℝ) (x : Cols d) :
    (res t x * res t x).trace = ∑ b, ∑ a, res t x a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [rsv_symm t x b a, sq]

theorem trace_res_bounds {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    0 ≤ (res t x).trace ∧ (res t x).trace ≤ d / t := by
  rw [rsv_trace]
  refine ⟨Finset.sum_nonneg fun b _ => (rsv_col_bounds ht x b b b).1, ?_⟩
  calc ∑ b, res t x b b ≤ ∑ _b : Fin d, 1 / t :=
        Finset.sum_le_sum fun b _ => rsv_diag_le ht x b
    _ = d / t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `Σ_ij X_ij (XG)_ij = d - t T`. -/
theorem rsv_sum_XXG {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    ∑ i, ∑ j, x j i * XG t x i j = d - t * (res t x).trace := by
  have h : ∑ a : Fin d, (∑ i, x a i * XG t x i a + t * res t x a a) = d := by
    have h1 : ∀ a : Fin d, ∑ i, x a i * XG t x i a + t * res t x a a = 1 := fun a => by
      rw [rsv_col ht x a a, if_pos rfl]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← rsv_trace] at h
  rw [Finset.sum_comm]
  linarith

/-- `Σ_ij (XG)_ij² = T - t T₂`. -/
theorem rsv_sum_XG_sq {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    ∑ i, ∑ j, XG t x i j ^ 2 = (res t x).trace - t * (res t x * res t x).trace := by
  have h : ∑ b, (∑ i, XG t x i b ^ 2 + t * ∑ a, res t x a b ^ 2) = ∑ b, res t x b b :=
    Finset.sum_congr rfl fun b _ => rsv_quad_col ht x b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← rsv_trace, ← rsv_trace_sq] at h
  rw [Finset.sum_comm]
  linarith

/-- The divergence: `Σ_ij ∂(XG)_ij/∂X_ij = t T² + t T₂ - T`. -/
theorem rsv_sum_div {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    ∑ i, ∑ j, (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j)
      = t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace := by
  have h1 : ∀ i : Fin d,
      ∑ j, (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j)
        = (res t x).trace - ∑ j, XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * (res t x).trace := fun i => by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← rsv_trace]
  have h2 : ∑ i, ∑ k, XG t x i k * x k i = d - t * (res t x).trace := by
    rw [← rsv_sum_XXG ht x]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h2, rsv_sum_XG_sq ht x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Integrability: bounded continuous functions -/

/-- Continuous with a uniform bound. -/
def RsvBC {d : ℕ} (f : Cols d → ℝ) : Prop := Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem RsvBC.integrable {d : ℕ} {f : Cols d → ℝ} (h : RsvBC f) :
    Integrable f (gaussCols d) := by
  obtain ⟨hc, C, hC⟩ := h
  refine Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC x

theorem RsvBC.const {d : ℕ} (c : ℝ) : RsvBC (fun _ : Cols d => c) :=
  ⟨continuous_const, |c|, fun _ => le_rfl⟩

theorem RsvBC.add {d : ℕ} {f g : Cols d → ℝ} (hf : RsvBC f) (hg : RsvBC g) :
    RsvBC (fun x => f x + g x) := by
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.add cg, A + B, fun x => ?_⟩
  have h1 := abs_le.mp (hA x)
  have h2 := abs_le.mp (hB x)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem RsvBC.sub {d : ℕ} {f g : Cols d → ℝ} (hf : RsvBC f) (hg : RsvBC g) :
    RsvBC (fun x => f x - g x) := by
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.sub cg, A + B, fun x => ?_⟩
  have h1 := abs_le.mp (hA x)
  have h2 := abs_le.mp (hB x)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem RsvBC.mul {d : ℕ} {f g : Cols d → ℝ} (hf : RsvBC f) (hg : RsvBC g) :
    RsvBC (fun x => f x * g x) := by
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.mul cg, A * B, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))

theorem RsvBC.sum {d n : ℕ} {f : Fin n → Cols d → ℝ} (hf : ∀ i, RsvBC (f i)) :
    RsvBC (fun x => ∑ i, f i x) := by
  choose hc C hC using hf
  exact ⟨continuous_finsetSum _ fun i _ => hc i, ∑ i, C i, fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i x)⟩

theorem rsv_bc_res {d : ℕ} {t : ℝ} (ht : 0 < t) (a b : Fin d) :
    RsvBC (fun x : Cols d => res t x a b) :=
  ⟨continuous_res_entry ht a b, 1 / t, fun x => abs_res_entry_le ht x a b⟩

theorem rsv_bc_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    RsvBC (fun x : Cols d => XG t x i j) :=
  ⟨rsv_continuous_XG ht i j, 1 / (2 * √t), fun x => abs_XG_le ht x i j⟩

theorem rsv_bc_P {d : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin d) :
    RsvBC (fun x : Cols d => ∑ k, XG t x i k * x k i) :=
  ⟨continuous_finsetSum _ fun k _ => (rsv_continuous_XG ht i k).mul (rsv_continuous_entry k i),
    1, fun x => abs_XGXt_diag_le ht x i⟩

theorem rsv_bc_trace {d : ℕ} {t : ℝ} (ht : 0 < t) :
    RsvBC (fun x : Cols d => (res t x).trace) := by
  have h : RsvBC (fun x : Cols d => ∑ b, res t x b b) := RsvBC.sum fun b => rsv_bc_res ht b b
  simpa only [rsv_trace] using h

theorem rsv_bc_trace_sq {d : ℕ} {t : ℝ} (ht : 0 < t) :
    RsvBC (fun x : Cols d => (res t x * res t x).trace) := by
  have h : RsvBC (fun x : Cols d => ∑ b, ∑ a, res t x a b * res t x a b) :=
    RsvBC.sum fun b => RsvBC.sum fun a => (rsv_bc_res ht a b).mul (rsv_bc_res ht a b)
  simpa only [rsv_trace_sq, sq] using h

theorem rsv_bc_div {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    RsvBC (fun x : Cols d =>
      res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j) := by
  have h := ((rsv_bc_res ht j j).sub ((rsv_bc_XG ht i j).mul (rsv_bc_XG ht i j))).sub
    ((rsv_bc_P ht i).mul (rsv_bc_res ht j j))
  simpa only [sq] using h

/-- One Gaussian entry is integrable. -/
theorem rsv_integrable_entry {d : ℕ} (i j : Fin d) :
    Integrable (fun x : Cols d => x j i) (gaussCols d) := by
  have h1 : Integrable (id : ℝ → ℝ) γ :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have h2 : Integrable (fun z : Fin d → ℝ => z i) (Measure.pi fun _ : Fin d => γ) :=
    (measurePreserving_eval (fun _ : Fin d => γ) i).integrable_comp_of_integrable h1
  have hc : Continuous (fun y : E d => y i) := by
    first
      | fun_prop
      | exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  have h3 : Integrable (fun y : E d => y i) (stdGaussian (E d)) :=
    ((rsv_toLp_measurePreserving d).integrable_comp hc.aestronglyMeasurable).mp h2
  have hj := measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j
  exact hj.integrable_comp_of_integrable h3

theorem rsv_integrable_entry_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    Integrable (fun x : Cols d => x j i * XG t x i j) (gaussCols d) := by
  refine (rsv_integrable_entry i j).mul_bdd (c := 1 / (2 * √t))
    (rsv_continuous_XG ht i j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_XG_le ht x i j

/-- Integration by parts, summed over all entries. -/
theorem rsv_integrated {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x, ((d : ℝ) - t * (res t x).trace) ∂gaussCols d
      = ∫ x, (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace)
          ∂gaussCols d := by
  have hA : ∫ x, (∑ i, ∑ j, x j i * XG t x i j) ∂gaussCols d
      = ∑ i, ∑ j, ∫ x, x j i * XG t x i j ∂gaussCols d := by
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => rsv_integrable_entry_XG ht i j]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum Finset.univ fun j _ => rsv_integrable_entry_XG ht i j
  have hB : ∫ x, (∑ i, ∑ j,
        (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j)) ∂gaussCols d
      = ∑ i, ∑ j, ∫ x, (res t x j j - XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * res t x j j) ∂gaussCols d := by
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (rsv_bc_div ht i j).integrable]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum Finset.univ fun j _ => (rsv_bc_div ht i j).integrable
  have hAB : ∑ i, ∑ j, ∫ x, x j i * XG t x i j ∂gaussCols d
      = ∑ i, ∑ j, ∫ x, (res t x j j - XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * res t x j j) ∂gaussCols d :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      entry_ibp i j (F := fun x => XG t x i j)
        (F' := fun x => res t x j j - XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * res t x j j)
        (fun x => hasDerivAt_XG ht x i j) (rsv_integrable_entry_XG ht i j)
        (rsv_bc_div ht i j).integrable (rsv_bc_XG ht i j).integrable
  calc ∫ x, ((d : ℝ) - t * (res t x).trace) ∂gaussCols d
      = ∫ x, (∑ i, ∑ j, x j i * XG t x i j) ∂gaussCols d :=
        integral_congr_ae (ae_of_all _ fun x => (rsv_sum_XXG ht x).symm)
    _ = _ := hA.trans (hAB.trans hB.symm)
    _ = _ := integral_congr_ae (ae_of_all _ fun x => rsv_sum_div ht x)

/-- [E] section D, the exact identity `E[tT² + tT₂ + tT] = d + E T`. -/
theorem resolvent_identity {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x, (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace + t * (res t x).trace)
        ∂gaussCols d
      = d + ∫ x, (res t x).trace ∂gaussCols d := by
  have bT : RsvBC (fun x : Cols d => (res t x).trace) := rsv_bc_trace ht
  have b1 : RsvBC (fun x : Cols d => t * (res t x).trace) := (RsvBC.const t).mul bT
  have b2 : RsvBC (fun x : Cols d => (d : ℝ) - t * (res t x).trace) := (RsvBC.const (d : ℝ)).sub b1
  have b3 : RsvBC (fun x : Cols d =>
      t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace) := by
    have h := (((RsvBC.const t).mul (bT.mul bT)).add
      ((RsvBC.const t).mul (rsv_bc_trace_sq ht))).sub bT
    simpa only [sq] using h
  have b4 : RsvBC (fun x : Cols d => (d : ℝ) + (res t x).trace) := (RsvBC.const (d : ℝ)).add bT
  have hI := rsv_integrated (d := d) ht
  have e1 : ∫ x, (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace
        + t * (res t x).trace) ∂gaussCols d
      = ∫ x, (((t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace)
          - ((d : ℝ) - t * (res t x).trace)) + ((d : ℝ) + (res t x).trace)) ∂gaussCols d := by
    congr 1
    funext x
    ring
  have e2 := integral_add (b3.sub b2).integrable b4.integrable
  have e3 := integral_sub b3.integrable b2.integrable
  have e4 := integral_add (RsvBC.const (d := d) (d : ℝ)).integrable bT.integrable
  have e5 : ∫ _x : Cols d, (d : ℝ) ∂gaussCols d = d := by
    rw [integral_const, probReal_univ, one_smul]
  rw [e1, e2, e3, e4, e5, hI, sub_self, zero_add]

/-- With `t = 1/d`. No Cauchy-Schwarz step is needed: pointwise
`T² ≤ 2d (tT² + tT₂ + tT) - 2d T + d²`, because the difference is `(T - d)² + 2T₂ + 2T`. -/
theorem resolvent_second_moment {d : ℕ} (hd : 0 < d) :
    ∫ x, (res (1 / (d : ℝ)) x).trace ^ 2 ∂gaussCols d ≤ 3 * (d : ℝ) ^ 2 := by
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ht : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hD
  have ht1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hD.ne'
  have hid := resolvent_identity (d := d) ht
  generalize (1 / (d : ℝ)) = t at ht ht1 hid ⊢
  have bT : RsvBC (fun x : Cols d => (res t x).trace) := rsv_bc_trace ht
  have bT2 : RsvBC (fun x : Cols d => (res t x).trace ^ 2) := by
    simpa only [sq] using bT.mul bT
  have bJ : RsvBC (fun x : Cols d => t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace) :=
    (((RsvBC.const t).mul bT2).add ((RsvBC.const t).mul (rsv_bc_trace_sq ht))).add
      ((RsvBC.const t).mul bT)
  have b1 : RsvBC (fun x : Cols d => 2 * (d : ℝ) * (t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace)) := (RsvBC.const _).mul bJ
  have b2 : RsvBC (fun x : Cols d => 2 * (d : ℝ) * (res t x).trace) := (RsvBC.const _).mul bT
  have b3 : RsvBC (fun _ : Cols d => (d : ℝ) ^ 2) := RsvBC.const _
  have hpt : ∀ x : Cols d, (res t x).trace ^ 2 ≤ (2 * (d : ℝ) * (t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace)
      - 2 * (d : ℝ) * (res t x).trace) + (d : ℝ) ^ 2 := fun x => by
    have p1 := (trace_res_bounds ht x).1
    have p2 : 0 ≤ (res t x * res t x).trace := by
      rw [rsv_trace_sq]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : (d : ℝ) * (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace
        + t * (res t x).trace)
        = (res t x).trace ^ 2 + (res t x * res t x).trace + (res t x).trace := by
      linear_combination
        ((res t x).trace ^ 2 + (res t x * res t x).trace + (res t x).trace) * ht1
    nlinarith [sq_nonneg ((res t x).trace - (d : ℝ))]
  have e1 := integral_add (b1.sub b2).integrable b3.integrable
  have e2 := integral_sub b1.integrable b2.integrable
  have e3 : ∫ x, 2 * (d : ℝ) * (t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace) ∂gaussCols d
      = 2 * (d : ℝ) * (d + ∫ x, (res t x).trace ∂gaussCols d) := by
    rw [integral_const_mul, hid]
  have e4 : ∫ x, 2 * (d : ℝ) * (res t x).trace ∂gaussCols d
      = 2 * (d : ℝ) * ∫ x, (res t x).trace ∂gaussCols d := integral_const_mul _ _
  have e5 : ∫ _x : Cols d, (d : ℝ) ^ 2 ∂gaussCols d = (d : ℝ) ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have hm := integral_mono bT2.integrable ((b1.sub b2).add b3).integrable hpt
  rw [e1, e2, e3, e4, e5] at hm
  refine hm.trans (le_of_eq ?_)
  ring

end

end B301
end

/-! # Module ProbGap -/
section
/- B3-01 probability half: Parts 5 and 6: gap and smallest eigenvalue -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

/-! ## Helpers for this module (prefix `pg_`)

### Unit normals -/

/-- Fewer than `d` vectors in `ℝ^d` have a common unit normal. -/
theorem pg_exists_unit_normal {d k : ℕ} (hk : k < d) (v : Fin k → E d) :
    ∃ w : E d, ‖w‖ = 1 ∧ ∀ j, ⟪v j, w⟫ = 0 := by
  let f : E d →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun j => innerₛₗ ℝ (v j)
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have hj : ∀ j, ⟪v j, u⟫ = 0 := fun j => congrFun (LinearMap.mem_ker.mp hu) j
  refine ⟨‖u‖⁻¹ • u, ?_, fun j => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right, hj j, mul_zero]

/-- Fewer than `d - 1` vectors in `ℝ^d` have two orthonormal common normals. -/
theorem pg_exists_normal_pair {d k : ℕ} (hk : k + 1 < d) (v : Fin k → E d) :
    ∃ w₀ w₁ : E d, ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫ = 0 ∧
      (∀ j, ⟪v j, w₀⟫ = 0) ∧ ∀ j, ⟪v j, w₁⟫ = 0 := by
  obtain ⟨w₀, h₀, hv₀⟩ := pg_exists_unit_normal (Nat.lt_of_succ_lt hk) v
  obtain ⟨w₁, h₁, hv₁⟩ := pg_exists_unit_normal hk (Fin.cons w₀ v : Fin (k + 1) → E d)
  exact ⟨w₀, w₁, h₀, h₁, by simpa using hv₁ 0, hv₀, fun j => by simpa using hv₁ j.succ⟩

theorem pg_continuous_inner {d : ℕ} (w : E d) : Continuous fun x : E d => ⟪w, x⟫ :=
  continuous_const.inner continuous_id

theorem pg_measurable_inner {d : ℕ} (w : E d) : Measurable fun x : E d => ⟪w, x⟫ :=
  (pg_continuous_inner w).measurable

/-! ### Tonelli in one or two columns -/

theorem pg_mp {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm
      (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n + 1) => μ) :=
  MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) (fun _ => μ) i)

/-- Almost-everywhere inclusion of events. -/
theorem pg_measure_le_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (hp : ∀ᵐ x ∂μ, p x) {s t : Set α} (h : ∀ x, p x → x ∈ s → x ∈ t) : μ s ≤ μ t := by
  have hsub : s ⊆ t ∪ {x | ¬ p x} := by
    intro x hx
    by_cases hpx : p x
    · exact Or.inl (h x hpx hx)
    · exact Or.inr hpx
  calc μ s ≤ μ (t ∪ {x | ¬ p x}) := measure_mono hsub
    _ ≤ μ t + μ {x | ¬ p x} := measure_union_le _ _
    _ = μ t := by rw [ae_iff.mp hp, add_zero]

/-- Measure of a set in a product of `n + 1` copies, sliced in coordinate `i`. -/
theorem pg_measure_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) {s : Set (Fin (n + 1) → α)} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin (n + 1) => μ) s
      = ∫⁻ x', μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s}
          ∂(Measure.pi fun _ : Fin n => μ) := by
  have he := pg_mp μ i
  exact (he.measure_preimage hs.nullMeasurableSet).symm.trans
    (Measure.prod_apply_symm (he.measurable hs))

/-- The slice measure is a measurable function of the other coordinates. -/
theorem pg_measurable_slice {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin (n + 1)) {s : Set (Fin (n + 1) → α)}
    (hs : MeasurableSet s) :
    Measurable fun x' : Fin n → α => μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s} := by
  have hs' : MeasurableSet
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm ⁻¹' s) :=
    (MeasurableEquiv.measurable _) hs
  exact measurable_measure_prodMk_right (μ := μ) hs'

/-- A bound that is uniform over slices bounds the whole probability. -/
theorem pg_slice {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) {s : Set (Fin (n + 1) → α)} (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ x' : Fin n → α, μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s} ≤ c) :
    (Measure.pi fun _ : Fin (n + 1) => μ) s ≤ c := by
  rw [pg_measure_eq μ i hs]
  calc ∫⁻ x', μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s} ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫⁻ _, c ∂(Measure.pi fun _ : Fin n => μ) := lintegral_mono fun x' => h x'
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- Tonelli for a function, sliced in coordinate `j`. -/
theorem pg_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (j : Fin (n + 1)) {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (h : ∀ x' : Fin n → α, ∫⁻ b, f (j.insertNth b x' : Fin (n + 1) → α) ∂μ ≤ c) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤ c := by
  have he := pg_mp μ j
  have h1 : ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫⁻ x', ∫⁻ b, f (j.insertNth b x' : Fin (n + 1) → α) ∂μ
          ∂(Measure.pi fun _ : Fin n => μ) :=
    (he.lintegral_comp hf).symm.trans (lintegral_prod_symm' _ (hf.comp he.measurable))
  rw [h1]
  calc ∫⁻ x', ∫⁻ b, f (j.insertNth b x' : Fin (n + 1) → α) ∂μ ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫⁻ _, c ∂(Measure.pi fun _ : Fin n => μ) := lintegral_mono fun x' => h x'
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- Two-step version: first coordinate `i`, then coordinate `j` of the rest. -/
theorem pg_slice_two {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) {s : Set (Fin (n + 2) → α)}
    (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ x' : Fin n → α, ∫⁻ b, μ {a | (i.insertNth a
        (j.insertNth b x' : Fin (n + 1) → α) : Fin (n + 2) → α) ∈ s} ∂μ ≤ c) :
    (Measure.pi fun _ : Fin (n + 2) => μ) s ≤ c := by
  rw [pg_measure_eq μ i hs]
  exact pg_lintegral_le μ j (pg_measurable_slice μ i hs) h

/-! ## Part 5 (e). Gap bound. ELEMENTARY ROUTE

No eigenvectors, no positivity of `mu`, no rank assumption, and no measurable selection. -/

/-- "`l₁ ≤ (1-δ) l₂`" for `X Xᵀ`, in variational form: `u` witnesses a small value and `w` a
hyperplane on which the quadratic form is large. Meaningful for `d ≥ 2`. -/
def GapAmb {d : ℕ} (δ : ℝ) (x : Cols d) : Prop :=
  ∃ w u : UnitSphere d, ∀ y : E d,
    (∑ j, ⟪x j, (u : E d)⟫ ^ 2) * ‖y - ⟪(w : E d), y⟫ • (w : E d)‖ ^ 2
      ≤ (1 - δ) * ∑ j, ⟪x j, y - ⟪(w : E d), y⟫ • (w : E d)⟫ ^ 2

/-- The witness set whose projection is the gap event. -/
theorem pg_isClosed_witness {d : ℕ} (δ : ℝ) :
    IsClosed {p : (UnitSphere d × UnitSphere d) × Cols d | ∀ y : E d,
      (∑ j, ⟪p.2 j, (p.1.2 : E d)⟫ ^ 2) * ‖y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d)‖ ^ 2
        ≤ (1 - δ) * ∑ j, ⟪p.2 j, y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d)⟫ ^ 2} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun y => ?_
  have c1 : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d => (p.1.1 : E d) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d => (p.1.2 : E d) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have cj : ∀ j, Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d => p.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  have cP : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
      y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d) := by
    have cI : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
        ⟪(p.1.1 : E d), y⟫ := c1.inner continuous_const
    exact continuous_const.sub (cI.smul c1)
  have cL : ∀ j, Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
      ⟪p.2 j, (p.1.2 : E d)⟫ := fun j => (cj j).inner c2
  have cR : ∀ j, Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
      ⟪p.2 j, y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d)⟫ := fun j => (cj j).inner cP
  exact isClosed_le
    ((continuous_finsetSum _ fun j _ => (cL j).pow 2).mul (cP.norm.pow 2))
    (continuous_const.mul (continuous_finsetSum _ fun j _ => (cR j).pow 2))

/-- Closed, hence measurable: projection of a closed set along a compact factor. -/
theorem isClosed_gapAmb {d : ℕ} (δ : ℝ) : IsClosed {x : Cols d | GapAmb δ x} := by
  have h := isClosedMap_snd_of_compactSpace _ (pg_isClosed_witness (d := d) δ)
  convert h using 1
  ext x
  constructor
  · rintro ⟨w, u, hwu⟩
    exact ⟨((w, u), x), hwu, rfl⟩
  · rintro ⟨⟨⟨w, u⟩, x'⟩, hwu, rfl⟩
    exact ⟨w, u, hwu⟩

/-- For FIXED other columns: a kernel vector `w₀` and a minimiser `w₁` on `w₀^⊥`. -/
theorem exists_kernel_and_minimiser {n : ℕ} (x' : Fin (n + 1) → E (n + 2)) :
    ∃ (w₀ w₁ : E (n + 2)) (m : ℝ), ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫ = 0 ∧ 0 ≤ m ∧
      (∀ j, ⟪x' j, w₀⟫ = 0) ∧ (∑ j, ⟪x' j, w₁⟫ ^ 2 = m) ∧
      ∀ y, ⟪w₀, y⟫ = 0 → m * ‖y‖ ^ 2 ≤ ∑ j, ⟪x' j, y⟫ ^ 2 := by
  obtain ⟨w₀, h₀, hk⟩ := pg_exists_unit_normal (Nat.lt_succ_self (n + 1)) x'
  obtain ⟨z, hz, hz0⟩ := pg_exists_unit_normal (d := n + 2) (k := 1) (by omega) (fun _ => w₀)
  have hQ : Continuous fun y : E (n + 2) => ∑ j, ⟪x' j, y⟫ ^ 2 :=
    continuous_finsetSum _ fun j _ => (pg_continuous_inner (x' j)).pow 2
  have hK : IsCompact (Metric.sphere (0 : E (n + 2)) 1 ∩ {y | ⟪w₀, y⟫ = 0}) :=
    (isCompact_sphere _ _).inter_right
      (isClosed_eq (pg_continuous_inner w₀) continuous_const)
  obtain ⟨w₁, ⟨hs, ho⟩, hmin⟩ := hK.exists_isMinOn
    ⟨z, mem_sphere_zero_iff_norm.mpr hz, hz0 0⟩ hQ.continuousOn
  refine ⟨w₀, w₁, ∑ j, ⟪x' j, w₁⟫ ^ 2, h₀, mem_sphere_zero_iff_norm.mp hs, ho,
    Finset.sum_nonneg fun _ _ => sq_nonneg _, hk, rfl, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    simp
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E (n + 2)) 1 ∩ {y | ⟪w₀, y⟫ = 0} := by
    constructor
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · show ⟪w₀, ‖y‖⁻¹ • y⟫ = 0
      rw [real_inner_smul_right, hy, mul_zero]
  have h : ∑ j, ⟪x' j, w₁⟫ ^ 2 ≤ ∑ j, ⟪x' j, ‖y‖⁻¹ • y⟫ ^ 2 := isMinOn_iff.mp hmin _ hmem
  have hsc : ∑ j, ⟪x' j, ‖y‖⁻¹ • y⟫ ^ 2 = ‖y‖⁻¹ ^ 2 * ∑ j, ⟪x' j, y⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, mul_pow]
  rw [hsc] at h
  calc (∑ j, ⟪x' j, w₁⟫ ^ 2) * ‖y‖ ^ 2
      ≤ (‖y‖⁻¹ ^ 2 * ∑ j, ⟪x' j, y⟫ ^ 2) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ∑ j, ⟪x' j, y⟫ ^ 2 := by
        rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]

/-- The normalised test vector. The degenerate case `b₀ = b₁ = 0` uses `w₀` itself. -/
theorem pg_test_vector {n : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (x' : Fin (n + 1) → E (n + 2)) (w₀ w₁ : E (n + 2)) (m : ℝ)
    (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫ = 0) (hm : 0 ≤ m)
    (hker : ∀ j, ⟪x' j, w₀⟫ = 0) (hw₁ : ∑ j, ⟪x' j, w₁⟫ ^ 2 = m)
    (x₀ : E (n + 2)) (hb : δ * ⟪w₀, x₀⟫ ^ 2 ≤ (1 - δ) * ⟪w₁, x₀⟫ ^ 2) :
    ∃ u : E (n + 2), ‖u‖ = 1 ∧ ⟪x₀, u⟫ ^ 2 + ∑ j, ⟪x' j, u⟫ ^ 2 ≤ (1 - δ) * m := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪w₀, x₀⟫ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪w₁, x₀⟫ := ⟨_, rfl⟩
  have hp' : ⟪x₀, w₀⟫ = p := by rw [real_inner_comm w₀ x₀, hp]
  have hq' : ⟪x₀, w₁⟫ = q := by rw [real_inner_comm w₁ x₀, hq]
  rw [← hp, ← hq] at hb
  by_cases hN : p ^ 2 + q ^ 2 = 0
  · have hp0 : p = 0 := by
      have : p ^ 2 = 0 := by linarith [sq_nonneg p, sq_nonneg q]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    refine ⟨w₀, h₀, ?_⟩
    have hsum : ∑ j, ⟪x' j, w₀⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hker j]; norm_num
    rw [hp', hp0, hsum]
    have := mul_nonneg hpos.le hm
    linarith
  · have hNpos : 0 < p ^ 2 + q ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hN)
    obtain ⟨v, hv⟩ : ∃ v, v = q • w₀ - p • w₁ := ⟨_, rfl⟩
    have hvv : ⟪v, v⟫ = p ^ 2 + q ^ 2 := by
      rw [hv]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    have hvn : ‖v‖ ^ 2 = p ^ 2 + q ^ 2 := by rw [← real_inner_self_eq_norm_sq, hvv]
    have hvne : ‖v‖ ≠ 0 := by
      intro h
      rw [h] at hvn
      apply hN
      rw [← hvn]
      norm_num
    have hx₀v : ⟪x₀, v⟫ = 0 := by
      rw [hv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hp', hq']
      ring
    have hxv : ∀ j, ⟪x' j, v⟫ = -p * ⟪x' j, w₁⟫ := by
      intro j
      rw [hv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hker j]
      ring
    have hSv : ∑ j, ⟪x' j, v⟫ ^ 2 = p ^ 2 * m := by
      rw [← hw₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxv j]
      ring
    have hSu : ∑ j, ⟪x' j, ‖v‖⁻¹ • v⟫ ^ 2 = ‖v‖⁻¹ ^ 2 * (p ^ 2 * m) := by
      rw [← hSv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_pow]
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvne]
    · rw [hSu, real_inner_smul_right, hx₀v, mul_zero, inv_pow, hvn]
      have h1 : p ^ 2 ≤ (1 - δ) * (p ^ 2 + q ^ 2) := by linarith
      have h2 : p ^ 2 * m ≤ (1 - δ) * (p ^ 2 + q ^ 2) * m := mul_le_mul_of_nonneg_right h1 hm
      calc (0 : ℝ) ^ 2 + (p ^ 2 + q ^ 2)⁻¹ * (p ^ 2 * m)
          = (p ^ 2 + q ^ 2)⁻¹ * (p ^ 2 * m) := by ring
        _ ≤ (p ^ 2 + q ^ 2)⁻¹ * ((1 - δ) * (p ^ 2 + q ^ 2) * m) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hNpos).le
        _ = ((p ^ 2 + q ^ 2)⁻¹ * (p ^ 2 + q ^ 2)) * ((1 - δ) * m) := by ring
        _ = (1 - δ) * m := by rw [inv_mul_cancel₀ hN, one_mul]

/-- Deterministic test vector `b₁ w₀ - b₀ w₁`, orthogonal to the new column `x₀`. -/
theorem gapAmb_of_projections {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (x' : Fin (n + 1) → E (n + 2)) (w₀ w₁ : E (n + 2)) (m : ℝ)
    (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫ = 0) (hm : 0 ≤ m)
    (hker : ∀ j, ⟪x' j, w₀⟫ = 0) (hw₁ : ∑ j, ⟪x' j, w₁⟫ ^ 2 = m)
    (hmin : ∀ y, ⟪w₀, y⟫ = 0 → m * ‖y‖ ^ 2 ≤ ∑ j, ⟪x' j, y⟫ ^ 2)
    (x₀ : E (n + 2)) (hb : δ * ⟪w₀, x₀⟫ ^ 2 ≤ (1 - δ) * ⟪w₁, x₀⟫ ^ 2) :
    GapAmb δ (Fin.cons x₀ x' : Cols (n + 2)) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨u, hu, hSu⟩ := pg_test_vector hδ1 x' w₀ w₁ m h₀ h₁ h01 hm hker hw₁ x₀ hb
  refine ⟨⟨w₀, mem_sphere_zero_iff_norm.mpr h₀⟩, ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩,
    fun y => ?_⟩
  show (∑ j, ⟪(Fin.cons x₀ x' : Cols (n + 2)) j, u⟫ ^ 2) * ‖y - ⟪w₀, y⟫ • w₀‖ ^ 2
      ≤ (1 - δ) * ∑ j, ⟪(Fin.cons x₀ x' : Cols (n + 2)) j, y - ⟪w₀, y⟫ • w₀⟫ ^ 2
  have hP : ⟪w₀, y - ⟪w₀, y⟫ • w₀⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h₀]
    ring
  generalize y - ⟪w₀, y⟫ • w₀ = z at hP ⊢
  have key : ∀ v : E (n + 2), ∑ j, ⟪(Fin.cons x₀ x' : Cols (n + 2)) j, v⟫ ^ 2
      = ⟪x₀, v⟫ ^ 2 + ∑ j, ⟪x' j, v⟫ ^ 2 := fun v =>
    (Fin.sum_univ_succ _).trans (by simp only [Fin.cons_zero, Fin.cons_succ])
  rw [key u, key z]
  have hz := hmin z hP
  calc (⟪x₀, u⟫ ^ 2 + ∑ j, ⟪x' j, u⟫ ^ 2) * ‖z‖ ^ 2
      ≤ ((1 - δ) * m) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hSu (sq_nonneg _)
    _ = (1 - δ) * (m * ‖z‖ ^ 2) := mul_assoc _ _ _
    _ ≤ (1 - δ) * (⟪x₀, z⟫ ^ 2 + ∑ j, ⟪x' j, z⟫ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        linarith [sq_nonneg ⟪x₀, z⟫]

/-- Conditional form: for every fixed `x'`. -/
theorem gap_slice {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (x' : Fin (n + 1) → E (n + 2)) :
    stdGaussian (E (n + 2)) {x₀ | ¬ GapAmb δ (Fin.cons x₀ x' : Cols (n + 2))}
      ≤ ENNReal.ofReal √(2 * δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have hq0 : 0 ≤ δ / (1 - δ) := (div_pos hδ hpos).le
  obtain ⟨w₀, w₁, m, h₀, h₁, h01, hm, hker, hw₁, hmin⟩ := exists_kernel_and_minimiser x'
  have hsub : {x₀ | ¬ GapAmb δ (Fin.cons x₀ x' : Cols (n + 2))}
      ⊆ (fun x : E (n + 2) => (⟪w₀, x⟫, ⟪w₁, x⟫)) ⁻¹'
        {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} := by
    intro x₀ hx
    by_contra hcon
    have h : √(δ / (1 - δ)) * |⟪w₀, x₀⟫| ≤ |⟪w₁, x₀⟫| := not_lt.mp hcon
    have h2 : (√(δ / (1 - δ)) * |⟪w₀, x₀⟫|) ^ 2 ≤ |⟪w₁, x₀⟫| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) h 2
    rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt hq0] at h2
    refine hx (gapAmb_of_projections hδ (by linarith) x' w₀ w₁ m h₀ h₁ h01 hm hker hw₁ hmin x₀ ?_)
    calc δ * ⟪w₀, x₀⟫ ^ 2 = (1 - δ) * (δ / (1 - δ) * ⟪w₀, x₀⟫ ^ 2) := by
          rw [← mul_assoc, ← mul_div_assoc, mul_comm (1 - δ) δ, mul_div_assoc,
            div_self hpos.ne', mul_one]
      _ ≤ (1 - δ) * ⟪w₁, x₀⟫ ^ 2 := mul_le_mul_of_nonneg_left h2 hpos.le
  have hf : Measurable fun x : E (n + 2) => (⟪w₀, x⟫, ⟪w₁, x⟫) :=
    (pg_measurable_inner w₀).prodMk (pg_measurable_inner w₁)
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  calc stdGaussian (E (n + 2)) {x₀ | ¬ GapAmb δ (Fin.cons x₀ x' : Cols (n + 2))}
      ≤ stdGaussian (E (n + 2)) ((fun x : E (n + 2) => (⟪w₀, x⟫, ⟪w₁, x⟫)) ⁻¹'
          {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|}) := measure_mono hsub
    _ = ((stdGaussian (E (n + 2))).map fun x => (⟪w₀, x⟫, ⟪w₁, x⟫))
          {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} := (Measure.map_apply hf hmeas).symm
    _ = (γ.prod γ) {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} := by
        rw [map_pair_stdGaussian w₀ w₁ h₀ h₁ h01]
    _ ≤ ENNReal.ofReal √(δ / (1 - δ)) := gaussian_ratio (Real.sqrt_nonneg _)
    _ ≤ ENNReal.ofReal √(2 * δ) := by
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        rw [div_le_iff₀ hpos]
        have h3 : 0 ≤ δ * (1 - 2 * δ) := mul_nonneg hδ.le (by linarith)
        linarith [h3, (by ring : 2 * δ * (1 - δ) = δ + δ * (1 - 2 * δ))]

/-- **(e)** `Pr(l₁/l₂ > 1-δ) ≤ √(2δ)`, by `measurePreserving_piFinSuccAbove` and Tonelli. -/
theorem gap_bound {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    gaussCols d {x | ¬ GapAmb δ x} ≤ ENNReal.ofReal √(2 * δ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hs : MeasurableSet {x : Cols (n + 2) | ¬ GapAmb δ x} :=
    (isClosed_gapAmb δ).measurableSet.compl
  unfold gaussCols
  refine pg_slice (stdGaussian (E (n + 2))) 0 hs fun x' => ?_
  have e : ∀ a : E (n + 2),
      (Fin.insertNth 0 a x' : Fin (n + 2) → E (n + 2)) = Fin.cons a x' :=
    fun a => Fin.insertNth_zero' a x'
  refine le_trans (measure_mono fun a ha => ?_) (gap_slice hδ hδ1 x')
  have ha' : ¬ GapAmb δ (Fin.insertNth 0 a x' : Cols (n + 2)) := ha
  rw [e] at ha'
  exact ha'

/-! ## Part 6 (f). Smallest eigenvalue, and `Sig = O_P(1)`. ELEMENTARY ROUTE

### Algebra of `R = M⁻¹` -/

theorem pg_gram_mul_inv {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) :
    gramM x * invM x = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hx))

theorem pg_inv_mul_gram {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) :
    invM x * gramM x = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hx))

/-- For dependent columns Mathlib's inverse is `0`. -/
theorem pg_invM_eq_zero {d : ℕ} {x : Cols d} (hx : ¬ LinearIndependent ℝ x) : invM x = 0 :=
  Matrix.nonsing_inv_apply_not_isUnit _ fun h =>
    hx (Matrix.det_gram_ne_zero_iff_linearIndependent.mp h.ne_zero)

/-- The dual vector `X R e_i`. -/
def pgDual {d : ℕ} (x : Cols d) (i : Fin d) : E d := ∑ l, invM x l i • x l

theorem pg_inner_dual {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i k : Fin d) :
    ⟪x k, pgDual x i⟫ = if k = i then 1 else 0 := by
  have h := congrFun (congrFun (pg_gram_mul_inv hx) k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, pgDual, inner_sum]
  exact Finset.sum_congr rfl fun l _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)

/-- A vector orthogonal to all columns but the `i`-th is a multiple of the dual vector. -/
theorem pg_eq_smul_dual {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i : Fin d) (w : E d)
    (hw : ∀ k, k ≠ i → ⟪x k, w⟫ = 0) : w = ⟪x i, w⟫ • pgDual x i := by
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : ∀ k, ⟪x k, w - ⟪x i, w⟫ • pgDual x i⟫ = 0 := by
    intro k
    rw [inner_sub_right, real_inner_smul_right, pg_inner_dual hx]
    by_cases hk : k = i
    · rw [if_pos hk, hk, mul_one, sub_self]
    · rw [if_neg hk, hw k hk, mul_zero, sub_zero]
  have hall : ∀ z : E d, ⟪z, w - ⟪x i, w⟫ • pgDual x i⟫ = 0 := by
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨k, rfl⟩ := hz; exact hv k
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (w - ⟪x i, w⟫ • pgDual x i)))

/-- `1/R_ii` is the squared component of `x i` along a unit normal of the other columns. -/
theorem pg_residual {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i : Fin d) {w : E d}
    (hw1 : ‖w‖ = 1) (hw : ∀ k, k ≠ i → ⟪x k, w⟫ = 0) : (invM x i i)⁻¹ = ⟪w, x i⟫ ^ 2 := by
  have h := pg_eq_smul_dual hx i w hw
  have h1 : ⟪w, pgDual x i⟫ = invM x i i * ⟪x i, w⟫ := by
    rw [pgDual, inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_comm (x i) w]
    · intro l _ hl
      rw [real_inner_smul_right, real_inner_comm (x l) w, hw l hl, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : ⟪w, w⟫ = ⟪x i, w⟫ * ⟪w, pgDual x i⟫ :=
    (congrArg (fun z => ⟪w, z⟫) h).trans (real_inner_smul_right _ _ _)
  rw [real_inner_self_eq_norm_sq, hw1, one_pow, h1] at h2
  refine inv_eq_of_mul_eq_one_right ?_
  rw [real_inner_comm (x i) w]
  linarith [h2, (by ring : invM x i i * ⟪x i, w⟫ ^ 2 = ⟪x i, w⟫ * (invM x i i * ⟪x i, w⟫))]

/-- Quadratic form of the Gram matrix. -/
theorem pg_norm_comb_sq {d : ℕ} (x : Cols d) (c : Fin d → ℝ) :
    ‖∑ j, c j • x j‖ ^ 2 = dotProduct c ((gramM x).mulVec c) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  show _ = ∑ a, c a * ∑ b, gramM x a b * c b
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)

theorem pg_lamMin_nonneg {d : ℕ} (x : Cols d) : 0 ≤ lamMin x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨c, _, rfl⟩
  exact sq_nonneg _

/-- The variational inequality for an arbitrary vector. -/
theorem pg_lamMin_le {d : ℕ} (x : Cols d) (c : E d) :
    lamMin x * ‖c‖ ^ 2 ≤ ‖∑ j, c j • x j‖ ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    simp
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hmem : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hbdd : BddBelow ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, _, rfl⟩
    exact sq_nonneg _
  have h1 : lamMin x ≤ ‖∑ j, (‖c‖⁻¹ • c) j • x j‖ ^ 2 := csInf_le hbdd ⟨_, hmem, rfl⟩
  have h2 : ∑ j, (‖c‖⁻¹ • c) j • x j = ‖c‖⁻¹ • ∑ j, c j • x j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [h2, norm_smul, norm_inv, norm_norm, mul_pow] at h1
  calc lamMin x * ‖c‖ ^ 2
      ≤ (‖c‖⁻¹ ^ 2 * ‖∑ j, c j • x j‖ ^ 2) * ‖c‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ‖∑ j, c j • x j‖ ^ 2 := by
        rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]

/-- The same in matrix language. -/
theorem pg_lam_quad {d : ℕ} (x : Cols d) (c : Fin d → ℝ) :
    lamMin x * dotProduct c c ≤ dotProduct c ((gramM x).mulVec c) := by
  have h := pg_lamMin_le x (WithLp.toLp 2 c)
  have h1 : ‖(WithLp.toLp 2 c : E d)‖ ^ 2 = dotProduct c c := by
    rw [EuclideanSpace.real_norm_sq_eq]
    show ∑ a, c a ^ 2 = ∑ a, c a * c a
    exact Finset.sum_congr rfl fun a _ => sq (c a)
  rw [h1] at h
  rw [← pg_norm_comb_sq]
  exact h

/-- Column `i` of a right inverse solves the linear system with right-hand side `e_i`. -/
theorem pg_mulVec_col {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A * B = 1) (i : Fin d) :
    A.mulVec (fun j => B j i) = Pi.single i 1 := by
  funext k
  have hk := congrFun (congrFun h k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at hk
  show ∑ l, A k l * B l i = _
  rw [hk, Pi.single_apply]

/-- Test vector `R e_i`: `l₁ ≤ R_ii / ∑_j R_ji²`. Same as `g²/(1+|a|²)` in [E] section C. -/
theorem lamMin_le_inv_col {d : ℕ} (x : Cols d) (hx : LinearIndependent ℝ x) (i : Fin d) :
    lamMin x ≤ invM x i i / ∑ j, invM x j i ^ 2 := by
  have hcol := pg_mulVec_col (pg_gram_mul_inv hx) i
  have h := pg_lam_quad x (fun j => invM x j i)
  rw [hcol, dotProduct_single_one] at h
  have hcc : dotProduct (fun j => invM x j i) (fun j => invM x j i) = ∑ j, invM x j i ^ 2 := by
    show ∑ j, invM x j i * invM x j i = _
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [hcc] at h
  have hpos : 0 < ∑ j, invM x j i ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_
    have hz : ∀ j, invM x j i = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (invM x j i)).mp h0.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have h1 : (∑ l, gramM x i l * invM x l i) = 1 := by
      have := congrFun (congrFun (pg_gram_mul_inv hx) i) i
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 : (∑ l, gramM x i l * invM x l i) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hz l, mul_zero]
    linarith
  rw [le_div_iff₀ hpos]
  exact h

/-! ### One-dimensional Gaussian facts along a unit vector -/

theorem pg_map_inner_unit {d : ℕ} {w : E d} (hw : ‖w‖ = 1) :
    (stdGaussian (E d)).map (fun x => ⟪w, x⟫) = γ := by
  have h := map_inner_stdGaussian w
  have hn : ‖w‖₊ = 1 := NNReal.eq hw
  rw [hn, one_pow] at h
  exact h

theorem pg_integral_sq : ∫ z, z ^ 2 ∂γ = 1 := by
  have h := variance_of_integral_eq_zero (μ := γ) (X := fun z : ℝ => z) aemeasurable_id'
    integral_id_gaussianReal
  exact h.symm.trans (variance_fun_id_gaussianReal.trans NNReal.coe_one)

theorem pg_lintegral_sq : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂γ = 1 := by
  have hint : Integrable (fun z : ℝ => z ^ 2) γ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => sq_nonneg z),
    pg_integral_sq, ENNReal.ofReal_one]

theorem pg_lintegral_inner_sq {d : ℕ} {w : E d} (hw : ‖w‖ = 1) :
    ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d) = 1 := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
  have h : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂((stdGaussian (E d)).map fun x => ⟪w, x⟫)
      = ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d) :=
    lintegral_map hm (pg_measurable_inner w)
  rw [← h, pg_map_inner_unit hw]
  exact pg_lintegral_sq

/-- Markov for one squared projection. -/
theorem pg_sq_tail {d : ℕ} {w : E d} (hw : ‖w‖ = 1) {s : ℝ} (hs : 0 < s) :
    stdGaussian (E d) {a | s ≤ ⟪w, a⟫ ^ 2} ≤ ENNReal.ofReal (1 / s) := by
  have hf : Measurable fun a : E d => ENNReal.ofReal (⟪w, a⟫ ^ 2) :=
    ((pg_measurable_inner w).pow_const 2).ennreal_ofReal
  calc stdGaussian (E d) {a | s ≤ ⟪w, a⟫ ^ 2}
      ≤ stdGaussian (E d) {a | ENNReal.ofReal s ≤ ENNReal.ofReal (⟪w, a⟫ ^ 2)} :=
        measure_mono fun a ha => ENNReal.ofReal_le_ofReal ha
    _ ≤ (∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d)) / ENNReal.ofReal s :=
        meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.mpr hs).ne'
          ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / s) := by
        rw [pg_lintegral_inner_sq hw, ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_one]

/-- `1/R_ii` is the squared distance of `x i` to the span of the others: chi-square, one degree
of freedom. Markov's inequality is enough. -/
theorem residual_tail {d : ℕ} (i : Fin d) {s : ℝ} (hs : 0 < s) :
    gaussCols d {x | s < (invM x i i)⁻¹} ≤ ENNReal.ofReal (1 / s) := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    have hS : MeasurableSet {x : Cols (n + 1) | s < (invM x i i)⁻¹} :=
      measurableSet_lt measurable_const (measurable_invM_entry i i).inv
    unfold gaussCols
    refine pg_slice (stdGaussian (E (n + 1))) i hS fun x' => ?_
    obtain ⟨w, hw1, hw⟩ := pg_exists_unit_normal (Nat.lt_succ_self n) x'
    refine (measure_mono ?_).trans (pg_sq_tail hw1 hs)
    intro a ha
    have ha' : s < (invM (i.insertNth a x' : Cols (n + 1)) i i)⁻¹ := ha
    show s ≤ ⟪w, a⟫ ^ 2
    by_cases hx : LinearIndependent ℝ (i.insertNth a x' : Cols (n + 1))
    · have hperp : ∀ k, k ≠ i → ⟪(i.insertNth a x' : Cols (n + 1)) k, w⟫ = 0 := by
        intro k hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]
        exact hw j
      rw [pg_residual hx i hw1 hperp, Fin.insertNth_apply_same] at ha'
      exact ha'.le
    · rw [pg_invM_eq_zero hx, Matrix.zero_apply, _root_.inv_zero] at ha'
      exact absurd ha' (not_lt.mpr hs.le)

/-! ### Small ball for one coefficient -/

/-- `|⟨z,a⟩| < τ |z|²` has probability at most `τ |z|`. -/
theorem pg_small_ball {d : ℕ} (z : E d) {τ : ℝ} (hτ : 0 ≤ τ) :
    stdGaussian (E d) {a | |⟪z, a⟫| < τ * ‖z‖ ^ 2} ≤ ENNReal.ofReal (τ * ‖z‖) := by
  by_cases hz : z = 0
  · have : {a : E d | |⟪z, a⟫| < τ * ‖z‖ ^ 2} = ∅ := by
      ext a
      simp [hz]
    rw [this]
    simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hsub : {a : E d | |⟪z, a⟫| < τ * ‖z‖ ^ 2}
      ⊆ (fun a => ⟪‖z‖⁻¹ • z, a⟫) ⁻¹' {t : ℝ | |t| < τ * ‖z‖} := by
    intro a ha
    have ha' : |⟪z, a⟫| < τ * ‖z‖ ^ 2 := ha
    show |⟪‖z‖⁻¹ • z, a⟫| < τ * ‖z‖
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hn)]
    calc ‖z‖⁻¹ * |⟪z, a⟫| < ‖z‖⁻¹ * (τ * ‖z‖ ^ 2) :=
          mul_lt_mul_of_pos_left ha' (inv_pos.mpr hn)
      _ = (‖z‖⁻¹ * ‖z‖) * (τ * ‖z‖) := by ring
      _ = τ * ‖z‖ := by rw [inv_mul_cancel₀ hn.ne', one_mul]
  have hmeas : MeasurableSet {t : ℝ | |t| < τ * ‖z‖} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (pg_measurable_inner (‖z‖⁻¹ • z)) hmeas, pg_map_inner_unit hu]
  exact gaussian_small_ball (mul_nonneg hτ hn.le)

/-- The regression identity: with `q_a = ⟨w_a, x_j⟩` and `z = q₀ w₀ + q₁ w₁`,
`R_ii ⟨z, x_i⟩ + R_ji (q₀² + q₁²) = 0`, and `q ≠ 0`. -/
theorem pg_coeff_identity {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) {i j : Fin d}
    (hij : j ≠ i) {w₀ w₁ : E d} (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫ = 0)
    (hw₀ : ∀ k, k ≠ i → k ≠ j → ⟪x k, w₀⟫ = 0) (hw₁ : ∀ k, k ≠ i → k ≠ j → ⟪x k, w₁⟫ = 0)
    {q₀ q₁ : ℝ} (hq₀ : ⟪x j, w₀⟫ = q₀) (hq₁ : ⟪x j, w₁⟫ = q₁) :
    0 < q₀ ^ 2 + q₁ ^ 2 ∧
      invM x i i * ⟪q₀ • w₀ + q₁ • w₁, x i⟫ + invM x j i * (q₀ ^ 2 + q₁ ^ 2) = 0 := by
  have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
  -- `q ≠ 0`: otherwise `w₀` and `w₁` are both multiples of the dual vector
  have hq : q₀ ^ 2 + q₁ ^ 2 ≠ 0 := by
    intro h0
    have hq0 : q₀ = 0 := by
      have : q₀ ^ 2 = 0 := by linarith [sq_nonneg q₀, sq_nonneg q₁]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have hq1 : q₁ = 0 := by
      have : q₁ ^ 2 = 0 := by linarith [sq_nonneg q₀, sq_nonneg q₁]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have e₀ := pg_eq_smul_dual hx i w₀ fun k hk => by
      by_cases hkj : k = j
      · rw [hkj, hq₀, hq0]
      · exact hw₀ k hk hkj
    have e₁ := pg_eq_smul_dual hx i w₁ fun k hk => by
      by_cases hkj : k = j
      · rw [hkj, hq₁, hq1]
      · exact hw₁ k hk hkj
    have a00 : ⟪w₀, w₀⟫ = ⟪x i, w₀⟫ * ⟪w₀, pgDual x i⟫ :=
      (congrArg (fun z => ⟪w₀, z⟫) e₀).trans (real_inner_smul_right _ _ _)
    have a01 : ⟪w₀, w₁⟫ = ⟪x i, w₁⟫ * ⟪w₀, pgDual x i⟫ :=
      (congrArg (fun z => ⟪w₀, z⟫) e₁).trans (real_inner_smul_right _ _ _)
    have a11 : ⟪w₁, w₁⟫ = ⟪x i, w₁⟫ * ⟪w₁, pgDual x i⟫ :=
      (congrArg (fun z => ⟪w₁, z⟫) e₁).trans (real_inner_smul_right _ _ _)
    rw [h00] at a00
    rw [h01] at a01
    rw [h11] at a11
    have hne : ⟪w₀, pgDual x i⟫ ≠ 0 := by
      intro h
      rw [h, mul_zero] at a00
      exact one_ne_zero a00
    have hz : ⟪x i, w₁⟫ = 0 := (mul_eq_zero.mp a01.symm).resolve_right hne
    rw [hz, zero_mul] at a11
    exact one_ne_zero a11
  refine ⟨lt_of_le_of_ne (by positivity) (Ne.symm hq), ?_⟩
  -- the vector `w = q₁ w₀ - q₀ w₁` is orthogonal to every column but the `i`-th
  have hperp : ∀ k, k ≠ i → ⟪x k, q₁ • w₀ - q₀ • w₁⟫ = 0 := by
    intro k hk
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    by_cases hkj : k = j
    · rw [hkj, hq₀, hq₁]
      ring
    · rw [hw₀ k hk hkj, hw₁ k hk hkj]
      ring
  have ew := pg_eq_smul_dual hx i _ hperp
  have hww : ⟪q₁ • w₀ - q₀ • w₁, q₁ • w₀ - q₀ • w₁⟫ = q₀ ^ 2 + q₁ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    ring
  have hzw : ⟪q₀ • w₀ + q₁ • w₁, q₁ • w₀ - q₀ • w₁⟫ = 0 := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    ring
  have b1 : ⟪q₁ • w₀ - q₀ • w₁, q₁ • w₀ - q₀ • w₁⟫
      = ⟪x i, q₁ • w₀ - q₀ • w₁⟫ * ⟪q₁ • w₀ - q₀ • w₁, pgDual x i⟫ :=
    (congrArg (fun z => ⟪q₁ • w₀ - q₀ • w₁, z⟫) ew).trans (real_inner_smul_right _ _ _)
  have b2 : ⟪q₀ • w₀ + q₁ • w₁, q₁ • w₀ - q₀ • w₁⟫
      = ⟪x i, q₁ • w₀ - q₀ • w₁⟫ * ⟪q₀ • w₀ + q₁ • w₁, pgDual x i⟫ :=
    (congrArg (fun z => ⟪q₀ • w₀ + q₁ • w₁, z⟫) ew).trans (real_inner_smul_right _ _ _)
  have hβ : ⟪x i, q₁ • w₀ - q₀ • w₁⟫ ≠ 0 := by
    intro h
    rw [h, zero_mul, hww] at b1
    exact hq b1
  have hzd : ⟪q₀ • w₀ + q₁ • w₁, pgDual x i⟫ = 0 := by
    rw [hzw] at b2
    exact (mul_eq_zero.mp b2.symm).resolve_left hβ
  -- expand the dual vector: only the columns `i` and `j` contribute
  have hzk : ∀ k, k ≠ i ∧ k ≠ j → invM x k i * ⟪q₀ • w₀ + q₁ • w₁, x k⟫ = 0 := by
    rintro k ⟨hki, hkj⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x k) w₀,
      real_inner_comm (x k) w₁, hw₀ k hki hkj, hw₁ k hki hkj]
    ring
  have hzj : ⟪q₀ • w₀ + q₁ • w₁, x j⟫ = q₀ ^ 2 + q₁ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x j) w₀,
      real_inner_comm (x j) w₁, hq₀, hq₁]
    ring
  have hexp : ⟪q₀ • w₀ + q₁ • w₁, pgDual x i⟫
      = ∑ k, invM x k i * ⟪q₀ • w₀ + q₁ • w₁, x k⟫ := by
    rw [pgDual, inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  rw [hexp, Fintype.sum_eq_add i j (Ne.symm hij) hzk, hzj] at hzd
  exact hzd

/-- Real arithmetic behind the inclusion of events. -/
theorem pg_coeff_arith {r ρ p N τ : ℝ} (hN : 0 < N) (hid : r * p + ρ * N = 0)
    (h : |ρ| < τ * |r|) : |p| < τ * N := by
  have hr : 0 < |r| := by
    rcases (abs_nonneg r).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      exact absurd h (not_lt.mpr (abs_nonneg ρ))
    · exact h0
  have h1 : |r| * |p| = |ρ| * N := by
    have : r * p = -(ρ * N) := by linarith
    rw [← abs_mul, this, abs_neg, abs_mul, abs_of_pos hN]
  have h2 : |r| * |p| < |r| * (τ * N) := by
    rw [h1]
    calc |ρ| * N < (τ * |r|) * N := mul_lt_mul_of_pos_right h hN
      _ = |r| * (τ * N) := by ring
  exact lt_of_mul_lt_mul_left h2 hr.le

/-- `τ ‖z‖` integrates to at most `√2 τ` when `‖z‖² = q₀² + q₁²`; via `2√2 t ≤ t² + 2`. -/
theorem pg_norm_le {t : ℝ} : t ≤ √2 / 4 * t ^ 2 + √2 / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 ≤ √2 / 4 * (t - √2) ^ 2 :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (sq_nonneg _)
  have h4 : √2 / 4 * (t - √2) ^ 2 = √2 / 4 * t ^ 2 - √2 ^ 2 / 2 * t + √2 ^ 2 * √2 / 4 := by ring
  rw [h4, h2] at h3
  linarith

theorem pg_lintegral_norm {d : ℕ} {w₀ w₁ : E d} (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h01 : ⟪w₀, w₁⟫ = 0) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ b, ENNReal.ofReal (τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖) ∂stdGaussian (E d)
      ≤ ENNReal.ofReal (√2 * τ) := by
  have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
  have hA : 0 ≤ τ * (√2 / 4) := by positivity
  have hB : 0 ≤ τ * (√2 / 2) := by positivity
  have hm : ∀ w : E d, Measurable fun b : E d => ENNReal.ofReal (⟪w, b⟫ ^ 2) := fun w =>
    ((pg_measurable_inner w).pow_const 2).ennreal_ofReal
  have hpt : ∀ b : E d, ENNReal.ofReal (τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖)
      ≤ (ENNReal.ofReal (τ * (√2 / 4)) * ENNReal.ofReal (⟪w₀, b⟫ ^ 2)
          + ENNReal.ofReal (τ * (√2 / 4)) * ENNReal.ofReal (⟪w₁, b⟫ ^ 2))
        + ENNReal.ofReal (τ * (√2 / 2)) := by
    intro b
    have hsq : ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖ ^ 2 = ⟪w₀, b⟫ ^ 2 + ⟪w₁, b⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_comm b w₀, real_inner_comm b w₁]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    have hle := pg_norm_le (t := ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖)
    rw [hsq] at hle
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_add (mul_nonneg hA (sq_nonneg _)) (mul_nonneg hA (sq_nonneg _)),
      ← ENNReal.ofReal_add
        (add_nonneg (mul_nonneg hA (sq_nonneg _)) (mul_nonneg hA (sq_nonneg _))) hB]
    refine ENNReal.ofReal_le_ofReal ?_
    calc τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖
        ≤ τ * (√2 / 4 * (⟪w₀, b⟫ ^ 2 + ⟪w₁, b⟫ ^ 2) + √2 / 2) :=
          mul_le_mul_of_nonneg_left hle hτ.le
      _ = τ * (√2 / 4) * ⟪w₀, b⟫ ^ 2 + τ * (√2 / 4) * ⟪w₁, b⟫ ^ 2 + τ * (√2 / 2) := by ring
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_add_left ((hm w₀).const_mul _),
    lintegral_const_mul _ (hm w₀), lintegral_const_mul _ (hm w₁), pg_lintegral_inner_sq h₀,
    pg_lintegral_inner_sq h₁, lintegral_const, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_add (add_nonneg hA hA) hB]
  congr 1
  ring

/-- Small ball for one regression coefficient `a_j = -R_ji/R_ii`, uniform in `d`, `i`, `j`. -/
theorem coeff_small_ball {d : ℕ} {i j : Fin d} (hij : j ≠ i) {τ : ℝ} (hτ : 0 < τ) :
    gaussCols d {x | |invM x j i| < τ * |invM x i i|} ≤ ENNReal.ofReal (√2 * τ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := by
    have h1 := Fin.val_ne_of_ne hij
    have h2 := i.isLt
    have h3 := j.isLt
    exact ⟨d - 2, by omega⟩
  have hS : MeasurableSet {x : Cols (n + 2) | |invM x j i| < τ * |invM x i i|} :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_invM_entry j i))
      ((continuous_abs.measurable.comp (measurable_invM_entry i i)).const_mul τ)
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
  unfold gaussCols
  refine pg_slice_two (stdGaussian (E (n + 2))) i j' hS fun x' => ?_
  obtain ⟨w₀, w₁, h₀, h₁, h01, hv₀, hv₁⟩ := pg_exists_normal_pair (Nat.lt_succ_self (n + 1)) x'
  refine (lintegral_mono fun b => ?_).trans (pg_lintegral_norm h₀ h₁ h01 hτ)
  refine (measure_mono ?_).trans (pg_small_ball (⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁) hτ.le)
  intro a ha
  show |⟪⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁, a⟫| < τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖ ^ 2
  obtain ⟨x, hxdef⟩ : ∃ x : Cols (n + 2),
      x = i.insertNth a (j'.insertNth b x' : Fin (n + 1) → E (n + 2)) := ⟨_, rfl⟩
  have ha' : |invM x (i.succAbove j') i| < τ * |invM x i i| := by rw [hxdef]; exact ha
  have hxi : x i = a := by rw [hxdef, Fin.insertNth_apply_same]
  have hxj : x (i.succAbove j') = b := by
    rw [hxdef, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  have hxk : ∀ k, k ≠ i → k ≠ i.succAbove j' → ∃ l, x k = x' l := by
    intro k hk hkj
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    have hk' : k' ≠ j' := fun h => hkj (by rw [h])
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk'
    exact ⟨l, by rw [hxdef, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]⟩
  by_cases hx : LinearIndependent ℝ x
  · have hid := pg_coeff_identity hx hij h₀ h₁ h01
      (fun k hk hkj => by obtain ⟨l, hl⟩ := hxk k hk hkj; rw [hl]; exact hv₀ l)
      (fun k hk hkj => by obtain ⟨l, hl⟩ := hxk k hk hkj; rw [hl]; exact hv₁ l)
      (q₀ := ⟪b, w₀⟫) (q₁ := ⟪b, w₁⟫) (by rw [hxj]) (by rw [hxj])
    have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
    have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
    have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
    have hsq : ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖ ^ 2 = ⟪b, w₀⟫ ^ 2 + ⟪b, w₁⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    rw [hsq]
    have h2 := hid.2
    rw [hxi] at h2
    exact pg_coeff_arith hid.1 h2 ha'
  · rw [pg_invM_eq_zero hx, Matrix.zero_apply, Matrix.zero_apply, abs_zero, mul_zero] at ha'
    exact absurd ha' (lt_irrefl 0)

/-! ### At least half of the coefficients are not small -/

/-- Deterministic count: a small sum of squares forces at least half of the terms to be small. -/
theorem pg_count {ι : Type*} (J : Finset ι) (r : ι → ℝ) {R τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∑ j ∈ J, r j ^ 2 < τ ^ 2 * (J.card : ℝ) / 2 * R ^ 2) :
    (J.card : ℝ) / 2 ≤ ∑ j ∈ J, (if |r j| < τ * |R| then (1 : ℝ) else 0) := by
  have h1 : ∀ j ∈ J, τ ^ 2 * R ^ 2 * (1 - (if |r j| < τ * |R| then (1 : ℝ) else 0))
      ≤ r j ^ 2 := by
    intro j _
    by_cases hj : |r j| < τ * |R|
    · rw [if_pos hj, sub_self, mul_zero]
      exact sq_nonneg _
    · rw [if_neg hj, sub_zero, mul_one]
      have h2 : (τ * |R|) ^ 2 ≤ |r j| ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hτ (abs_nonneg _)) (not_lt.mp hj) 2
      rwa [mul_pow, sq_abs, sq_abs] at h2
  have h2 := Finset.sum_le_sum h1
  have h3 : ∑ j ∈ J, τ ^ 2 * R ^ 2 * (1 - (if |r j| < τ * |R| then (1 : ℝ) else 0))
      = τ ^ 2 * R ^ 2 * ((J.card : ℝ)
        - ∑ j ∈ J, (if |r j| < τ * |R| then (1 : ℝ) else 0)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h3] at h2
  generalize ∑ j ∈ J, (if |r j| < τ * |R| then (1 : ℝ) else 0) = N at h2 ⊢
  by_contra hc
  have hc' : 0 ≤ (J.card : ℝ) / 2 - N := by linarith [not_le.mp hc]
  have h4 : 0 ≤ τ ^ 2 * R ^ 2 * ((J.card : ℝ) / 2 - N) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hc'
  have h5 : τ ^ 2 * R ^ 2 * ((J.card : ℝ) - N)
      = τ ^ 2 * (J.card : ℝ) / 2 * R ^ 2 + τ ^ 2 * R ^ 2 * ((J.card : ℝ) / 2 - N) := by ring
  linarith

/-- At least half of the coefficients are not small. -/
theorem coeff_sum_lower {d : ℕ} (hd : 2 ≤ d) (i : Fin d) {τ : ℝ} (hτ : 0 < τ) :
    gaussCols d {x | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2} ≤ ENNReal.ofReal (2 * √2 * τ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hcard : (((Finset.univ.erase i).card : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hT : ∀ j, MeasurableSet {x : Cols d | |invM x j i| < τ * |invM x i i|} := fun j =>
    measurableSet_lt (continuous_abs.measurable.comp (measurable_invM_entry j i))
      ((continuous_abs.measurable.comp (measurable_invM_entry i i)).const_mul τ)
  have hfm : ∀ j, Measurable
      ({x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞)) :=
    fun j => measurable_one.indicator (hT j)
  have hF : Measurable fun x : Cols d => ∑ j ∈ Finset.univ.erase i,
      {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x :=
    Finset.measurable_fun_sum _ fun j _ => hfm j
  have hsub : {x : Cols d | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2}
      ⊆ {x | ENNReal.ofReal (((d : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.univ.erase i,
        {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x} := by
    intro x hx
    have hx' : ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2 := hx
    rw [← hcard] at hx'
    have h : ((Finset.univ.erase i).card : ℝ) / 2 ≤ ∑ j ∈ Finset.univ.erase i,
        (if |invM x j i| < τ * |invM x i i| then (1 : ℝ) else 0) :=
      pg_count (Finset.univ.erase i) (fun j => invM x j i) hτ.le hx'
    rw [hcard] at h
    show ENNReal.ofReal (((d : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.univ.erase i,
      {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    have hnn : ∀ j ∈ Finset.univ.erase i,
        (0 : ℝ) ≤ (if |invM x j i| < τ * |invM x i i| then (1 : ℝ) else 0) := by
      intro j _
      split_ifs <;> norm_num
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : |invM x j i| < τ * |invM x i i|
    · rw [if_pos hj, ENNReal.ofReal_one]
      refine Eq.symm (Set.indicator_of_mem ?_ _)
      exact hj
    · rw [if_neg hj, ENNReal.ofReal_zero]
      refine Eq.symm (Set.indicator_of_notMem ?_ _)
      exact hj
  have hint : ∫⁻ x, ∑ j ∈ Finset.univ.erase i,
      {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
        ∂gaussCols d ≤ ENNReal.ofReal (((d : ℝ) - 1) * (√2 * τ)) := by
    rw [lintegral_finsetSum _ fun j _ => hfm j]
    calc ∑ j ∈ Finset.univ.erase i, ∫⁻ x,
          {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
            ∂gaussCols d
        ≤ ∑ _j ∈ Finset.univ.erase i, ENNReal.ofReal (√2 * τ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [lintegral_indicator_one (hT j)]
          exact coeff_small_ball (Finset.ne_of_mem_erase hj) hτ
      _ = ENNReal.ofReal (((d : ℝ) - 1) * (√2 * τ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
  calc gaussCols d {x | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2}
      ≤ gaussCols d {x | ENNReal.ofReal (((d : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.univ.erase i,
        {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ∑ j ∈ Finset.univ.erase i,
          {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
            ∂gaussCols d) / ENNReal.ofReal (((d : ℝ) - 1) / 2) :=
        meas_ge_le_lintegral_div hF.aemeasurable (ENNReal.ofReal_pos.mpr hD).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (((d : ℝ) - 1) * (√2 * τ)) / ENNReal.ofReal (((d : ℝ) - 1) / 2) :=
        ENNReal.div_le_div_right hint _
    _ = ENNReal.ofReal (2 * √2 * τ) := by
        rw [← ENNReal.ofReal_div_of_pos hD]
        congr 1
        have hne : (d : ℝ) - 1 ≠ 0 := by
          have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
          exact this.ne'
        rw [div_div_eq_mul_div, div_eq_iff hne]
        ring

/-! ### Tightness of `d l₁(M)` -/

/-- Deterministic combination of the residual bound and the coefficient bound. -/
theorem pg_lamMin_bound {d : ℕ} (hd : 2 ≤ d) {x : Cols d} (hx : LinearIndependent ℝ x)
    (i : Fin d) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (h1 : (invM x i i)⁻¹ ≤ s)
    (h2 : τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2) :
    lamMin x ≤ 4 * s / τ ^ 2 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  have hK : 0 ≤ 4 * s / τ ^ 2 / d := by positivity
  have hle := lamMin_le_inv_col x hx i
  have hsum0 : 0 ≤ ∑ j, invM x j i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases le_or_gt (invM x i i) 0 with hR | hR
  · exact hle.trans ((div_nonpos_of_nonpos_of_nonneg hR hsum0).trans hK)
  · have hsub : ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2 ≤ ∑ j, invM x j i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => sq_nonneg _
    have hc : 0 < τ ^ 2 * ((d : ℝ) - 1) / 2 := by positivity
    have hP : 0 < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2 := mul_pos hc (pow_pos hR 2)
    have hcoef : (τ ^ 2 * ((d : ℝ) - 1) / 2)⁻¹ ≤ 4 / (τ ^ 2 * d) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hc (mul_pos hτ2 hd0)]
      have h3 : 0 ≤ τ ^ 2 * ((d : ℝ) - 2) := mul_nonneg hτ2.le (by linarith)
      linarith [(by ring : 4 * (τ ^ 2 * ((d : ℝ) - 1) / 2)
        = 1 * (τ ^ 2 * d) + τ ^ 2 * ((d : ℝ) - 2))]
    calc lamMin x ≤ invM x i i / ∑ j, invM x j i ^ 2 := hle
      _ ≤ invM x i i / (τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2) :=
          div_le_div_of_nonneg_left hR.le hP (h2.trans hsub)
      _ = (invM x i i)⁻¹ * (τ ^ 2 * ((d : ℝ) - 1) / 2)⁻¹ := by
          have hRne := hR.ne'
          have hcne := hc.ne'
          generalize τ ^ 2 * ((d : ℝ) - 1) / 2 = c at hcne ⊢
          rw [div_eq_iff (mul_ne_zero hcne (pow_ne_zero 2 hRne))]
          calc invM x i i = ((invM x i i)⁻¹ * invM x i i) * (c⁻¹ * c) * invM x i i := by
                rw [inv_mul_cancel₀ hRne, inv_mul_cancel₀ hcne, one_mul, one_mul]
            _ = (invM x i i)⁻¹ * c⁻¹ * (c * invM x i i ^ 2) := by ring
      _ ≤ s * (4 / (τ ^ 2 * d)) :=
          mul_le_mul h1 hcoef (inv_pos.mpr hc).le hs.le
      _ = 4 * s / τ ^ 2 / d := by
          ring

/-- **(f)** `l₁(M) = O_P(1/d)`. -/
theorem lamMin_tight : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀,
    gaussCols d {x | K / d < lamMin x} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have h2pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨s, hsdef⟩ : ∃ s, s = 2 / ε := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = ε / (4 * √2) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have es : 1 / s = ε / 2 := by rw [hsdef, one_div_div]
  have eτ : 2 * √2 * τ = ε / 2 := by
    calc 2 * √2 * τ = (√2 / √2) * (ε / 2) := by rw [hτdef]; ring
      _ = ε / 2 := by rw [div_self h2pos.ne', one_mul]
  refine ⟨4 * s / τ ^ 2, by positivity, 2, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := hd
  obtain ⟨i⟩ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsub : ∀ x : Cols d, (colMat x).det ≠ 0 → x ∈ {x : Cols d | 4 * s / τ ^ 2 / d < lamMin x} →
      x ∈ {x : Cols d | s < (invM x i i)⁻¹} ∪
        {x : Cols d | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
          < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2} := by
    intro x hx hxE
    have hxE' : 4 * s / τ ^ 2 / d < lamMin x := hxE
    by_cases hA : s < (invM x i i)⁻¹
    · exact Or.inl hA
    by_cases hB : ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2
    · exact Or.inr hB
    have hb := pg_lamMin_bound hd2 ((linearIndependent_iff_det x).mpr hx) i hs hτ
      (not_lt.mp hA) (not_lt.mp hB)
    exact absurd hxE' (not_lt.mpr hb)
  calc gaussCols d {x | 4 * s / τ ^ 2 / d < lamMin x}
      ≤ gaussCols d ({x | s < (invM x i i)⁻¹} ∪
        {x | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
          < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2}) :=
        pg_measure_le_of_ae (gaussCols_ae_det_ne_zero d) hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / s) + ENNReal.ofReal (2 * √2 * τ) :=
        add_le_add (residual_tail i hs) (coeff_sum_lower hd2 i hτ)
    _ = ENNReal.ofReal ε := by
        rw [es, eτ, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-! ### Comparison of `Sig` with the resolvent -/

/-- Entrywise comparison `λ R_aa ≤ (λ + t) G_aa`, with no spectral theorem. -/
theorem pg_diag_ineq {d : ℕ} {M R G : Matrix (Fin d) (Fin d) ℝ} {lam t : ℝ}
    (hsym : ∀ u v : Fin d → ℝ, dotProduct u (M.mulVec v) = dotProduct (M.mulVec u) v)
    (hMR : M * R = 1) (hRM : R * M = 1)
    (hG : (M + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * G = 1)
    (hlam : 0 ≤ lam) (ht : 0 < t)
    (hq : ∀ c : Fin d → ℝ, lam * dotProduct c c ≤ dotProduct c (M.mulVec c)) (a : Fin d) :
    lam * R a a ≤ (lam + t) * G a a := by
  obtain ⟨g, hgdef⟩ : ∃ g : Fin d → ℝ, g = fun j => G j a := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : Fin d → ℝ, h = R.mulVec g := ⟨_, rfl⟩
  have hMh : M.mulVec h = g := by
    rw [hhdef, Matrix.mulVec_mulVec, hMR, Matrix.one_mulVec]
  have hg : M.mulVec g + t • g = Pi.single a 1 := by
    have := pg_mulVec_col hG a
    rw [← hgdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this
  have hr : (fun j => R j a) = g + t • h := by
    have h1 : M.mulVec (g + t • h) = Pi.single a 1 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMh, hg]
    calc (fun j => R j a) = R.mulVec (Pi.single a 1) :=
          (Matrix.mulVec_single_one R a).symm
      _ = R.mulVec (M.mulVec (g + t • h)) := by rw [h1]
      _ = g + t • h := by rw [Matrix.mulVec_mulVec, hRM, Matrix.one_mulVec]
  have hRaa : R a a = g a + t * h a := congrFun hr a
  have hGaa : G a a = g a := by rw [hgdef]
  have hga : g a = dotProduct g (M.mulVec g) + t * dotProduct g g := by
    calc g a = dotProduct g (Pi.single a 1) := (dotProduct_single_one g a).symm
      _ = dotProduct g (M.mulVec g + t • g) := by rw [hg]
      _ = _ := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hha : h a = dotProduct g g + t * dotProduct h g := by
    calc h a = dotProduct h (Pi.single a 1) := (dotProduct_single_one h a).symm
      _ = dotProduct h (M.mulVec g + t • g) := by rw [hg]
      _ = dotProduct h (M.mulVec g) + t * dotProduct h g := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = _ := by rw [hsym h g, hMh]
  have I1 := hq g
  have I0 : lam * dotProduct h h ≤ dotProduct h g := by
    have := hq h
    rwa [hMh] at this
  have hhh : 0 ≤ dotProduct h h := Finset.sum_nonneg fun k _ => mul_self_nonneg (h k)
  have hgg : 0 ≤ dotProduct g g := Finset.sum_nonneg fun k _ => mul_self_nonneg (g k)
  have hCS : dotProduct h g ^ 2 ≤ dotProduct h h * dotProduct g g := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h g
    have e1 : ∑ k, h k ^ 2 = dotProduct h h := Finset.sum_congr rfl fun k _ => sq (h k)
    have e2 : ∑ k, g k ^ 2 = dotProduct g g := Finset.sum_congr rfl fun k _ => sq (g k)
    rw [e1, e2] at h1
    exact h1
  have I2 : lam * dotProduct h g ≤ dotProduct g g := by
    have hs0 : 0 ≤ dotProduct h g := (mul_nonneg hlam hhh).trans I0
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact hgg
    · refine le_of_mul_le_mul_left ?_ h0
      calc dotProduct h g * (lam * dotProduct h g) = lam * dotProduct h g ^ 2 := by ring
        _ ≤ lam * (dotProduct h h * dotProduct g g) := mul_le_mul_of_nonneg_left hCS hlam
        _ = (lam * dotProduct h h) * dotProduct g g := by ring
        _ ≤ dotProduct h g * dotProduct g g := mul_le_mul_of_nonneg_right I0 hgg
  have I3 : lam * h a ≤ g a := by
    have h1 : t * (lam * dotProduct h g) ≤ t * dotProduct g g :=
      mul_le_mul_of_nonneg_left I2 ht.le
    calc lam * h a = lam * dotProduct g g + t * (lam * dotProduct h g) := by rw [hha]; ring
      _ ≤ dotProduct g (M.mulVec g) + t * dotProduct g g := add_le_add I1 h1
      _ = g a := hga.symm
  have I4 : t * (lam * h a) ≤ t * g a := mul_le_mul_of_nonneg_left I3 ht.le
  rw [hRaa, hGaa]
  calc lam * (g a + t * h a) = lam * g a + t * (lam * h a) := by ring
    _ ≤ lam * g a + t * g a := by linarith
    _ = (lam + t) * g a := by ring

theorem pg_gram_symm {d : ℕ} (x : Cols d) (u v : Fin d → ℝ) :
    dotProduct u ((gramM x).mulVec v) = dotProduct ((gramM x).mulVec u) v := by
  have hT : (gramM x).transpose = gramM x := by
    ext a b
    exact real_inner_comm (x a) (x b)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]

theorem Sig_le_resolvent {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d)
    (hx : LinearIndependent ℝ x) : Sig x ≤ (lamMin x + t) * (res t x).trace := by
  have hG : (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * res t x = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_shift ht x).isUnit)
  have h : ∀ a, lamMin x * invM x a a ≤ (lamMin x + t) * res t x a a :=
    pg_diag_ineq (pg_gram_symm x) (pg_gram_mul_inv hx) (pg_inv_mul_gram hx) hG
      (pg_lamMin_nonneg x) ht (pg_lam_quad x)
  show lamMin x * ∑ a, invM x a a ≤ (lamMin x + t) * ∑ a, res t x a a
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => h a

/-- Second-moment Markov bound for the resolvent trace at `t = 1/d`. -/
theorem pg_trace_tail {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B) :
    gaussCols d {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2}
      ≤ ENNReal.ofReal (3 / B ^ 2) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ht : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd0
  have hcont : Continuous fun x : Cols d => (res (1 / (d : ℝ)) x).trace ^ 2 := by
    have h1 : Continuous fun x : Cols d => ∑ a, res (1 / (d : ℝ)) x a a :=
      continuous_finsetSum _ fun a _ => continuous_res_entry ht a a
    exact h1.pow 2
  have hint : Integrable (fun x : Cols d => (res (1 / (d : ℝ)) x).trace ^ 2) (gaussCols d) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable ((d / (1 / (d : ℝ))) ^ 2)
      (ae_of_all _ fun x => ?_)
    obtain ⟨h0, h1⟩ := trace_res_bounds ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := gaussCols d)
    (f := fun x : Cols d => (res (1 / (d : ℝ)) x).trace ^ 2)
    (ae_of_all _ fun x : Cols d => sq_nonneg ((res (1 / (d : ℝ)) x).trace)) hint ((B * d) ^ 2)
  have hM2 := hM.trans (resolvent_second_moment hd)
  have hreal : (gaussCols d).real {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2}
      ≤ 3 / B ^ 2 := by
    rw [le_div_iff₀ (pow_pos hB 2)]
    have hd2 : 0 < (d : ℝ) ^ 2 := pow_pos hd0 2
    refine le_of_mul_le_mul_right ?_ hd2
    calc _ = (B * d) ^ 2 *
          (gaussCols d).real {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2} := by ring
      _ ≤ 3 * (d : ℝ) ^ 2 := hM2
  rw [← ofReal_measureReal (measure_ne_top (gaussCols d) _)]
  exact ENNReal.ofReal_le_ofReal hreal

theorem Sig_tight : ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀,
    gaussCols d {x | S < Sig x} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK, d₀, hd₀⟩ := lamMin_tight (ε / 2) hε2
  obtain ⟨B, hBdef⟩ : ∃ B, B = √(6 / ε) := ⟨_, rfl⟩
  have h6 : 0 < 6 / ε := by positivity
  have hB : 0 < B := by rw [hBdef]; exact Real.sqrt_pos.mpr h6
  have hB2 : 3 / B ^ 2 = ε / 2 := by
    rw [hBdef, Real.sq_sqrt h6.le]
    rw [div_div_eq_mul_div]
    ring
  refine ⟨(K + 1) * B, by positivity, max d₀ 1, fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le Nat.one_pos ((le_max_right d₀ 1).trans hd)
  have hd2 : d ≥ d₀ := (le_max_left d₀ 1).trans hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have ht : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd0
  have hsub : ∀ x : Cols d, (colMat x).det ≠ 0 → x ∈ {x : Cols d | (K + 1) * B < Sig x} →
      x ∈ {x : Cols d | K / d < lamMin x} ∪
        {x : Cols d | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2} := by
    intro x hx hxE
    have hxE' : (K + 1) * B < Sig x := hxE
    by_cases hA : K / d < lamMin x
    · exact Or.inl hA
    by_cases hC : (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2
    · exact Or.inr hC
    have hl : lamMin x ≤ K / d := not_lt.mp hA
    have hT2 : (res (1 / (d : ℝ)) x).trace ^ 2 < (B * d) ^ 2 := not_le.mp hC
    have hT : (res (1 / (d : ℝ)) x).trace < B * d :=
      lt_of_pow_lt_pow_left₀ 2 (mul_pos hB hd0).le hT2
    have hS := Sig_le_resolvent ht x ((linearIndependent_iff_det x).mpr hx)
    have hb : Sig x ≤ (K + 1) * B := by
      calc Sig x ≤ (lamMin x + 1 / (d : ℝ)) * (res (1 / (d : ℝ)) x).trace := hS
        _ ≤ (K / d + 1 / d) * (B * d) :=
            mul_le_mul (by linarith) hT.le (trace_res_bounds ht x).1 (by positivity)
        _ = (K + 1) * B := by
            have := hd0.ne'
            rw [← add_div, div_mul_eq_mul_div, div_eq_iff this]
            ring
    exact absurd hxE' (not_lt.mpr hb)
  calc gaussCols d {x | (K + 1) * B < Sig x}
      ≤ gaussCols d ({x | K / d < lamMin x} ∪
        {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2}) :=
        pg_measure_le_of_ae (gaussCols_ae_det_ne_zero d) hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (3 / B ^ 2) :=
        add_le_add (hd₀ d hd2) (pg_trace_tail hd1 hB)
    _ = ENNReal.ofReal ε := by
        rw [hB2, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end

end B301
end

/-! # Module ProbMoments -/
section
/- B3-01 probability half: Parts 7 and 8 and the output statement -/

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
end

/-! # Module Final -/
section
/- B3-01, final assembly: from the probability output to the registry statement. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

open OMA.S_mo_485413_large_power

/-! ## 1. Bounds for `sesq W` from the eigenvalues -/

section Forms

variable {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}

lemma fin_sesq_norm (hW : W.PosDef) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (u v : Fin d → ℂ) :
    ‖sesq W u v‖ ≤ w / 2 * (nsq u + nsq v) := by
  obtain ⟨P, -, hP, hWP⟩ := det_diagonalize hW.isHermitian
  have h1 := det_sesq_conj P (Matrix.diagonal hW.isHermitian.eigenvalues) u v
  rw [← hWP, det_sesq_diagonal] at h1
  have hu := det_nsq_co hP u
  have hv := det_nsq_co hP v
  rw [h1, ← hu, ← hv]
  refine (norm_sum_le _ _).trans ?_
  unfold nsq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hW.eigenvalues_pos i)]
  have ha := norm_nonneg (detCo P u i)
  have hb := norm_nonneg (detCo P v i)
  have h2 := mul_le_mul_of_nonneg_right (hw i) (mul_nonneg ha hb)
  have h3 := mul_nonneg hw0 (sq_nonneg (‖detCo P u i‖ - ‖detCo P v i‖))
  nlinarith only [h2, h3]

lemma fin_sesq_lower (hW : W.PosDef) {l : ℝ}
    (hl : ∀ i, l ≤ hW.isHermitian.eigenvalues i) (y : Fin d → ℂ) :
    l * nsq y ≤ (sesq W y y).re := by
  obtain ⟨P, -, hP, hWP⟩ := det_diagonalize hW.isHermitian
  have h1 := det_sesq_conj P (Matrix.diagonal hW.isHermitian.eigenvalues) y y
  rw [← hWP, det_sesq_diagonal_self] at h1
  have hy := det_nsq_co hP y
  rw [h1, Complex.ofReal_re, ← hy]
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

lemma fin_sesq_real (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    sesq M (fun i => (c i : ℂ)) (fun i => (c i : ℂ)) = ((c ⬝ᵥ (M *ᵥ c) : ℝ) : ℂ) := by
  unfold sesq
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [det_cx_mulVec_ofReal]
  have h : star ((c i : ℝ) : ℂ) = ((c i : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [Pi.star_apply, h]

lemma fin_nsq_real (c : Fin d → ℝ) : nsq (fun i => (c i : ℂ)) = c ⬝ᵥ c := by
  unfold nsq
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

/-! ## 2. The strictly triangular part costs only a logarithm -/

/-- Strictly lower triangular part of `y* W y` over the index window `[a, a + n)`. -/
noncomputable def finTr (W : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℂ) (a n : ℕ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if a ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) ∧ (i : ℕ) < a + n
      then star (y i) * ((W i j : ℂ) * y j) else 0

/-- Restriction of `y` to the window `[a, a + n)`. -/
noncomputable def finRe (y : Fin d → ℂ) (a n : ℕ) : Fin d → ℂ :=
  fun i => if a ≤ (i : ℕ) ∧ (i : ℕ) < a + n then y i else 0

lemma finTr_split (y : Fin d → ℂ) (a n : ℕ) :
    finTr W y a (n + n) = finTr W y a n + finTr W y (a + n) n +
      sesq W (finRe y (a + n) n) (finRe y a n) := by
  rw [det_sesq_eq]
  unfold finTr finRe
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

lemma finRe_nsq (y : Fin d → ℂ) (a n : ℕ) :
    nsq (finRe y a (n + n)) = nsq (finRe y a n) + nsq (finRe y (a + n) n) := by
  unfold nsq finRe
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

lemma finTr_bound (hW : W.PosDef) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (y : Fin d → ℂ) :
    ∀ p a : ℕ, ‖finTr W y a (2 ^ p)‖ ≤ p * (w / 2) * nsq (finRe y a (2 ^ p)) := by
  intro p
  induction p with
  | zero =>
    intro a
    have h : finTr W y a (2 ^ 0) = 0 := by
      unfold finTr
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      rw [pow_zero]
      omega
    rw [h, norm_zero]
    simp
  | succ p ih =>
    intro a
    have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
    rw [h2, finTr_split, finRe_nsq]
    have h3 := fin_sesq_norm hW hw0 hw (finRe y (a + 2 ^ p) (2 ^ p)) (finRe y a (2 ^ p))
    have h4 := ih a
    have h5 := ih (a + 2 ^ p)
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h4 h5) h3).trans (le_of_eq ?_))
    push_cast
    ring

lemma fin_log_bound {d : ℕ} (hd : 0 < d) :
    ((Nat.log 2 d + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log d) := by
  have h1 : (2 : ℝ) ^ Nat.log 2 d ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have h2 : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log d := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : (Nat.log 2 d : ℝ) * (1 / 2) ≤ (Nat.log 2 d : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  push_cast
  linarith

lemma fin_low_split (y : Fin d → ℂ) (n : ℕ) (hn : d ≤ n) :
    sesq (low W) y y =
      finTr W y 0 n + ((∑ i, W i i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← det_sesq_diagonal_self, det_sesq_eq, det_sesq_eq]
  unfold finTr
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi := i.isLt
  rw [det_low_apply]
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i : ℕ) < j := h
    rw [if_neg (not_le.2 h), if_neg (by omega), Matrix.diagonal_apply_ne _ h.ne]
    simp
  · subst h
    rw [if_pos le_rfl, if_neg (by omega), Matrix.diagonal_apply_eq, zero_add]
  · have h' : (j : ℕ) < i := h
    rw [if_pos h.le, if_pos (by omega), Matrix.diagonal_apply_ne _ h.ne']
    simp

/-- `|y* K y| ≤ (1 + log d) w |y|²`. -/
lemma fin_skew_bound (hd : 0 < d) (hW : W.PosDef) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (y : Fin d → ℂ) :
    ‖sesq (skewK W) y y‖ ≤ (1 + Real.log d) * w * nsq y := by
  set p := Nat.log 2 d + 1 with hp
  have hdp : d ≤ 2 ^ p := (Nat.lt_pow_succ_log_self (by norm_num) d).le
  have hT := finTr_bound hW hw0 hw y p 0
  have hre : finRe y 0 (2 ^ p) = y := by
    funext i
    have hi := i.isLt
    unfold finRe
    rw [if_pos (by omega)]
  rw [hre] at hT
  have hK : sesq (skewK W) y y =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (finTr W y 0 (2 ^ p) - star (finTr W y 0 (2 ^ p))) := by
    have hstar : ∀ t : ℝ, star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := fun t => Complex.conj_ofReal t
    unfold skewK
    rw [det_sesq_smul_mat, det_sesq_sub_mat, ← det_sesq_star, fin_low_split y (2 ^ p) hdp,
      star_add, hstar]
    ring
  have hlog := fin_log_bound hd
  rw [← hp] at hlog
  rw [hK, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h1 := norm_sub_le (finTr W y 0 (2 ^ p)) (star (finTr W y 0 (2 ^ p)))
  rw [norm_star] at h1
  have h2 : (p : ℝ) * (w / 2) * nsq y ≤ 2 * (1 + Real.log d) * (w / 2) * nsq y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by linarith)) (det_nsq_nonneg y)
  linarith

end Forms

/-! ## 3. The matrix `W = M / d` of a column family -/

/-- `W = XᵀX / d`. -/
noncomputable def finW {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := (d : ℝ)⁻¹ • gramM x

lemma finW_posDef {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) :
    (finW x).PosDef :=
  (Matrix.posDef_gram_of_linearIndependent hx).smul (inv_pos.mpr (Nat.cast_pos.mpr hd))

/-- Quadratic form of `W`. -/
lemma finW_quad {d : ℕ} (hd : 0 < d) (x : Cols d) (c : Fin d → ℝ) :
    ‖∑ j, c j • x j‖ ^ 2 = d * (c ⬝ᵥ (finW x *ᵥ c)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [pg_norm_comb_sq]
  unfold finW
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hd']

lemma fin_le_lamMax {d : ℕ} (x : Cols d) {c : E d} (hc : ‖c‖ = 1) :
    ‖∑ j, c j • x j‖ ^ 2 ≤ lamMax x := by
  have hcont : Continuous fun c : E d => ‖∑ j, c j • x j‖ ^ 2 := by fun_prop
  exact le_csSup ((isCompact_sphere (0 : E d) 1).image hcont).bddAbove
    ⟨c, mem_sphere_zero_iff_norm.mpr hc, rfl⟩

section Eigen

variable {d : ℕ} {x : Cols d}

/-- Unit eigenvectors of `W`. -/
lemma fin_eigen (hW : (finW x).PosDef) (i : Fin d) :
    ‖hW.isHermitian.eigenvectorBasis i‖ = 1 ∧
      finW x *ᵥ (fun j => hW.isHermitian.eigenvectorBasis i j) =
        hW.isHermitian.eigenvalues i • fun j => hW.isHermitian.eigenvectorBasis i j :=
  ⟨hW.isHermitian.eigenvectorBasis.orthonormal.1 i,
    hW.isHermitian.mulVec_eigenvectorBasis i⟩

lemma fin_dot_eq_inner (a b : E d) : (fun j => a j) ⬝ᵥ (fun j => b j) = ⟪a, b⟫ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma fin_eigen_quad (hd : 0 < d) (hW : (finW x).PosDef) (i : Fin d) :
    ‖∑ j, hW.isHermitian.eigenvectorBasis i j • x j‖ ^ 2 =
      d * hW.isHermitian.eigenvalues i := by
  obtain ⟨h1, h2⟩ := fin_eigen hW i
  have h := finW_quad hd x (fun j => hW.isHermitian.eigenvectorBasis i j)
  rw [h2, dotProduct_smul, smul_eq_mul, fin_dot_eq_inner, real_inner_self_eq_norm_sq, h1] at h
  rw [h]
  ring

lemma fin_eig_le (hd : 0 < d) (hW : (finW x).PosDef) (i : Fin d) :
    hW.isHermitian.eigenvalues i ≤ lamMax x / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hd', mul_comm, ← fin_eigen_quad hd hW i]
  exact fin_le_lamMax x (fin_eigen hW i).1

lemma fin_le_eig (hd : 0 < d) (hW : (finW x).PosDef) (i : Fin d) :
    lamMin x / d ≤ hW.isHermitian.eigenvalues i := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd', mul_comm, ← fin_eigen_quad hd hW i]
  have h := pg_lamMin_le x (hW.isHermitian.eigenvectorBasis i)
  rwa [(fin_eigen hW i).1, one_pow, mul_one] at h

/-- The smallest eigenvalue of `W` is `lamMin / d`. -/
lemma fin_exists_min (hd : 0 < d) (hW : (finW x).PosDef) :
    ∃ i₀, hW.isHermitian.eigenvalues i₀ = lamMin x / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hW.isHermitian.eigenvalues
  refine ⟨i₀, le_antisymm ?_ (fin_le_eig hd hW i₀)⟩
  rw [le_div_iff₀ hd']
  haveI : Nontrivial (E d) := by
    haveI := Fin.pos_iff_nonempty.mp hd
    infer_instance
  refine le_csInf (((NormedSpace.sphere_nonempty (x := (0 : E d))).mpr zero_le_one).image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  have h := fin_sesq_lower hW hi₀ (fun i => ((c i : ℝ) : ℂ))
  rw [fin_sesq_real, Complex.ofReal_re, fin_nsq_real, fin_dot_eq_inner,
    real_inner_self_eq_norm_sq, hc1] at h
  have h2 := finW_quad hd x (fun j => c j)
  change _ ≤ ‖∑ j, c j • x j‖ ^ 2
  rw [h2]
  nlinarith only [h, hd']

/-- `⟨x_k, Σ c_j x_j⟩ = d (W c)_k`. -/
lemma fin_inner_comb (hd : 0 < d) (c : Fin d → ℝ) (k : Fin d) :
    ⟪x k, ∑ j, c j • x j⟫ = d * (finW x *ᵥ c) k := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold finW
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hd', inner_sum]
  exact Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)

/-- `lamMin |u|² ≤ Σ ⟨x_j, u⟩²`: the smallest eigenvalue of `X Xᵀ` is that of `Xᵀ X`. -/
lemma fin_dual_lower (hx : LinearIndependent ℝ x) (u : E d) :
    lamMin x * ‖u‖ ^ 2 ≤ ∑ j, ⟪x j, u⟫ ^ 2 := by
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  have hu : u ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have h1 : ‖u‖ ^ 2 = ∑ j, c j * ⟪x j, u⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← hc]
    rw [sum_inner, hc]
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun j => ⟪x j, u⟫)
  rw [← h1] at h2
  have h3 := pg_lam_quad x c
  rw [← pg_norm_comb_sq, hc] at h3
  have h4 : c ⬝ᵥ c = ∑ j, c j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [h4] at h3
  have h5 : 0 ≤ ∑ j, ⟪x j, u⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 := pg_lamMin_nonneg x
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact h5
  · refine le_of_mul_le_mul_right ?_ h0
    calc lamMin x * ‖u‖ ^ 2 * ‖u‖ ^ 2 = lamMin x * (‖u‖ ^ 2) ^ 2 := by ring
      _ ≤ lamMin x * ((∑ j, c j ^ 2) * ∑ j, ⟪x j, u⟫ ^ 2) := mul_le_mul_of_nonneg_left h2 h6
      _ = (lamMin x * ∑ j, c j ^ 2) * ∑ j, ⟪x j, u⟫ ^ 2 := by ring
      _ ≤ ‖u‖ ^ 2 * ∑ j, ⟪x j, u⟫ ^ 2 := mul_le_mul_of_nonneg_right h3 h5
      _ = _ := mul_comm _ _

/-- The ambient gap condition gives the eigenvalue gap of `W`. -/
lemma fin_gap (hd : 0 < d) (hx : LinearIndependent ℝ x) (hW : (finW x).PosDef) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hg : GapAmb δ x) {i₀ i : Fin d}
    (h₀ : hW.isHermitian.eigenvalues i₀ = lamMin x / d) (hi : i ≠ i₀) :
    lamMin x / d ≤ (1 - δ) * hW.isHermitian.eigenvalues i := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨w, u, hwu⟩ := hg
  set b := hW.isHermitian.eigenvectorBasis with hb
  set ev := hW.isHermitian.eigenvalues with hev
  have hevi : 0 < ev i := hW.eigenvalues_pos i
  have hev0 : 0 < ev i₀ := hW.eigenvalues_pos i₀
  have hle : ev i₀ ≤ ev i := by rw [h₀]; exact fin_le_eig hd hW i
  let z (k : Fin d) : E d := ∑ j, b k j • x j
  obtain ⟨α, β, hne, hort⟩ : ∃ α β : ℝ, 0 < α ^ 2 + β ^ 2 ∧
      α * ⟪(w : E d), z i⟫ + β * ⟪(w : E d), z i₀⟫ = 0 := by
    by_cases h : ⟪(w : E d), z i⟫ = 0
    · exact ⟨1, 0, by norm_num, by rw [h]; ring⟩
    · exact ⟨⟪(w : E d), z i₀⟫, -⟪(w : E d), z i⟫, by
        have h2 : 0 < ⟪(w : E d), z i⟫ ^ 2 := by positivity
        have h3 := sq_nonneg ⟪(w : E d), z i₀⟫
        rw [neg_sq]
        linarith, by ring⟩
  let c : Fin d → ℝ := fun j => α * b i j + β * b i₀ j
  let y : E d := ∑ j, c j • x j
  have hy : y = α • z i + β • z i₀ := by
    simp only [y, z, c, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [add_smul, mul_smul, mul_smul]
  have hwy : ⟪(w : E d), y⟫ = 0 := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact hort
  have hWc : finW x *ᵥ c = fun j => α * (ev i * b i j) + β * (ev i₀ * b i₀ j) := by
    have hc : c = α • (fun j => b i j) + β • (fun j => b i₀ j) := rfl
    rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      (fin_eigen hW i).2, (fin_eigen hW i₀).2]
    rfl
  have h11 : ∑ j, b i j * b i j = 1 := by
    have h := fin_dot_eq_inner (b i) (b i)
    rw [real_inner_self_eq_norm_sq, (fin_eigen hW i).1, one_pow] at h
    exact h
  have h00 : ∑ j, b i₀ j * b i₀ j = 1 := by
    have h := fin_dot_eq_inner (b i₀) (b i₀)
    rw [real_inner_self_eq_norm_sq, (fin_eigen hW i₀).1, one_pow] at h
    exact h
  have h10 : ∑ j, b i j * b i₀ j = 0 := by
    have h := fin_dot_eq_inner (b i) (b i₀)
    rw [b.orthonormal.2 hi] at h
    exact h
  have hcomb (p q r s : ℝ) :
      ∑ j, (p * b i j + q * b i₀ j) * (r * b i j + s * b i₀ j) = p * r + q * s := by
    calc _ = p * r * (∑ j, b i j * b i j) + (p * s + q * r) * (∑ j, b i j * b i₀ j) +
          q * s * ∑ j, b i₀ j * b i₀ j := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h11, h00, h10]; ring
  have hny : ‖y‖ ^ 2 = d * (α ^ 2 * ev i + β ^ 2 * ev i₀) := by
    rw [show ‖y‖ ^ 2 = _ from finW_quad hd x c, hWc]
    congr 1
    calc _ = ∑ j, (α * b i j + β * b i₀ j) * (α * ev i * b i j + β * ev i₀ * b i₀ j) :=
          Finset.sum_congr rfl fun j _ => by simp only [c]; ring
      _ = _ := by rw [hcomb]; ring
  have hqy : ∑ j, ⟪x j, y⟫ ^ 2 = d ^ 2 * (α ^ 2 * ev i ^ 2 + β ^ 2 * ev i₀ ^ 2) := by
    calc _ = ∑ j, (d : ℝ) ^ 2 * ((α * ev i * b i j + β * ev i₀ * b i₀ j) *
            (α * ev i * b i j + β * ev i₀ * b i₀ j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show ⟪x j, y⟫ = _ from fin_inner_comb hd c j, hWc]
          ring
      _ = _ := by rw [← Finset.mul_sum, hcomb]; ring
  have hmain := hwu y
  rw [hwy, zero_smul, sub_zero, hny, hqy] at hmain
  have hu1 : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hq := fin_dual_lower hx (u : E d)
  rw [hu1, one_pow, mul_one] at hq
  set A := α ^ 2 * ev i + β ^ 2 * ev i₀ with hA
  have hApos : 0 < A := by
    rcases (sq_nonneg α).eq_or_lt with ha | ha
    · have hβ : 0 < β ^ 2 := by linarith
      have := mul_pos hβ hev0
      have := mul_nonneg (sq_nonneg α) hevi.le
      linarith
    · have := mul_pos ha hevi
      have := mul_nonneg (sq_nonneg β) hev0.le
      linarith
  have hB : α ^ 2 * ev i ^ 2 + β ^ 2 * ev i₀ ^ 2 ≤ ev i * A := by
    have := mul_nonneg (mul_nonneg (sq_nonneg β) hev0.le) (sub_nonneg.2 hle)
    rw [hA]
    linarith
  have hdA : 0 < (d : ℝ) * A := mul_pos hd' hApos
  have h1δ : 0 ≤ 1 - δ := by linarith
  have hfin : lamMin x * (d * A) ≤ ((1 - δ) * ev i * d) * (d * A) :=
    calc lamMin x * (d * A) ≤ (∑ j, ⟪x j, (u : E d)⟫ ^ 2) * (d * A) :=
          mul_le_mul_of_nonneg_right hq hdA.le
      _ ≤ (1 - δ) * (d ^ 2 * (α ^ 2 * ev i ^ 2 + β ^ 2 * ev i₀ ^ 2)) := hmain
      _ ≤ (1 - δ) * (d ^ 2 * (ev i * A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) h1δ
      _ = _ := by ring
  rw [div_le_iff₀ hd']
  exact le_of_mul_le_mul_right hfin hdA

end Eigen

/-! ## 4. The error term -/

lemma fin_sum3 {d : ℕ} (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ e, ∑ c, ∑ b, f b c e = ∑ b, ∑ c, ∑ e, f b c e := by
  rw [Finset.sum_comm]
  calc _ = ∑ c, ∑ b, ∑ e, f b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma finW_apply {d : ℕ} (x : Cols d) (a b : Fin d) : finW x a b = ⟪x a, x b⟫ / d := by
  rw [div_eq_inv_mul]
  rfl

lemma finW_inv {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) :
    (finW x)⁻¹ = (d : ℝ) • invM x := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply Matrix.inv_eq_right_inv
  unfold finW
  rw [Matrix.smul_mul, Matrix.mul_smul, pg_gram_mul_inv hx, smul_smul, inv_mul_cancel₀ hd',
    one_smul]

lemma fin_skew_apply {d : ℕ} (x : Cols d) (a b : Fin d) :
    skewK (finW x) a b = (2 : ℝ)⁻¹ * (sg a b * Uoff x a b) := by
  have h : skewK (finW x) a b = (2 : ℝ)⁻¹ * (low (finW x) a b - low (finW x) b a) := rfl
  rw [h, det_low_apply, det_low_apply, finW_apply, finW_apply, real_inner_comm (x a) (x b)]
  unfold sg Uoff
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [if_neg (not_le.2 hab), if_pos hab.le, if_neg hab.not_gt, if_pos hab, if_neg hab.ne]
    ring
  · subst hab
    simp
  · rw [if_pos hab.le, if_neg (not_le.2 hab), if_pos hab, if_neg hab.ne']
    ring

lemma fin_eta {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) :
    4 * (lamMin x / d) ^ 2 *
      ((finW x)⁻¹ * skewK (finW x) * (finW x)⁻¹ * (skewK (finW x))ᵀ).trace = etaSq x := by
  unfold etaSq
  rw [finW_inv hd hx]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, fin_skew_apply]
  rw [mul_comm (4 : ℝ), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← fin_sum3]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ## 5. Good columns give the dominant real eigenvalue -/

theorem pencilDom_of_good {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {x : Cols d} (hx : LinearIndependent ℝ x) (hgap : GapAmb δ x)
    (hdiag : ∀ j, |‖x j‖ ^ 2 / d - 1| ≤ (δ / 20) ^ 2) (he : etaSq x ≤ (δ / 20) ^ 2)
    (hk : (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * etaSq x ≤ (δ / 20) ^ 2)
    (hm : (lamMin x / d) * (lamMax x / d) ≤ (δ / 20) ^ 2) : PencilDom (finW x) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hW := finW_posDef hd hx
  obtain ⟨i₀, hi₀⟩ := fin_exists_min hd hW
  set l := lamMin x / d with hl
  set w := lamMax x / d with hw
  set r := (δ / 20) ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r ≤ δ / 800 := by rw [hr]; nlinarith only [hδ, hδ1]
  have hlpos : 0 < l := by rw [← hi₀]; exact hW.eigenvalues_pos i₀
  have hwle : ∀ i, hW.isHermitian.eigenvalues i ≤ w := fin_eig_le hd hW
  have hw0 : 0 ≤ w := (hW.eigenvalues_pos i₀).le.trans (hwle i₀)
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hWii : ∀ i, |finW x i i - 1| ≤ r := fun i => by
    rw [finW_apply, real_inner_self_eq_norm_sq]
    exact hdiag i
  have hlow : ∀ i, 1 - r ≤ finW x i i := fun i => by linarith [(abs_le.1 (hWii i)).1]
  have hnormW : ∀ y, (sesq (finW x) y y).re ≤ w * nsq y := fun y => by
    have h := (Complex.re_le_norm _).trans (fin_sesq_norm hW hw0 hwle y y)
    linarith
  have hmw : 1 - r ≤ w := by
    have h := hnormW (fun i => (((Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Fin d → ℝ) i : ℝ) : ℂ))
    rw [fin_sesq_real, Complex.ofReal_re, fin_nsq_real] at h
    simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Pi.single_eq_same,
      mul_one] at h
    exact (hlow ⟨0, hd⟩).trans h
  have hηsq : etaSq x ≤ √(etaSq x) ^ 2 := by
    rcases le_total 0 (etaSq x) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)
  have hη : √(etaSq x) ≤ δ / 20 := Real.sqrt_le_iff.mpr ⟨by positivity, he⟩
  have hkη : (1 + Real.log d) * w * √(etaSq x) ≤ δ / 20 := by
    have h20 : 0 ≤ δ / 20 := by positivity
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ h20)
    rcases le_total 0 (etaSq x) with h | h
    · rw [mul_pow, mul_pow, Real.sq_sqrt h]
      exact hk
    · rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero]
      simpa using hr0
  have hcrit : CritData (finW x) l δ r √(etaSq x) ((1 + Real.log d) * w) w (1 - r) :=
    { posDef := hW
      δ_pos := hδ
      δ_lt := by linarith
      ρ_nonneg := hr0
      η_nonneg := Real.sqrt_nonneg _
      k_nonneg := mul_nonneg (by linarith) hw0
      m_pos := by linarith
      m_le_w := hmw
      gap := ⟨i₀, hi₀, fun i hi => fin_gap hd hx hW (by linarith) hgap hi₀ hi⟩
      diag_near := hWii
      diag_low := hlow
      normW := hnormW
      normK := fin_skew_bound hd hW hw0 hwle
      normE := normE_of_trace hW hlpos (Real.sqrt_nonneg _)
        ((fin_eta hd hx).le.trans hηsq) }
  refine criterion hcrit (by linarith) ?_
  have hmpos : 0 < 1 - r := by linarith
  have hkη0 : 0 ≤ (1 + Real.log d) * w * √(etaSq x) :=
    mul_nonneg (mul_nonneg (by linarith) hw0) (Real.sqrt_nonneg _)
  have h1 : 2 * ((1 + Real.log d) * w) / (1 - r) * √(etaSq x) ≤ δ / 5 := by
    have h : 2 * ((1 + Real.log d) * w) / (1 - r) * √(etaSq x) =
        2 * ((1 + Real.log d) * w * √(etaSq x)) / (1 - r) := by ring
    rw [h, div_le_iff₀ hmpos]
    nlinarith only [hkη, hr1, hδ, hδ1]
  have h2 : l * w / (1 - r) ≤ 2 * r := by
    rw [div_le_iff₀ hmpos]
    nlinarith only [hm, hr0, hr1, hδ1]
  linarith

/-! ## 6. The registry statement -/

lemma fin_hasDirections {d : ℕ} (e : UnitSphere d) {x : Cols d} (hx : ∀ j, x j ≠ 0) :
    HasDirections (fun i j => x i j) (fun i => ‖x i‖) (fun j => dir e (x j)) := by
  refine ⟨fun i => norm_pos_iff.mpr (hx i), fun i => ?_⟩
  funext j
  have h : ((dir e (x i) : UnitSphere d) : E d) = ‖x i‖⁻¹ • x i := by
    unfold dir
    rw [dif_neg (hx i)]
  change x i j = ‖x i‖ * ((dir e (x i) : UnitSphere d) : E d) j
  rw [h, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hx i))]

lemma fin_wish {d : ℕ} (x : Cols d) : wish (fun i j => x i j) = finW x := by
  ext a b
  have h : wish (fun i j => x i j) a b = (d : ℝ)⁻¹ * ((fun j => x a j) ⬝ᵥ fun j => x b j) := rfl
  rw [h, finW_apply, fin_dot_eq_inner, div_eq_inv_mul]

theorem fin_limsup_le {d : ℕ} (hd : 0 < d) (G : Set (Cols d))
    (hG : ∀ x ∈ G, LinearIndependent ℝ x ∧ PencilDom (finW x)) :
    limsup (fun s => failProb d s) atTop ≤ gaussCols d Gᶜ := by
  haveI : Nontrivial (E d) := by
    haveI := Fin.pos_iff_nonempty.mp hd
    infer_instance
  obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : E d))).mpr zero_le_one
  let e' : UnitSphere d := ⟨e, he⟩
  have hmeas : Measurable fun (x : Cols d) (j : Fin d) => dir e' (x j) :=
    measurable_pi_lambda _ fun j => (measurable_dir e').comp (measurable_pi_apply j)
  have heq : (fun s => failProb d s) = fun s => gaussCols d
      ((fun (x : Cols d) (j : Fin d) => dir e' (x j)) ⁻¹' {v : Fin d → UnitSphere d |
        Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}) := by
    funext s
    exact law_apply e' (measurableSet_fail d s)
  rw [heq]
  refine limsup_measure_le_compl (gaussCols d) _ (fun s => hmeas (measurableSet_fail d s)) G ?_
  intro x hxG
  obtain ⟨hLI, hP⟩ := hG x hxG
  have hdir := fin_hasDirections e' (fun j => hLI.ne_zero j)
  have hdom := domReal_of_pencilDom _ _ _ hdir (by rw [fin_wish]; exact hP)
  filter_upwards [eventually_sq_le_trace _ hdom] with s hs
  exact not_lt.2 hs

/-- The registry statement `OMA.S_mo_485413_large_power.main`, word for word. -/
theorem main_proved :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨ε', hε', hle⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    refine ⟨q, by exact_mod_cast hq0, ?_⟩
    rw [ENNReal.ofReal_coe_nnreal]
    exact hq.le
  obtain ⟨δ, hδ, hδ1, hout⟩ := probability_output ε' hε'
  obtain ⟨d₀, hd₀⟩ := hout ((δ / 20) ^ 2) (by positivity)
  refine ⟨max d₀ 1, fun d hd => ?_⟩
  have hdpos : 0 < d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd)
  refine le_trans ?_ ((hd₀ d ((le_max_left _ _).trans hd)).trans hle)
  exact fin_limsup_le hdpos {x | LinearIndependent ℝ x ∧ GapAmb δ x ∧
        (∀ j, |‖x j‖ ^ 2 / d - 1| ≤ (δ / 20) ^ 2) ∧ etaSq x ≤ (δ / 20) ^ 2 ∧
        (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * etaSq x ≤ (δ / 20) ^ 2 ∧
        (lamMin x / d) * (lamMax x / d) ≤ (δ / 20) ^ 2}
    fun x hx => ⟨hx.1, pencilDom_of_good hdpos hδ hδ1 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
      hx.2.2.2.2.1 hx.2.2.2.2.2⟩

end B301
end

/-! # Module BlockGauss -/
section
/- Gaussian facts for Lemma A: resampling a set of columns, fourth moments, inverse chi-square(5) -/

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301

/-! ### Resampling a set of columns -/

/-- Take the columns in `S` from `y`, the others from `x`. -/
def pw {d : ℕ} (S : Finset (Fin d)) (x y : Cols d) : Cols d :=
  fun j => if j ∈ S then y j else x j

theorem measurable_pw {d : ℕ} (S : Finset (Fin d)) :
    Measurable fun p : Cols d × Cols d => pw S p.1 p.2 := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold pw
  by_cases h : j ∈ S
  · simp only [h, if_true]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [h, if_false]
    exact (measurable_pi_apply j).comp measurable_fst

theorem map_pw {d : ℕ} (S : Finset (Fin d)) :
    ((gaussCols d).prod (gaussCols d)).map (fun p => pw S p.1 p.2) = gaussCols d := by
  unfold gaussCols
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_pw S) (MeasurableSet.univ_pi hs)]
  have h : (fun p : Cols d × Cols d => pw S p.1 p.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi fun j => if j ∈ S then Set.univ else s j) ×ˢ
        (Set.univ.pi fun j => if j ∈ S then s j else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, pw]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩ <;>
        · have := h j
          split_ifs at this ⊢ <;> first | exact this | exact Set.mem_univ _
    · rintro ⟨h1, h2⟩ j
      have a := h1 j
      have b := h2 j
      split_ifs at a b ⊢
      · exact b
      · exact a
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem lintegral_pw {d : ℕ} (S : Finset (Fin d)) {g : Cols d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂gaussCols d = ∫⁻ x, ∫⁻ y, g (pw S x y) ∂gaussCols d ∂gaussCols d := by
  conv_lhs => rw [← map_pw S]
  rw [lintegral_map hg (measurable_pw S)]
  exact lintegral_prod _ (hg.comp (measurable_pw S)).aemeasurable

/-! ### Fourth moment -/

theorem integrable_gamma_pow (n : ℕ) : Integrable (fun z : ℝ => z ^ n) γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [norm_pow]

theorem integral_gamma_four : ∫ z, z ^ 4 ∂γ = 3 := by
  have h := gaussian_ibp (f := fun z : ℝ => z ^ 3) (f' := fun z => 3 * z ^ 2)
    (fun x => by simpa using hasDerivAt_pow 3 x)
    ((integrable_gamma_pow 4).congr (ae_of_all _ fun z => by ring))
    ((integrable_gamma_pow 2).const_mul 3) (integrable_gamma_pow 3)
  have h4 : ∫ z, z ^ 4 ∂γ = ∫ z, z * z ^ 3 ∂γ := by
    congr 1
    funext z
    ring
  rw [h4, h, integral_const_mul, pg_integral_sq, mul_one]

theorem lintegral_inner_four {d : ℕ} {w : E d} (hw : ‖w‖ = 1) :
    ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) * ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d) = 3 := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 4) := by fun_prop
  have h : ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂((stdGaussian (E d)).map fun x => ⟪w, x⟫)
      = ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 4) ∂stdGaussian (E d) :=
    lintegral_map hm (pg_measurable_inner w)
  have e : (fun a : E d => ENNReal.ofReal (⟪w, a⟫ ^ 2) * ENNReal.ofReal (⟪w, a⟫ ^ 2))
      = fun a => ENNReal.ofReal (⟪w, a⟫ ^ 4) := by
    funext a
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← pow_add]
  rw [e, ← h, pg_map_inner_unit hw,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gamma_pow 4)
      (ae_of_all _ fun z => by positivity), integral_gamma_four]
  norm_num

/-! ### The thirty squared projections -/

private theorem lintegral_pair {d : ℕ} {w : Fin 6 → E d} (hw : Orthonormal ℝ w)
    (p q : Fin d × Fin 6) :
    ∫⁻ y, ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2)
      ∂gaussCols d = if p = q then 3 else 1 := by
  have hm : ∀ l : Fin 6, Measurable fun a : E d => ENNReal.ofReal (⟪w l, a⟫ ^ 2) := fun l =>
    ((pg_measurable_inner (w l)).pow_const 2).ennreal_ofReal
  have hev : ∀ j : Fin d, MeasurePreserving (fun y : Cols d => y j) (gaussCols d)
      (stdGaussian (E d)) := fun j => by
    unfold gaussCols
    exact measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j
  by_cases hj : p.1 = q.1
  · rw [← hj]
    have h := (hev p.1).lintegral_comp
      (f := fun a => ENNReal.ofReal (⟪w p.2, a⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, a⟫ ^ 2))
      ((hm p.2).mul (hm q.2))
    rw [h]
    by_cases hl : p.2 = q.2
    · have hpq : p = q := Prod.ext hj hl
      rw [if_pos hpq, ← hl]
      exact lintegral_inner_four (hw.1 _)
    · have hpq : p ≠ q := fun e => hl (congrArg Prod.snd e)
      rw [if_neg hpq]
      have hg : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
      have hpair : Measurable fun a : E d => (⟪w p.2, a⟫, ⟪w q.2, a⟫) :=
        (pg_measurable_inner _).prodMk (pg_measurable_inner _)
      have h2 : ∫⁻ z, ENNReal.ofReal (z.1 ^ 2) * ENNReal.ofReal (z.2 ^ 2)
            ∂((stdGaussian (E d)).map fun a => (⟪w p.2, a⟫, ⟪w q.2, a⟫))
          = ∫⁻ a, ENNReal.ofReal (⟪w p.2, a⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, a⟫ ^ 2)
              ∂stdGaussian (E d) :=
        lintegral_map (by fun_prop) hpair
      rw [← h2, map_pair_stdGaussian _ _ (hw.1 _) (hw.1 _) (hw.2 hl),
        lintegral_prod_mul hg.aemeasurable hg.aemeasurable, pg_lintegral_sq, mul_one]
  · have hpq : p ≠ q := fun e => hj (congrArg Prod.fst e)
    rw [if_neg hpq]
    have hpair : Measurable fun y : Cols d => (y p.1, y q.1) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have h1 : (gaussCols d).map (fun y => (y p.1, y q.1))
        = (stdGaussian (E d)).prod (stdGaussian (E d)) := by
      unfold gaussCols
      exact pl_map_eval_pair (stdGaussian (E d)) hj
    have h2 : ∫⁻ z, ENNReal.ofReal (⟪w p.2, z.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, z.2⟫ ^ 2)
          ∂((gaussCols d).map fun y => (y p.1, y q.1))
        = ∫⁻ y, ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2)
            ∂gaussCols d :=
      lintegral_map (((hm p.2).comp measurable_fst).mul ((hm q.2).comp measurable_snd)) hpair
    rw [← h2, h1, lintegral_prod_mul (hm _).aemeasurable (hm _).aemeasurable,
      pg_lintegral_inner_sq (hw.1 _), pg_lintegral_inner_sq (hw.1 _), mul_one]

/-- `E Γ⁴ = 30 · 32 = 960`. -/
theorem lintegral_Gamma_sq {d : ℕ} {w : Fin 6 → E d} (hw : Orthonormal ℝ w)
    (B : Finset (Fin d)) (hB : B.card = 5) :
    ∫⁻ y, ENNReal.ofReal (∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2) ^ 2 ∂gaussCols d = 960 := by
  set P : Finset (Fin d × Fin 6) := B ×ˢ Finset.univ with hP
  have hm : ∀ p : Fin d × Fin 6, Measurable fun y : Cols d =>
      ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) := fun p =>
    (((pg_measurable_inner (w p.2)).comp (measurable_pi_apply p.1)).pow_const 2).ennreal_ofReal
  have e : ∀ y : Cols d, ENNReal.ofReal (∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2) ^ 2
      = ∑ p ∈ P, ∑ q ∈ P,
          ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2) := by
    intro y
    have h : ∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2 = ∑ p ∈ P, ⟪w p.2, y p.1⟫ ^ 2 := by
      rw [hP, Finset.sum_product]
    rw [h, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), sq, Finset.sum_mul_sum]
  have hm2 : ∀ p q : Fin d × Fin 6, Measurable fun y : Cols d =>
      ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2) :=
    fun p q => (hm p).mul (hm q)
  simp_rw [e]
  rw [lintegral_finsetSum P fun p _ => Finset.measurable_fun_sum _ fun q _ => hm2 p q]
  have h1 : ∀ p ∈ P, ∫⁻ y, ∑ q ∈ P,
      ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2) ∂gaussCols d
      = 32 := by
    intro p hp
    rw [lintegral_finsetSum P fun q _ => hm2 p q]
    simp_rw [lintegral_pair hw p]
    have h2 : ∀ q : Fin d × Fin 6, (if p = q then (3 : ℝ≥0∞) else 1)
        = 1 + (if p = q then 2 else 0) := fun q => by
      split_ifs <;> norm_num
    simp_rw [h2]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp, Finset.sum_const, hP,
      Finset.card_product, hB, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, hP, Finset.card_product, hB, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-! ### `E (chi²₅)⁻² = 1/3` -/

theorem integral_exp_neg_sq_gamma {s : ℝ} (hs : 0 ≤ s) :
    ∫ z, Real.exp (-(s * z ^ 2)) ∂γ = (√(1 + 2 * s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun z => gaussianPDFReal 0 1 z • Real.exp (-(s * z ^ 2)))
      = fun z => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + s) * z ^ 2) := by
    funext z
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have h1 : 0 < 1 + 2 * s := by linarith
  have h2 : Real.pi / (1 / 2 + s) = (2 * Real.pi) / (1 + 2 * s) := by
    rw [div_eq_div_iff (by linarith) h1.ne']
    ring
  have h3 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [e, integral_const_mul, integral_gaussian, h2, Real.sqrt_div (by positivity),
    div_eq_mul_inv, inv_mul_cancel_left₀ h3]

theorem lintegral_s_mul_inv_sqrt :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * (√(1 + 2 * s))⁻¹ ^ 5)
      = ENNReal.ofReal (1 / 3) := by
  set F : ℝ → ℝ := fun s => -(1 / 2) * (√(1 + 2 * s))⁻¹ + 1 / 6 * (√(1 + 2 * s))⁻¹ ^ 3 with hF
  have hder : ∀ s : ℝ, 0 ≤ s → HasDerivAt F (s * (√(1 + 2 * s))⁻¹ ^ 5) s := by
    intro s hs
    have h1 : 0 < 1 + 2 * s := by linarith
    have h2 : 0 < √(1 + 2 * s) := Real.sqrt_pos.mpr h1
    have hsq : √(1 + 2 * s) ^ 2 = 1 + 2 * s := Real.sq_sqrt h1.le
    have hr : HasDerivAt (fun t : ℝ => √(1 + 2 * t)) ((√(1 + 2 * s))⁻¹) s := by
      have h := (((hasDerivAt_id s).const_mul 2).const_add 1).sqrt h1.ne'
      refine h.congr_deriv ?_
      simp only [id, mul_one]
      rw [div_mul_eq_div_div, div_self two_ne_zero, one_div]
    have hi := hr.inv h2.ne'
    have h := (hi.const_mul (-(1 / 2 : ℝ))).add ((hi.pow 3).const_mul (1 / 6 : ℝ))
    refine h.congr_deriv ?_
    have hs' : s = (√(1 + 2 * s) ^ 2 - 1) / 2 := by rw [hsq]; ring
    simp only [Pi.inv_apply]
    generalize √(1 + 2 * s) = r at h2 hs' ⊢
    have hr0 := h2.ne'
    rw [hs']
    push_cast
    field_simp
    ring
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => (√(1 + 2 * s))⁻¹) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.inv_tendsto_atTop (Real.tendsto_sqrt_atTop.comp ?_)
      exact Filter.tendsto_atTop_add_const_left _ 1
        (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)
    have h := (h1.const_mul (-(1 / 2 : ℝ))).add ((h1.pow 3).const_mul (1 / 6 : ℝ))
    have e0 : (0 : ℝ) = -(1 / 2) * 0 + 1 / 6 * 0 ^ 3 := by norm_num
    rw [e0]
    exact h
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * (√(1 + 2 * s))⁻¹ ^ 5 := fun s hs =>
    mul_nonneg (le_of_lt hs) (by positivity)
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (hder 0 le_rfl).continuousAt.continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont
    (fun s hs => hder s (le_of_lt hs)) hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun s hs => hder s (le_of_lt hs)) hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos)), hval]
  congr 1
  norm_num [hF]

theorem lintegral_s_exp {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-(s * t)))
      = (ENNReal.ofReal t)⁻¹ ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := t) two_pos ht
  have e : ∫ s in Set.Ioi (0 : ℝ), s ^ ((2 : ℝ) - 1) * Real.exp (-(t * s))
      = ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s * t)) := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    norm_num [mul_comm]
  have hv : (1 / t) ^ (2 : ℝ) * Real.Gamma 2 = t⁻¹ ^ 2 := by
    rw [Real.Gamma_two, mul_one, Real.rpow_two, one_div]
  rw [e, hv] at h
  have hint : IntegrableOn (fun s => s * Real.exp (-(s * t))) (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun s hs => mul_nonneg (le_of_lt hs) (Real.exp_pos _).le)), h,
    ENNReal.ofReal_pow (inv_nonneg.mpr ht.le), ENNReal.ofReal_inv_of_pos ht]

theorem lintegral_inv_normSq_five :
    ∫⁻ g : E 5, (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ^ 2 ∂stdGaussian (E 5) = ENNReal.ofReal (1 / 3) := by
  have h1 : ∫⁻ g : E 5, (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ^ 2 ∂stdGaussian (E 5)
      = ∫⁻ g : E 5, (∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s * Real.exp (-(s * ‖g‖ ^ 2)))) ∂stdGaussian (E 5) := by
    refine lintegral_congr_ae ?_
    filter_upwards [stdGaussian_ne_zero (d := 5) (by norm_num)] with g hg
    have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    exact (lintegral_s_exp (by positivity)).symm
  have h2 : ∀ s ∈ Set.Ioi (0 : ℝ),
      ∫⁻ g : E 5, ENNReal.ofReal (s * Real.exp (-(s * ‖g‖ ^ 2))) ∂stdGaussian (E 5)
        = ENNReal.ofReal (s * (√(1 + 2 * s))⁻¹ ^ 5) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hint : Integrable (fun g : E 5 => s * Real.exp (-(s * ‖g‖ ^ 2))) (stdGaussian (E 5)) := by
      refine (Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun g => ?_)).const_mul s
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hs0 (sq_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun g => mul_nonneg hs0 (Real.exp_pos _).le), integral_const_mul]
    congr 2
    have hm : Measurable fun x : Fin 5 → ℝ => (WithLp.toLp 2 x : E 5) :=
      WithLp.measurable_toLp 2 (Fin 5 → ℝ)
    rw [← map_pi_eq_stdGaussian,
      integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have e : (fun x : Fin 5 → ℝ => Real.exp (-(s * ‖(WithLp.toLp 2 x : E 5)‖ ^ 2)))
        = fun x => ∏ i, Real.exp (-(s * x i ^ 2)) := by
      funext x
      rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [e, integral_fintype_prod_eq_prod (ι := Fin 5) (μ := fun _ => γ)
      (fun _ z => Real.exp (-(s * z ^ 2))), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, integral_exp_neg_sq_gamma hs0]
  rw [h1, lintegral_lintegral_swap, setLIntegral_congr_fun measurableSet_Ioi h2,
    lintegral_s_mul_inv_sqrt]
  exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable

/-- Five orthonormal projections of a standard Gaussian form a standard Gaussian in `ℝ⁵`. -/
theorem map_proj_five {d : ℕ} {e : Fin 5 → E d} (he : Orthonormal ℝ e) :
    (stdGaussian (E d)).map (fun a => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5))
      = stdGaussian (E 5) := by
  let L : E d →L[ℝ] E 5 :=
    ((EuclideanSpace.equiv (Fin 5) ℝ).symm : (Fin 5 → ℝ) →L[ℝ] E 5).comp
      (ContinuousLinearMap.pi fun k => innerSL ℝ (e k))
  have hL : (fun a => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5)) = L := rfl
  rw [hL]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hin : ∀ a : E d, ⟪L a, t⟫ = ⟪a, ∑ k, t k • e k⟫ := by
    intro a
    rw [PiLp.inner_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_comm (e k) a]
    change ⟪(⟪e k, a⟫ : ℝ), t k⟫ = t k * ⟪e k, a⟫
    rw [RCLike.inner_apply]
    simp
  have h1 : charFun ((stdGaussian (E d)).map L) t
      = charFun (stdGaussian (E d)) (∑ k, t k • e k) := by
    rw [charFun_apply, charFun_apply,
      integral_map L.continuous.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    simp_rw [hin]
  have h2 : ‖∑ k, t k • e k‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  rw [h1, charFun_stdGaussian, charFun_stdGaussian]
  norm_cast
  rw [h2]

theorem lintegral_inv_chi_five {d : ℕ} {e : Fin 5 → E d} (he : Orthonormal ℝ e) :
    ∫⁻ a, (ENNReal.ofReal (∑ k, ⟪e k, a⟫ ^ 2))⁻¹ ^ 2 ∂stdGaussian (E d)
      = ENNReal.ofReal (1 / 3) := by
  have hm : Measurable fun a : E d => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5) :=
    (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp
      (measurable_pi_lambda _ fun k => pg_measurable_inner (e k))
  have hf : Measurable fun g : E 5 => (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ^ 2 := by fun_prop
  rw [← lintegral_inv_normSq_five, ← map_proj_five he, lintegral_map hf hm]
  refine lintegral_congr fun a => ?_
  rw [EuclideanSpace.real_norm_sq_eq]

theorem ae_chi_five_pos {d : ℕ} {e : Fin 5 → E d} (he : Orthonormal ℝ e) :
    ∀ᵐ a ∂stdGaussian (E d), 0 < ∑ k, ⟪e k, a⟫ ^ 2 := by
  have hm : Measurable fun a : E d => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5) :=
    (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp
      (measurable_pi_lambda _ fun k => pg_measurable_inner (e k))
  have h := stdGaussian_ne_zero (d := 5) (by norm_num)
  rw [← map_proj_five he] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with a ha
  have hn := norm_pos_iff.mpr ha
  have := pow_pos hn 2
  rwa [EuclideanSpace.real_norm_sq_eq] at this

end B301Rate
end

/-! # Module BlockMoment -/
section
/- Lemma A: the inverse fourth moment of five regression coefficients -/

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301

/-- `|a_B|²`: the regression coefficient `a_j` of column `i` on column `j` is `-R_ji / R_ii`. -/
noncomputable def blockT {d : ℕ} (B : Finset (Fin d)) (i : Fin d) (x : Cols d) : ℝ :=
  ∑ j ∈ B, (invM x j i / invM x i i) ^ 2

theorem measurable_blockT {d : ℕ} (B : Finset (Fin d)) (i : Fin d) :
    Measurable (blockT B i) :=
  Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_invM_entry j i).div (measurable_invM_entry i i)).pow_const 2

/-- `m` orthonormal vectors orthogonal to a family of at most `d - m` vectors. -/
theorem exists_orthonormal_perp {d m : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d)
    (h : Fintype.card ι + m ≤ d) :
    ∃ w : Fin m → E d, Orthonormal ℝ w ∧ ∀ l j, ⟪v j, w l⟫ = 0 := by
  set K : Submodule ℝ (E d) := Submodule.span ℝ (Set.range v) with hK
  have h1 : finrank ℝ K ≤ Fintype.card ι := finrank_range_le_card v
  have h2 := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have hm : m ≤ finrank ℝ Kᗮ := by omega
  let b := stdOrthonormalBasis ℝ Kᗮ
  refine ⟨fun l => (b (Fin.castLE hm l) : E d), ?_, fun l j => ?_⟩
  · have hb := b.orthonormal.comp (Fin.castLE hm) (Fin.castLE_injective hm)
    exact hb.comp_linearIsometry Kᗮ.subtypeₗᵢ
  · exact (Submodule.mem_orthogonal K _).mp (b (Fin.castLE hm l)).2 _
      (Submodule.subset_span (Set.mem_range_self j))

/-- Bessel in a six-dimensional complement: five orthonormal vectors orthogonal to `v` see no
more of `a` than an orthonormal basis of the complement of `v`. -/
theorem sum_sq_le_of_perp {d : ℕ} {ι : Type*} [Fintype ι] {v : ι → E d}
    (hv : LinearIndependent ℝ v) (hc : Fintype.card ι + 6 = d)
    {w : Fin 6 → E d} (hw : Orthonormal ℝ w) (hwv : ∀ l j, ⟪v j, w l⟫ = 0)
    {e : Fin 5 → E d} (he : Orthonormal ℝ e) (hev : ∀ k j, ⟪v j, e k⟫ = 0) (a : E d) :
    ∑ k, ⟪e k, a⟫ ^ 2 ≤ ∑ l, ⟪w l, a⟫ ^ 2 := by
  set K : Submodule ℝ (E d) := Submodule.span ℝ (Set.range v) with hK
  have hperp : ∀ u : E d, (∀ j, ⟪v j, u⟫ = 0) → u ∈ Kᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact hu j
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c z _ hz => rw [real_inner_smul_left, hz, mul_zero]
  have hdim : finrank ℝ Kᗮ = 6 := by
    have h1 : finrank ℝ K = Fintype.card ι := finrank_span_eq_card hv
    have h2 := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h2
    omega
  have hspan : Submodule.span ℝ (Set.range w) = Kᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact hperp _ (hwv l)
    · rw [finrank_span_eq_card hw.linearIndependent, hdim, Fintype.card_fin]
  set P : E d := ∑ l, ⟪w l, a⟫ • w l with hP
  have hPw : ∀ l, ⟪w l, a - P⟫ = 0 := by
    intro l
    rw [inner_sub_right, hP, hw.inner_right_fintype, sub_self]
  have hrest : ∀ u ∈ Submodule.span ℝ (Set.range w), ⟪u, a - P⟫ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz => obtain ⟨l, rfl⟩ := hz; exact hPw l
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c z _ hz => rw [real_inner_smul_left, hz, mul_zero]
  have heq : ∀ k, ⟪e k, a⟫ = ⟪e k, P⟫ := by
    intro k
    have h := hrest (e k) (by rw [hspan]; exact hperp _ (hev k))
    rw [inner_sub_right, sub_eq_zero] at h
    exact h
  have hnorm : ‖P‖ ^ 2 = ∑ l, ⟪w l, a⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hP, hw.inner_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [sq]
  have hb := he.sum_inner_products_le (s := Finset.univ) P
  simp only [Real.norm_eq_abs, sq_abs] at hb
  simp_rw [heq]
  rw [← hnorm]
  exact hb

/-- The deterministic inequality of Lemma A: `|P_E x_i|² ≤ |a_B|² Γ²`. -/
theorem chi_le_blockT {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (B : Finset (Fin d))
    {i : Fin d} (hiB : i ∉ B) {n : E d} (hn : ‖n‖ = 1) (hnx : ∀ m, m ≠ i → ⟪x m, n⟫ = 0)
    {e : Fin 5 → E d} (hen : ∀ k, ⟪n, e k⟫ = 0)
    (heO : ∀ k m, m ≠ i → m ∉ B → ⟪x m, e k⟫ = 0) :
    ∑ k, ⟪e k, x i⟫ ^ 2 ≤ blockT B i x * ∑ j ∈ B, ∑ k, ⟪e k, x j⟫ ^ 2 := by
  have hD := pg_eq_smul_dual hx i n hnx
  have hc : ⟪x i, n⟫ ≠ 0 := by
    intro h
    rw [h, zero_smul] at hD
    rw [hD, norm_zero] at hn
    exact zero_ne_one hn
  have heD : ∀ k, ⟪e k, pgDual x i⟫ = 0 := by
    intro k
    have h := hen k
    rw [real_inner_comm] at h
    rw [hD, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  have hRii : invM x i i ≠ 0 := by
    intro h
    have h1 := pg_inner_dual hx i i
    have h2 : ‖pgDual x i‖ ^ 2 = invM x i i := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 1 [pgDual]
      rw [sum_inner]
      simp_rw [real_inner_smul_left, pg_inner_dual hx i]
      simp
    rw [h, sq_eq_zero_iff, norm_eq_zero] at h2
    rw [h2, inner_zero_right] at h1
    simp at h1
  have hlin : ∀ k, ⟪e k, x i⟫ = -∑ j ∈ B, invM x j i / invM x i i * ⟪e k, x j⟫ := by
    intro k
    have h := heD k
    rw [pgDual, inner_sum] at h
    simp_rw [real_inner_smul_right] at h
    have hsub : ∑ l, invM x l i * ⟪e k, x l⟫
        = ∑ l ∈ insert i B, invM x l i * ⟪e k, x l⟫ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
      rw [Finset.mem_insert, not_or] at hm
      rw [real_inner_comm, heO k m hm.1 hm.2, mul_zero]
    rw [hsub, Finset.sum_insert hiB] at h
    have h2 : ∑ j ∈ B, invM x j i / invM x i i * ⟪e k, x j⟫
        = (∑ j ∈ B, invM x j i * ⟪e k, x j⟫) / invM x i i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, ← neg_div, eq_div_iff hRii]
    linarith
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hlin k, neg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq B (fun j => invM x j i / invM x i i)
    (fun j => ⟪e k, x j⟫)

theorem ae_linearIndependent_cols (d : ℕ) : ∀ᵐ x ∂gaussCols d, LinearIndependent ℝ x := by
  filter_upwards [gaussCols_ae_det_ne_zero d] with x hx
  exact (linearIndependent_iff_det x).mpr hx

theorem measurableSet_linearIndependent (d : ℕ) :
    MeasurableSet {x : Cols d | LinearIndependent ℝ x} := by
  have h : {x : Cols d | LinearIndependent ℝ x} = {x | (colMat x).det = 0}ᶜ := by
    ext x
    exact linearIndependent_iff_det x
  rw [h]
  exact (isClosed_eq (pl_continuous_det d) continuous_const).measurableSet.compl

/-- **Lemma A, one block.** `E |a_B|⁻⁴ ≤ 320`. -/
theorem block_moment {d : ℕ} (hd : 6 ≤ d) (i : Fin d) (B : Finset (Fin d)) (hiB : i ∉ B)
    (hB : B.card = 5) :
    ∫⁻ x, (ENNReal.ofReal (blockT B i x))⁻¹ ^ 2 ∂gaussCols d ≤ 320 := by
  classical
  set g : Cols d → ℝ≥0∞ := Set.indicator {x | LinearIndependent ℝ x}
    (fun x => (ENNReal.ofReal (blockT B i x))⁻¹ ^ 2) with hg
  have hgm : Measurable g :=
    (((measurable_blockT B i).ennreal_ofReal.inv).pow_const 2).indicator
      (measurableSet_linearIndependent d)
  have h0 : ∫⁻ x, (ENNReal.ofReal (blockT B i x))⁻¹ ^ 2 ∂gaussCols d
      = ∫⁻ x, g x ∂gaussCols d := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_linearIndependent_cols d] with x hx
    rw [hg, Set.indicator_of_mem (show x ∈ {x : Cols d | LinearIndependent ℝ x} from hx)]
  set H : Cols d → ℝ≥0∞ := fun v => ∫⁻ z, g (pw {i} v z) ∂gaussCols d with hH
  have hHm : Measurable H :=
    Measurable.lintegral_prod_right' (f := fun p : Cols d × Cols d => g (pw {i} p.1 p.2))
      (hgm.comp (measurable_pw {i}))
  have h1 : ∫⁻ x, g x ∂gaussCols d = ∫⁻ x, ∫⁻ y, H (pw B x y) ∂gaussCols d ∂gaussCols d :=
    (lintegral_pw {i} hgm).trans (lintegral_pw B hHm)
  rw [h0, h1]
  have hmain : ∀ᵐ x ∂gaussCols d, ∫⁻ y, H (pw B x y) ∂gaussCols d ≤ 320 := by
    filter_upwards [ae_linearIndependent_cols d] with x hx
    set O : Finset (Fin d) := (insert i B)ᶜ with hO
    have hOc : Fintype.card O + 6 = d := by
      have h := Finset.card_compl_add_card (insert i B)
      rw [Finset.card_insert_of_notMem hiB, hB, Fintype.card_fin, ← hO] at h
      rw [Fintype.card_coe]
      exact h
    have hxO : LinearIndependent ℝ (fun j : O => x j) :=
      hx.comp _ Subtype.val_injective
    obtain ⟨w, hw, hwx⟩ := exists_orthonormal_perp (m := 6) (fun j : O => x j) hOc.le
    set Γ : Cols d → ℝ := fun y => ∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2 with hΓ
    have hpt : ∀ y : Cols d, H (pw B x y)
        ≤ ENNReal.ofReal (Γ y) ^ 2 * ENNReal.ofReal (1 / 3) := by
      intro y
      set v := pw B x y with hv
      have hvO : ∀ j : O, v j = x j := by
        intro j
        have hj : (j : Fin d) ∈ (insert i B)ᶜ := j.2
        rw [Finset.mem_compl, Finset.mem_insert, not_or] at hj
        rw [hv]
        exact if_neg hj.2
      obtain ⟨n', hn', hnv⟩ : ∃ n' : E d, ‖n'‖ = 1 ∧ ∀ m, m ≠ i → ⟪v m, n'⟫ = 0 := by
        have hc : Fintype.card {m : Fin d // m ≠ i} + 1 ≤ d := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
          omega
        obtain ⟨n', hn', hnv⟩ :=
          exists_orthonormal_perp (m := 1) (fun m : {m : Fin d // m ≠ i} => v m) hc
        exact ⟨n' 0, hn'.1 0, fun m hm => hnv 0 ⟨m, hm⟩⟩
      obtain ⟨e, he, hev⟩ : ∃ e : Fin 5 → E d, Orthonormal ℝ e ∧
          ∀ k (j : Option O), ⟪j.elim n' (fun j => v j), e k⟫ = 0 := by
        refine exists_orthonormal_perp (fun j : Option O => j.elim n' (fun j => v j)) ?_
        rw [Fintype.card_option]
        omega
      have hen : ∀ k, ⟪n', e k⟫ = 0 := fun k => hev k none
      have heO : ∀ k (j : O), ⟪x j, e k⟫ = 0 := fun k j => by
        rw [← hvO j]
        exact hev k (some j)
      have hbess : ∀ a : E d, ∑ k, ⟪e k, a⟫ ^ 2 ≤ ∑ l, ⟪w l, a⟫ ^ 2 :=
        sum_sq_le_of_perp hxO hOc hw hwx he heO
      have hu : H v = ∫⁻ a, g (Function.update v i a) ∂stdGaussian (E d) := by
        have hev' : MeasurePreserving (fun z : Cols d => z i) (gaussCols d)
            (stdGaussian (E d)) := by
          unfold gaussCols
          exact measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) i
        have hup : ∀ z : Cols d, pw {i} v z = Function.update v i (z i) := by
          intro z
          funext j
          by_cases h : j = i
          · subst h
            simp [pw]
          · simp [pw, h]
        have hm : Measurable fun a : E d => g (Function.update v i a) :=
          hgm.comp (measurable_update v)
        rw [← hev'.lintegral_comp hm]
        exact lintegral_congr fun z => by rw [hup z]
      have hae : ∀ᵐ a ∂stdGaussian (E d), g (Function.update v i a)
          ≤ ENNReal.ofReal (Γ y) ^ 2 * (ENNReal.ofReal (∑ k, ⟪e k, a⟫ ^ 2))⁻¹ ^ 2 := by
        filter_upwards [ae_chi_five_pos he] with a ha
        set u := Function.update v i a with huu
        by_cases hLI : LinearIndependent ℝ u
        swap
        · rw [hg, Set.indicator_of_notMem (show u ∉ {x : Cols d | LinearIndependent ℝ x} from hLI)]
          exact bot_le
        rw [hg, Set.indicator_of_mem (show u ∈ {x : Cols d | LinearIndependent ℝ x} from hLI)]
        have huo : ∀ m, m ≠ i → u m = v m := fun m hm => Function.update_of_ne hm _ _
        have hui : u i = a := Function.update_self _ _ _
        have hle := chi_le_blockT hLI B hiB hn' (fun m hm => by rw [huo m hm]; exact hnv m hm)
          (e := e) hen (fun k m hm hmB => by
            rw [huo m hm]
            have hmO : m ∈ O := by
              rw [hO, Finset.mem_compl, Finset.mem_insert, not_or]
              exact ⟨hm, hmB⟩
            have h := heO k ⟨m, hmO⟩
            rwa [show v m = x m from hvO ⟨m, hmO⟩])
        rw [hui] at hle
        have hGam : ∑ j ∈ B, ∑ k, ⟪e k, u j⟫ ^ 2 ≤ Γ y := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≠ i := fun h => hiB (h ▸ hj)
          have huj : u j = y j := by
            rw [huo j hji, hv]
            exact if_pos hj
          rw [huj]
          exact hbess (y j)
        have hT : 0 ≤ blockT B i u := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hQ : ∑ k, ⟪e k, a⟫ ^ 2 ≤ blockT B i u * Γ y :=
          hle.trans (mul_le_mul_of_nonneg_left hGam hT)
        set Q := ∑ k, ⟪e k, a⟫ ^ 2
        have hTpos : 0 < blockT B i u := by
          refine lt_of_le_of_ne hT fun h => ?_
          rw [← h, zero_mul] at hQ
          exact absurd ha (not_lt.mpr hQ)
        have hΓpos : 0 < Γ y := pos_of_mul_pos_right (ha.trans_le hQ) hT
        have hreal : (blockT B i u)⁻¹ ≤ Γ y * Q⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hTpos ha, one_mul, mul_comm]
          linarith [mul_comm (blockT B i u) (Γ y)]
        have h := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_inv_of_pos hTpos, ENNReal.ofReal_mul hΓpos.le,
          ENNReal.ofReal_inv_of_pos ha] at h
        rw [← mul_pow]
        exact pow_le_pow_left' h 2
      rw [hu]
      refine (lintegral_mono_ae hae).trans_eq ?_
      rw [lintegral_const_mul' _ _ (by simp), lintegral_inv_chi_five he]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Gamma_sq hw B hB]
    rw [show (960 : ℝ≥0∞) = ENNReal.ofReal 960 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      show (320 : ℝ≥0∞) = ENNReal.ofReal 320 by norm_num]
    congr 1
    norm_num
  refine (lintegral_mono_ae hmain).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end B301Rate
end

/-! # Module EtaMoment -/
section
/- Lemmas B, C, D: second moments of `λ R_ii`, `Sig` and `η` -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators


namespace B301Rate

open B301

theorem invM_diag_nonneg {d : ℕ} (x : Cols d) (a : Fin d) : 0 ≤ invM x a a :=
  (Matrix.posSemidef_gram ℝ x).inv.diag_nonneg

theorem invM_diag_pos {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (a : Fin d) :
    0 < invM x a a :=
  (Matrix.posDef_gram_of_linearIndependent hx).inv.diag_pos

/-- **Lemma B**, deterministic part: `λ R_ii ≤ 1 / Σ_k |a_{B_k}|²` for disjoint blocks. -/
theorem lamMin_mul_inv_le {d N : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i : Fin d)
    (B : Fin N → Finset (Fin d)) (hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) B)
    (hpos : 0 < ∑ k, blockT (B k) i x) :
    lamMin x * invM x i i ≤ (∑ k, blockT (B k) i x)⁻¹ := by
  have hR := invM_diag_pos hx i
  set r := invM x i i with hr
  set T := ∑ k, blockT (B k) i x with hT
  have hsum : r ^ 2 * T ≤ ∑ j, invM x j i ^ 2 := by
    have h1 : r ^ 2 * T = ∑ j ∈ Finset.univ.biUnion B, invM x j i ^ 2 := by
      rw [Finset.sum_biUnion hdisj, hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold blockT
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hr, div_pow, mul_div_cancel₀]
      exact (pow_pos hR 2).ne'
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hS : 0 < ∑ j, invM x j i ^ 2 := (mul_pos (pow_pos hR 2) hpos).trans_le hsum
  have h := lamMin_le_inv_col x hx i
  rw [le_div_iff₀ hS, ← hr] at h
  have h2 : lamMin x * (r ^ 2 * T) ≤ r :=
    (mul_le_mul_of_nonneg_left hsum (pg_lamMin_nonneg x)).trans h
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  refine le_of_mul_le_mul_right ?_ hR
  calc lamMin x * r * T * r = lamMin x * (r ^ 2 * T) := by ring
    _ ≤ 1 * r := by rw [one_mul]; exact h2

/-- Convexity of `t ↦ t⁻²` over `N` blocks. -/
theorem inv_sum_sq_le {N : ℕ} (hN : 0 < N) (T : Fin N → ℝ) (hT : ∀ k, 0 < T k) :
    (∑ k, T k)⁻¹ ^ 2 ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ k, (T k)⁻¹ ^ 2 := by
  haveI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS : 0 < ∑ k, T k := Finset.sum_pos (fun k _ => hT k) Finset.univ_nonempty
  have h1 : (N : ℝ) ^ 2 ≤ (∑ k, T k) * ∑ k, (T k)⁻¹ := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset (Fin N))
      (r := fun _ => (1 : ℝ)) (f := T) (g := fun k => (T k)⁻¹)
      (fun k _ => (hT k).le) (fun k _ => (inv_pos.mpr (hT k)).le)
      (fun k _ => by rw [one_pow, mul_inv_cancel₀ (hT k).ne'])
    simpa using h
  have h2 : (∑ k, (T k)⁻¹) ^ 2 ≤ N * ∑ k, (T k)⁻¹ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun k => (T k)⁻¹)
    simpa using h
  have h3 : (∑ k, T k)⁻¹ ≤ (∑ k, (T k)⁻¹) / (N : ℝ) ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hS (pow_pos hN' 2), one_mul, mul_comm]
    exact h1
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hS.le) h3 2).trans ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have e : ((N : ℝ) ^ 3)⁻¹ * (∑ k, (T k)⁻¹ ^ 2) * ((N : ℝ) ^ 2) ^ 2
      = N * ∑ k, (T k)⁻¹ ^ 2 := by
    field_simp
  rw [e]
  exact h2

/-- **Lemmas A and B.** `E (λ R_ii)² ≤ 320 / N²`, `N = ⌊(d-1)/5⌋`. -/
theorem lintegral_lamR_sq {d : ℕ} (hd : 6 ≤ d) (i : Fin d) :
    ∫⁻ x, ENNReal.ofReal ((lamMin x * invM x i i) ^ 2) ∂gaussCols d
      ≤ ENNReal.ofReal (320 / (((d - 1) / 5 : ℕ) : ℝ) ^ 2) := by
  set N := (d - 1) / 5 with hNdef
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard : Fintype.card (Fin N × Fin 5) ≤ Fintype.card {j : Fin d // j ≠ i} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  set B : Fin N → Finset (Fin d) := fun k => Finset.univ.image fun m : Fin 5 => (f (k, m)).1
    with hB
  have hBc : ∀ k, (B k).card = 5 := by
    intro k
    rw [hB]
    simp only
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b h
    exact (Prod.ext_iff.mp (f.injective (Subtype.ext h))).2
  have hiB : ∀ k, i ∉ B k := by
    intro k h
    obtain ⟨m, -, hm⟩ := Finset.mem_image.mp h
    exact (f (k, m)).2 hm
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) B := by
    intro k _ k' _ hk
    refine Finset.disjoint_left.mpr fun j hj hj' => hk ?_
    obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
    obtain ⟨m', -, hm'⟩ := Finset.mem_image.mp hj'
    exact (Prod.ext_iff.mp (f.injective (Subtype.ext (hm.trans hm'.symm)))).1
  have hmom : ∀ k, ∫⁻ x, (ENNReal.ofReal (blockT (B k) i x))⁻¹ ^ 2 ∂gaussCols d ≤ 320 :=
    fun k => block_moment hd i (B k) (hiB k) (hBc k)
  have hmeas : ∀ k, Measurable fun x : Cols d => (ENNReal.ofReal (blockT (B k) i x))⁻¹ ^ 2 :=
    fun k => ((measurable_blockT (B k) i).ennreal_ofReal.inv).pow_const 2
  have hTpos : ∀ᵐ x ∂gaussCols d, ∀ k, 0 < blockT (B k) i x := by
    rw [ae_all_iff]
    intro k
    filter_upwards [ae_lt_top (hmeas k) (ne_top_of_le_ne_top (by simp) (hmom k))] with x hx
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp h)] at hx
    simp at hx
  have hpt : ∀ᵐ x ∂gaussCols d, ENNReal.ofReal ((lamMin x * invM x i i) ^ 2)
      ≤ ENNReal.ofReal (((N : ℝ) ^ 3)⁻¹)
        * ∑ k, (ENNReal.ofReal (blockT (B k) i x))⁻¹ ^ 2 := by
    filter_upwards [ae_linearIndependent_cols d, hTpos] with x hx hT
    haveI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hS : 0 < ∑ k, blockT (B k) i x := Finset.sum_pos (fun k _ => hT k) Finset.univ_nonempty
    have h1 := lamMin_mul_inv_le hx i B hdisj hS
    have h2 : (lamMin x * invM x i i) ^ 2
        ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ k, (blockT (B k) i x)⁻¹ ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg (pg_lamMin_nonneg x) (invM_diag_nonneg x i)) h1 2).trans
        (inv_sum_sq_le hN _ hT)
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr (hT k).le), ENNReal.ofReal_inv_of_pos (hT k)]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun k _ => hmeas k]
  refine (mul_le_mul_right (Finset.sum_le_sum fun k _ => hmom k) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast N, show (320 : ℝ≥0∞) = ENNReal.ofReal 320 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- `λ² Σ_a R_aa²`. -/
noncomputable def lamRsq {d : ℕ} (x : Cols d) : ℝ := ∑ i, (lamMin x * invM x i i) ^ 2

theorem lamRsq_nonneg {d : ℕ} (x : Cols d) : 0 ≤ lamRsq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_lamRsq {d : ℕ} : Measurable (lamRsq : Cols d → ℝ) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((continuous_lamMin d).measurable.mul (measurable_invM_entry i i)).pow_const 2

/-- **Lemma B**, (2). -/
theorem lintegral_lamRsq {d : ℕ} (hd : 1000 ≤ d) :
    ∫⁻ x, ENNReal.ofReal (lamRsq x) ∂gaussCols d ≤ ENNReal.ofReal (8100 / d) := by
  have hd' : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hN : (d : ℝ) - 5 ≤ 5 * (((d - 1) / 5 : ℕ) : ℝ) := by
    have h : d ≤ 5 * ((d - 1) / 5) + 5 := by omega
    have h' : (d : ℝ) ≤ 5 * (((d - 1) / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast h
    linarith
  set N : ℝ := (((d - 1) / 5 : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by linarith
  have hbound : 320 / N ^ 2 ≤ 8100 / (d : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hN0 2) (pow_pos hd0 2)]
    have h1 : ((d : ℝ) - 5) ^ 2 ≤ (5 * N) ^ 2 := pow_le_pow_left₀ (by linarith) hN 2
    nlinarith only [h1, hd']
  have hm : ∀ i : Fin d, Measurable fun x : Cols d =>
      ENNReal.ofReal ((lamMin x * invM x i i) ^ 2) := fun i =>
    (((continuous_lamMin d).measurable.mul (measurable_invM_entry i i)).pow_const 2).ennreal_ofReal
  have e : ∀ x : Cols d, ENNReal.ofReal (lamRsq x)
      = ∑ i, ENNReal.ofReal ((lamMin x * invM x i i) ^ 2) := fun x =>
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp_rw [e]
  rw [lintegral_finsetSum _ fun i _ => hm i]
  refine (Finset.sum_le_sum fun i _ => (lintegral_lamR_sq (by omega) i).trans
    (ENNReal.ofReal_le_ofReal hbound)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul hd0.le]
  congr 1
  field_simp

/-- `E Sig² ≤ 8100`. -/
theorem lintegral_Sig_sq {d : ℕ} (hd : 1000 ≤ d) :
    ∫⁻ x, ENNReal.ofReal (Sig x ^ 2) ∂gaussCols d ≤ 8100 := by
  have hd0 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hpt : ∀ x : Cols d, ENNReal.ofReal (Sig x ^ 2)
      ≤ ENNReal.ofReal d * ENNReal.ofReal (lamRsq x) := by
    intro x
    rw [← ENNReal.ofReal_mul hd0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Sig x = ∑ i, lamMin x * invM x i i := by
      unfold Sig
      rw [Matrix.trace, Finset.mul_sum]
      rfl
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => lamMin x * invM x i i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [e]
    exact h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_lamRsq hd) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hd0.le, show (8100 : ℝ≥0∞) = ENNReal.ofReal 8100 by norm_num]
  congr 1
  field_simp

/-! ### The good set and Lemma D -/

/-- Column norms at most `1.05 d` and `‖W‖ ≤ 36`. -/
def goodG (d : ℕ) : Set (Cols d) :=
  {x | (∀ a, ‖x a‖ ^ 2 ≤ 21 / 20 * d) ∧ lamMax x ≤ 36 * d}

theorem measurableSet_goodG (d : ℕ) : MeasurableSet (goodG d) := by
  unfold goodG
  refine MeasurableSet.inter (s₁ := {x : Cols d | ∀ a, ‖x a‖ ^ 2 ≤ 21 / 20 * d})
    (s₂ := {x : Cols d | lamMax x ≤ 36 * d}) ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le ((measurable_pi_apply a).norm.pow_const 2) measurable_const
  · exact measurableSet_le (continuous_lamMax d).measurable measurable_const

theorem lamMax_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Cols d) :
    lamMax (x ∘ σ) = lamMax x := by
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
  unfold lamMax
  rw [hImage]

theorem goodG_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Cols d) :
    x ∘ σ ∈ goodG d ↔ x ∈ goodG d := by
  unfold goodG
  simp only [Set.mem_ofPred_eq, lamMax_perm, Function.comp_apply]
  refine and_congr_left' ⟨fun h a => ?_, fun h a => h _⟩
  simpa using h (σ.symm a)

theorem norm_comb_le_lamMax {d : ℕ} (x : Cols d) (c : E d) :
    ‖∑ j, c j • x j‖ ^ 2 ≤ lamMax x * ‖c‖ ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    simp
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hmem : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hbdd : BddAbove ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1) := by
    refine (isCompact_sphere (0 : E d) 1).bddAbove_image (Continuous.continuousOn ?_)
    exact (continuous_finsetSum _ fun j _ =>
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).smul continuous_const).norm.pow 2
  have h1 : ‖∑ j, (‖c‖⁻¹ • c) j • x j‖ ^ 2 ≤ lamMax x :=
    le_csSup hbdd (Set.mem_image_of_mem (fun c : E d => ‖∑ j, c j • x j‖ ^ 2) hmem)
  have h2 : ∑ j, (‖c‖⁻¹ • c) j • x j = ‖c‖⁻¹ • ∑ j, c j • x j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [h2, norm_smul, norm_inv, norm_norm, mul_pow] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖c‖)
  rwa [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul] at h3

/-- `(M²)_aa ≤ ‖M‖ M_aa`. -/
theorem sum_inner_sq_le {d : ℕ} (x : Cols d) (u : E d) :
    ∑ j, ⟪x j, u⟫ ^ 2 ≤ lamMax x * ‖u‖ ^ 2 := by
  set c : E d := WithLp.toLp 2 (fun j => ⟪x j, u⟫) with hc
  have hcn : ‖c‖ ^ 2 = ∑ j, ⟪x j, u⟫ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ j, ⟪x j, u⟫ ^ 2 = ⟪∑ j, c j • x j, u⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, sq]
  have h2 := norm_comb_le_lamMax x c
  have h3 : (∑ j, ⟪x j, u⟫ ^ 2) ^ 2 ≤ (lamMax x * ‖u‖ ^ 2) * ∑ j, ⟪x j, u⟫ ^ 2 := by
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (∑ j, c j • x j) u) 2
    rw [sq_abs, ← h1, mul_pow] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_)
    rw [hcn]
    ring
  have h5 : 0 ≤ ∑ j, ⟪x j, u⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : 0 ≤ lamMax x * ‖u‖ ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    refine Real.sSup_nonneg ?_
    rintro _ ⟨c, _, rfl⟩
    exact sq_nonneg _
  rcases h5.eq_or_lt with h0 | h0
  · rw [← h0]
    exact h6
  · exact le_of_mul_le_mul_right (by rwa [sq] at h3) h0

theorem sum_Uoff_sq_le {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : x ∈ goodG d) (a : Fin d) :
    ∑ c, Uoff x a c ^ 2 ≤ 189 / 5 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ∑ c, Uoff x a c ^ 2 ≤ (∑ c, ⟪x c, x a⟫ ^ 2) / (d : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold Uoff
    split_ifs
    · rw [zero_pow two_ne_zero]
      positivity
    · rw [div_pow, real_inner_comm (x c) (x a)]
  refine h1.trans ?_
  rw [div_le_iff₀ (pow_pos hd' 2)]
  refine (sum_inner_sq_le x (x a)).trans ?_
  have h2 := mul_le_mul hx.2 (hx.1 a) (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 36 * d)
  refine h2.trans_eq ?_
  ring

/-- **Lemma D.** -/
theorem lamMin_le_Sig {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x)
    (hG : ∀ a, ‖x a‖ ^ 2 ≤ 21 / 20 * d) : lamMin x ≤ 21 / 20 * Sig x := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ∀ i : Fin d, 1 ≤ 21 / 20 * d * invM x i i := by
    intro i
    have h := pg_inner_dual hx i i
    rw [if_pos rfl] at h
    have h2 : ‖pgDual x i‖ ^ 2 = invM x i i := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 1 [pgDual]
      rw [sum_inner]
      simp_rw [real_inner_smul_left, pg_inner_dual hx i]
      simp
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x i) (pgDual x i)) 2
    rw [h, abs_one, one_pow, mul_pow, h2] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (hG i) (invM_diag_nonneg x i))
  have h4 : (d : ℝ) ≤ 21 / 20 * d * (invM x).trace := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => h1 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at h
    exact h
  have h5 : 1 ≤ 21 / 20 * (invM x).trace := by
    refine le_of_mul_le_mul_left ?_ hd'
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (pg_lamMin_nonneg x)
  unfold Sig
  linarith

/-! ### Row version of the permutation average, and Lemma C -/

theorem etaSq_perm_average_row {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x)
    (hG : x ∈ goodG d) :
    (∑ σ : Equiv.Perm (Fin d), etaSq (x ∘ σ)) / (Nat.factorial d : ℝ)
      ≤ 2667 / 200 * lamRsq x := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [pm_eta_average_eq hd x, pf_contract_weight]
  set R := invM x with hRd
  set U : Matrix (Fin d) (Fin d) ℝ := Uoff x with hUd
  have hR (a : Fin d) : 0 ≤ R a a := invM_diag_nonneg x a
  have hUs (a c : Fin d) : Uoff x a c = Uoff x c a := by
    by_cases h : a = c
    · rw [h]
    · simp [Uoff, h, Ne.symm h, real_inner_comm (x a) (x c)]
  have hA : (∑ a : Fin d, R a a * ((U * R * U : Matrix (Fin d) (Fin d) ℝ) a a)) ≤
      (21 / 20) ^ 2 * ∑ a, R a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hD : ‖x a‖ ^ 2 / d ≤ 21 / 20 := (div_le_iff₀ hd').mpr (hG.1 a)
    calc _ ≤ R a a * ((‖x a‖ ^ 2 / d) ^ 2 * R a a) :=
          mul_le_mul_of_nonneg_left (pf_URU_diag x hx a) (hR a)
      _ = (‖x a‖ ^ 2 / d) ^ 2 * R a a ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hD 2) (sq_nonneg _)
  have hC : (∑ a, ∑ c, R a a * R c c * Uoff x a c ^ 2) ≤ 189 / 5 * ∑ a, R a a ^ 2 := by
    have h1 : (∑ a, ∑ c, R a a * R c c * Uoff x a c ^ 2)
        ≤ ∑ a, ∑ c, (R a a ^ 2 * Uoff x a c ^ 2 / 2 + R c c ^ 2 * Uoff x c a ^ 2 / 2) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
      rw [← hUs a c]
      nlinarith only [mul_nonneg (sq_nonneg (R a a - R c c)) (sq_nonneg (Uoff x a c))]
    have h2 : (∑ a, ∑ c, (R a a ^ 2 * Uoff x a c ^ 2 / 2 + R c c ^ 2 * Uoff x c a ^ 2 / 2))
        = ∑ a, R a a ^ 2 * ∑ c, Uoff x a c ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a c => R c c ^ 2 * Uoff x c a ^ 2 / 2),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    refine h1.trans (h2.le.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_comm (189 / 5 : ℝ)]
    exact mul_le_mul_of_nonneg_left (sum_Uoff_sq_le hd hG a) (sq_nonneg _)
  have hB : 0 ≤ ∑ a : Fin d, ((R * U : Matrix (Fin d) (Fin d) ℝ) a a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ ∑ a, ∑ b, R a b ^ 2 * Uoff x a b ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum :
      2 * (∑ a : Fin d, R a a * ((U * R * U : Matrix (Fin d) (Fin d) ℝ) a a)) -
        2 * (∑ a : Fin d, ((R * U : Matrix (Fin d) (Fin d) ℝ) a a) ^ 2) +
        (∑ a, ∑ c, R a a * R c c * Uoff x a c ^ 2) -
        (∑ a, ∑ b, R a b ^ 2 * Uoff x a b ^ 2) ≤ 8001 / 200 * ∑ a, R a a ^ 2 := by
    linarith only [hA, hB, hC, hE]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ lamMin x ^ 2 / 3)).trans_eq ?_
  have e : lamRsq x = lamMin x ^ 2 * ∑ a, R a a ^ 2 := by
    unfold lamRsq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_pow]
  rw [e]
  ring

theorem measurable_etaSq {d : ℕ} : Measurable (etaSq : Cols d → ℝ) := pm_measurable_etaSq

theorem etaSq_nonneg {d : ℕ} (x : Cols d) : 0 ≤ etaSq x := pm_etaSq_nonneg x

/-- **Lemma C.** `E 1_G η² ≤ 13.335 · 8100 / d`. -/
theorem lintegral_etaSq_good {d : ℕ} (hd : 1000 ≤ d) :
    ∫⁻ x, (goodG d).indicator (fun x => ENNReal.ofReal (etaSq x)) x ∂gaussCols d
      ≤ ENNReal.ofReal (2160270 / 20 / d) := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  set f : Cols d → ℝ≥0∞ := (goodG d).indicator (fun x => ENNReal.ofReal (etaSq x)) with hf
  have hfm : Measurable f :=
    measurable_etaSq.ennreal_ofReal.indicator (measurableSet_goodG d)
  have hfac : (0 : ℝ) < Nat.factorial d := by exact_mod_cast Nat.factorial_pos d
  have hpt : ∀ᵐ x ∂gaussCols d, ∑ σ : Equiv.Perm (Fin d), f (x ∘ σ)
      ≤ (Nat.factorial d : ℝ≥0∞) *
        (ENNReal.ofReal (2667 / 200) * ENNReal.ofReal (lamRsq x)) := by
    filter_upwards [ae_linearIndependent_cols d] with x hx
    by_cases hG : x ∈ goodG d
    · have h1 : ∀ σ : Equiv.Perm (Fin d), f (x ∘ σ) = ENNReal.ofReal (etaSq (x ∘ σ)) :=
        fun σ => by rw [hf, Set.indicator_of_mem ((goodG_perm σ x).mpr hG)]
      simp_rw [h1]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => etaSq_nonneg _,
        ← ENNReal.ofReal_natCast (Nat.factorial d), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := etaSq_perm_average_row hd0 hx hG
      rw [div_le_iff₀ hfac] at h
      linarith only [h]
    · have h1 : ∀ σ : Equiv.Perm (Fin d), f (x ∘ σ) = 0 := fun σ => by
        rw [hf, Set.indicator_of_notMem (fun h => hG ((goodG_perm σ x).mp h))]
      simp [h1]
  have h := (lintegral_perm_average hfm).trans_le (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have h2 := (ENNReal.mul_le_mul_iff_right
    (by exact_mod_cast (Nat.factorial_pos d).ne') (ENNReal.natCast_ne_top _)).mp h
  refine h2.trans ((mul_le_mul_right (lintegral_lamRsq hd) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end B301Rate
end

/-! # Module Good -/
section
/- The criterion with tolerances linear in `δ`, and the norm bound `w ≤ 36` -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301 OMA.S_mo_485413_large_power

theorem pencilDom_of_good_linear {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {x : Cols d} (hx : LinearIndependent ℝ x) (hgap : GapAmb δ x)
    (hdiag : ∀ j, |‖x j‖ ^ 2 / d - 1| ≤ δ / 20) (hw : lamMax x / d ≤ 36)
    (he : √(etaSq x) ≤ δ / (211 * (1 + Real.log d)))
    (hm : lamMin x / d ≤ δ / 739) : PencilDom (finW x) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hW := finW_posDef hd hx
  obtain ⟨i₀, hi₀⟩ := fin_exists_min hd hW
  set l := lamMin x / d with hl
  have hlpos : 0 < l := by rw [← hi₀]; exact hW.eigenvalues_pos i₀
  have hwle : ∀ i, hW.isHermitian.eigenvalues i ≤ 36 := fun i => (fin_eig_le hd hW i).trans hw
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hL : 0 < 1 + Real.log d := by linarith
  have hWii : ∀ i, |finW x i i - 1| ≤ δ / 20 := fun i => by
    rw [finW_apply, real_inner_self_eq_norm_sq]
    exact hdiag i
  have hlow : ∀ i, 1 - δ / 20 ≤ finW x i i := fun i => by linarith [(abs_le.1 (hWii i)).1]
  have hnormW : ∀ y, (sesq (finW x) y y).re ≤ 36 * nsq y := fun y => by
    have h := (Complex.re_le_norm _).trans (fin_sesq_norm hW (by norm_num) hwle y y)
    linarith
  have hηsq : etaSq x ≤ √(etaSq x) ^ 2 := by
    rcases le_total 0 (etaSq x) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)
  have hη0 := Real.sqrt_nonneg (etaSq x)
  have hη : (1 + Real.log d) * √(etaSq x) ≤ δ / 211 := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hL)] at he
    linarith
  have hηs : √(etaSq x) ≤ δ / 211 :=
    (le_mul_of_one_le_left hη0 (by linarith)).trans hη
  have hcrit : CritData (finW x) l δ (δ / 20) √(etaSq x) ((1 + Real.log d) * 36) 36
      (1 - δ / 20) :=
    { posDef := hW
      δ_pos := hδ
      δ_lt := by linarith
      ρ_nonneg := by positivity
      η_nonneg := hη0
      k_nonneg := mul_nonneg hL.le (by norm_num)
      m_pos := by linarith
      m_le_w := by linarith
      gap := ⟨i₀, hi₀, fun i hi => fin_gap hd hx hW (by linarith) hgap hi₀ hi⟩
      diag_near := hWii
      diag_low := hlow
      normW := hnormW
      normK := fin_skew_bound hd hW (by norm_num) hwle
      normE := normE_of_trace hW hlpos hη0 ((fin_eta hd hx).le.trans hηsq) }
  refine criterion hcrit (by linarith) ?_
  have hmpos : 0 < 1 - δ / 20 := by linarith
  have h : 2 * ((1 + Real.log d) * 36) / (1 - δ / 20) * √(etaSq x) + l * 36 / (1 - δ / 20)
      = (72 * ((1 + Real.log d) * √(etaSq x)) + 36 * l) / (1 - δ / 20) := by
    ring
  have h2 : (72 * ((1 + Real.log d) * √(etaSq x)) + 36 * l) / (1 - δ / 20) ≤ 2 / 5 * δ := by
    rw [div_le_iff₀ hmpos]
    have h3 : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 hδ.le
    linarith
  linarith

end B301Rate
end

/-! # Module NormBound -/
section
/- Explicit exponential tail for the largest eigenvalue of the B301 Gaussian matrix, by a sphere net -/

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301

/-- The adjoint `y ↦ (⟪x j, y⟫)ⱼ` of the column matrix. -/
noncomputable def adj {d : ℕ} (x : Cols d) : E d →L[ℝ] E d :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] E d).comp
    (ContinuousLinearMap.pi fun j => innerSL ℝ (x j))

theorem adj_apply {d : ℕ} (x : Cols d) (y : E d) :
    adj x y = WithLp.toLp 2 (fun j => ⟪x j, y⟫) := rfl

/-- For a fixed unit vector the adjoint is a standard Gaussian vector. -/
theorem map_adj {d : ℕ} {y : E d} (hy : ‖y‖ = 1) :
    (gaussCols d).map (fun x => adj x y) = stdGaussian (E d) := by
  have h1 : (stdGaussian (E d)).map (innerSL ℝ y) = γ := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hy]
    norm_num
  have hm : Measurable fun (x : Cols d) (j : Fin d) => innerSL ℝ y (x j) := by fun_prop
  have h2 : (gaussCols d).map (fun x j => innerSL ℝ y (x j)) = Measure.pi fun _ : Fin d => γ := by
    have : ∀ _ : Fin d, SigmaFinite ((stdGaussian (E d)).map (innerSL ℝ y)) := fun _ => by
      rw [h1]; infer_instance
    unfold gaussCols
    rw [Measure.pi_map_pi fun _ => (innerSL ℝ y).measurable.aemeasurable]
    simp only [h1]
  have h3 : (fun x : Cols d => adj x y)
      = WithLp.toLp 2 ∘ fun x j => innerSL ℝ y (x j) := by
    funext x
    simp only [adj_apply, Function.comp_def, innerSL_apply_apply, real_inner_comm]
  rw [h3, ← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hm, h2,
    ← pl_stdGaussian_eq_map]

/-- A `1/2`-net of the unit sphere with at most `5 ^ d` points. -/
theorem exists_net (d : ℕ) : ∃ C : Finset (E d), (∀ c ∈ C, ‖c‖ = 1) ∧ C.card ≤ 5 ^ d ∧
    ∀ u : E d, ‖u‖ = 1 → ∃ c ∈ C, ‖u - c‖ ≤ 1 / 2 := by
  classical
  let P : ℕ → Prop := fun n => ∃ C : Finset (E d), C.card = n ∧ (∀ c ∈ C, ‖c‖ = 1) ∧
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 1 / 2 ≤ ‖a - b‖
  have hbound : ∀ n, P n → n ≤ 5 ^ d := by
    rintro n ⟨C, rfl, h1, h2⟩
    have hinj : Function.Injective fun c : E d => (2 : ℝ) • c :=
      smul_right_injective (E d) two_ne_zero
    have h := Besicovitch.card_le_of_separated (C.image fun c : E d => (2 : ℝ) • c)
      (by
        simp only [Finset.forall_mem_image]
        intro c hc
        rw [norm_smul, h1 c hc]
        norm_num)
      (by
        simp only [Finset.forall_mem_image]
        intro a ha b hb hab
        have := h2 a ha b hb fun h => hab (by rw [h])
        rw [← smul_sub, norm_smul, Real.norm_two]
        linarith)
    rwa [Finset.card_image_of_injective _ hinj, finrank_euclideanSpace_fin] at h
  have h0 : P 0 := ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨C, hcard, h1, h2⟩ : P (Nat.findGreatest P (5 ^ d)) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨C, h1, hcard ▸ Nat.findGreatest_le _, fun u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  have huC : u ∉ C := fun h => by
    have := hcon u h
    norm_num at this
  have hP : P (Nat.findGreatest P (5 ^ d) + 1) := by
    refine ⟨insert u C, by rw [Finset.card_insert_of_notMem huC, hcard], ?_, ?_⟩
    · simpa [hu] using h1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
      · exact absurd rfl hab
      · exact (hcon b hbC).le
      · rw [norm_sub_rev]; exact (hcon a haC).le
      · exact h2 a haC b hbC hab
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ hP) hP

/-- Deterministic step: a bound on the adjoint over the net bounds `lamMax`. -/
theorem lamMax_le_of_net {d : ℕ} (hd : 0 < d) (x : Cols d) {C : Finset (E d)}
    (hC : ∀ u : E d, ‖u‖ = 1 → ∃ c ∈ C, ‖u - c‖ ≤ 1 / 2) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ c ∈ C, ‖adj x c‖ ^ 2 ≤ s / 4) : lamMax x ≤ s := by
  have hr : 0 ≤ √s := Real.sqrt_nonneg s
  have hop : ‖adj x‖ ≤ √s / 2 + ‖adj x‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
    obtain ⟨c, hc, huc⟩ := hC u hu
    have h1 : ‖adj x c‖ ≤ √s / 2 := by
      have h4 : √s ^ 2 = s := Real.sq_sqrt hs
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [h c hc])
    have h2 : ‖adj x (u - c)‖ ≤ ‖adj x‖ / 2 :=
      ((adj x).le_opNorm (u - c)).trans
        ((mul_le_mul_of_nonneg_left huc (norm_nonneg _)).trans_eq (by ring))
    calc ‖adj x u‖ = ‖adj x c + adj x (u - c)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖adj x c‖ + ‖adj x (u - c)‖ := norm_add_le _ _
      _ ≤ √s / 2 + ‖adj x‖ / 2 := add_le_add h1 h2
  have hM : ‖adj x‖ ≤ √s := by linarith
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine csSup_le ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨b, hb, rfl⟩
  have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  change ‖∑ j, b j • x j‖ ^ 2 ≤ s
  set v := ∑ j, b j • x j with hv
  have hinner : ‖v‖ ^ 2 = ⟪b, adj x v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hv]
    rw [sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, adj_apply]
    simp [mul_comm]
  have hle : ‖v‖ ^ 2 ≤ √s * ‖v‖ := by
    rw [hinner]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hb1, one_mul]
    exact ((adj x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hvs : ‖v‖ ≤ √s := by
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]; exact hr
    · exact le_of_mul_le_mul_right (by rwa [sq] at hle) h0
  calc ‖v‖ ^ 2 ≤ √s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvs 2
    _ = s := Real.sq_sqrt hs

/-- Tail at every level `t ≥ 0`. -/
theorem lamMax_tail {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    gaussCols d {x | t * d < lamMax x}
      ≤ ENNReal.ofReal (Real.exp (d * (Real.log 5 + 3 / 8 - t / 16))) := by
  obtain ⟨C, hC1, hCcard, hCnet⟩ := exists_net d
  have hsub : {x : Cols d | t * d < lamMax x}
      ⊆ ⋃ c ∈ C, (fun x => adj x c) ⁻¹' {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    refine not_le.mpr hx (lamMax_le_of_net hd x hCnet (by positivity) fun c hc => ?_)
    linarith [hcon c hc]
  have hone : ∀ c ∈ C, gaussCols d
        ((fun x => adj x c) ⁻¹' {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2})
      ≤ ENNReal.ofReal (Real.exp (d * (3 / 8) - t * d / 16)) := by
    intro c hc
    have hm : Measurable fun x : Cols d => adj x c := by
      simp only [adj_apply]
      fun_prop
    have hS : MeasurableSet {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← Measure.map_apply hm hS, map_adj (hC1 c hc)]
    have h := pl_chernoff d (t := 1 / 4) (by norm_num) (t * d / 16)
    have he : (d : ℝ) * (1 / 4 + 2 * (1 / 4) ^ 2) = d * (3 / 8) := by ring
    rwa [he] at h
  have h5 : ((5 ^ d : ℕ) : ℝ) = Real.exp (d * Real.log 5) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  calc gaussCols d {x | t * d < lamMax x}
      ≤ ∑ c ∈ C, gaussCols d
          ((fun x => adj x c) ⁻¹' {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2}) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ C.card • ENNReal.ofReal (Real.exp (d * (3 / 8) - t * d / 16)) :=
        Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ ((5 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (d * (3 / 8) - t * d / 16)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul' (Nat.cast_le.mpr hCcard) le_rfl
    _ = ENNReal.ofReal (Real.exp (d * (Real.log 5 + 3 / 8 - t / 16))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h5,
          ← Real.exp_add]
        congr 2
        ring

theorem log_five_le : Real.log 5 ≤ 13 / 8 := by
  have h1 : (5 : ℝ) ^ 8 ≤ Real.exp 13 := by
    have h2 : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 13
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    linarith
  have h3 := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow, Real.log_exp] at h3
  push_cast at h3
  linarith

/-- **Lemma 1.** The largest eigenvalue of `W = XᵀX / d` exceeds `36` with probability at most
`exp (-d / 4)`. -/
theorem lamMax_tail_36 {d : ℕ} (hd : 1 ≤ d) :
    gaussCols d {x | 36 < lamMax x / d} ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) / 4)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hset : {x : Cols d | 36 < lamMax x / d} = {x | 36 * d < lamMax x} := by
    ext x
    exact lt_div_iff₀ hd'
  rw [hset]
  refine (lamMax_tail hd (by norm_num)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h : Real.log 5 + 3 / 8 - 36 / 16 ≤ -(1 / 4) := by linarith [log_five_le]
  exact (mul_le_mul_of_nonneg_left h hd'.le).trans_eq (by ring)

/-- Drop-in replacement for `B301.norm_tight`. -/
theorem norm_tight_net : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ d ≥ 1,
    gaussCols d {x | K * d < (lamMax x / d) ^ 3} ≤ ENNReal.ofReal ε := by
  intro ε hε
  set L := max 0 (-Real.log ε) with hL
  have hL0 : 0 ≤ L := le_max_left _ _
  set t := 16 * (2 + L) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨t ^ 3, by positivity, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < d := by linarith
  have hsub : {x : Cols d | t ^ 3 * d < (lamMax x / d) ^ 3} ⊆ {x | t * d < lamMax x} := by
    intro x hx
    have h1 : t ^ 3 < (lamMax x / d) ^ 3 :=
      (le_mul_of_one_le_right (by positivity) hd1).trans_lt hx
    exact (lt_div_iff₀ hd').mp ((Odd.pow_lt_pow (by decide : Odd 3)).mp h1)
  refine (measure_mono hsub).trans ((lamMax_tail hd ht0.le).trans (ENNReal.ofReal_le_ofReal ?_))
  have h : Real.log 5 + 3 / 8 - t / 16 ≤ -L := by rw [ht]; linarith [log_five_le]
  have h2 : (d : ℝ) * (Real.log 5 + 3 / 8 - t / 16) ≤ Real.log ε := by
    have h3 : (d : ℝ) * (Real.log 5 + 3 / 8 - t / 16) ≤ d * -L :=
      mul_le_mul_of_nonneg_left h hd'.le
    have h4 : L ≤ d * L := le_mul_of_one_le_left hL0 hd1
    have h5 : -Real.log ε ≤ L := le_max_right _ _
    linarith
  exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hε)

end B301Rate
end

/-! # Module RateFifth -/
section
/- B3-01 rate theorem C1: `F(d) ≤ 190 (1 + log d)^(2/5) d^(-1/5)` -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301 OMA.S_mo_485413_large_power

theorem failProb_limsup_le_one (d : ℕ) (hd : 1 ≤ d) :
    limsup (fun s : ℕ => failProb d s) atTop ≤ 1 := by
  refine (fin_limsup_le (by omega : 0 < d) ∅ (fun x h => absurd h (Set.notMem_empty x))).trans ?_
  rw [Set.compl_empty, measure_univ]

/-- The rate with the eigenvalue-gap estimate `g` left as a hypothesis (Lemmas A to D, the norm
bound and the criterion). The three theorems of the paper differ only in `g`. -/
theorem failProb_limsup_le_of_gap {d : ℕ} (hd : 1000 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) {g : ℝ} (hg : 0 ≤ g)
    (hgap : gaussCols d {x | ¬ GapAmb δ x} ≤ ENNReal.ofReal g) :
    limsup (fun s : ℕ => failProb d s) atTop ≤
      ENNReal.ofReal (g + 4810000000 * (1 + Real.log d) ^ 2 / (d * δ ^ 2)
        + (2 * d * Real.exp (-(d * δ ^ 2) / 3200) + Real.exp (-(d : ℝ) / 4)
          + 4880000000 / ((d : ℝ) ^ 2 * δ ^ 2))) := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hL : 0 < 1 + Real.log d := by
    have := Real.log_natCast_nonneg d
    linarith
  set t : ℝ := δ / (211 * (1 + Real.log d)) with ht
  have ht0 : 0 < t := div_pos hδ (mul_pos (by norm_num) hL)
  set S : ℝ := d * δ / (15519 / 20) with hS
  have hS0 : 0 < S := div_pos (mul_pos hdr hδ) (by norm_num)
  set G : Set (Cols d) := {x | LinearIndependent ℝ x ∧ GapAmb δ x ∧
    (∀ j, |‖x j‖ ^ 2 / d - 1| ≤ δ / 20) ∧ lamMax x / d ≤ 36 ∧ √(etaSq x) ≤ t ∧
    lamMin x / d ≤ δ / 739} with hGdef
  have h0 := fin_limsup_le hd0 G fun x hx =>
    ⟨hx.1, pencilDom_of_good_linear hd0 hδ hδ1 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
      hx.2.2.2.2.2⟩
  refine h0.trans ?_
  set E₀ : Set (Cols d) := {x | ¬ LinearIndependent ℝ x} with hE0
  set E₁ : Set (Cols d) := {x | ¬ GapAmb δ x} with hE1
  set E₂ : Set (Cols d) := {x | ∃ j, δ / 20 ≤ |‖x j‖ ^ 2 / d - 1|} with hE2
  set E₃ : Set (Cols d) := {x | 36 < lamMax x / d} with hE3
  set E₄ : Set (Cols d) := {x | x ∈ goodG d ∧ t ^ 2 ≤ etaSq x} with hE4
  set E₅ : Set (Cols d) := {x | S ^ 2 ≤ Sig x ^ 2} with hE5
  have hsub : Gᶜ ⊆ E₀ ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))) := by
    intro x hx
    by_contra h
    simp only [Set.mem_union, not_or] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    have c0 : LinearIndependent ℝ x := not_not.mp h0
    have c1 : GapAmb δ x := not_not.mp h1
    have c2 : ∀ j, |‖x j‖ ^ 2 / d - 1| ≤ δ / 20 := fun j =>
      le_of_lt (not_le.mp fun hh => h2 ⟨j, hh⟩)
    have c3 : lamMax x / d ≤ 36 := not_lt.mp h3
    have cG : x ∈ goodG d := by
      refine ⟨fun a => ?_, (div_le_iff₀ hdr).mp c3⟩
      refine (div_le_iff₀ hdr).mp ?_
      have h := (abs_le.mp (c2 a)).2
      linarith
    have c4 : √(etaSq x) ≤ t := by
      refine Real.sqrt_le_iff.mpr ⟨ht0.le, le_of_lt (not_le.mp fun hh => h4 ⟨cG, hh⟩)⟩
    have c5 : lamMin x / d ≤ δ / 739 := by
      have hs : Sig x ^ 2 < S ^ 2 := not_le.mp h5
      have hs' : Sig x < S := lt_of_pow_lt_pow_left₀ 2 hS0.le hs
      have hD := lamMin_le_Sig hd0 c0 cG.1
      rw [div_le_iff₀ hdr]
      rw [hS] at hs'
      linarith
    exact hx ⟨c0, c1, c2, c3, c4, c5⟩
  have p0 : gaussCols d E₀ = 0 := ae_iff.mp (ae_linearIndependent_cols d)
  have p2 : gaussCols d E₂ ≤ ENNReal.ofReal (2 * d * Real.exp (-(d * δ ^ 2) / 3200)) := by
    refine (diag_union hd0 (u := δ / 20) (by positivity) (by linarith)).trans_eq ?_
    congr 3
    ring
  have p3 : gaussCols d E₃ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) / 4)) :=
    lamMax_tail_36 (by omega)
  have p4 : gaussCols d E₄ ≤ ENNReal.ofReal (4810000000 * (1 + Real.log d) ^ 2 / (d * δ ^ 2)) := by
    set f : Cols d → ℝ≥0∞ := (goodG d).indicator (fun x => ENNReal.ofReal (etaSq x)) with hf
    have hfm : Measurable f :=
      measurable_etaSq.ennreal_ofReal.indicator (measurableSet_goodG d)
    have hsub4 : E₄ ⊆ {x | ENNReal.ofReal (t ^ 2) ≤ f x} := by
      intro x hx
      show ENNReal.ofReal (t ^ 2) ≤ f x
      rw [hf, Set.indicator_of_mem hx.1]
      exact ENNReal.ofReal_le_ofReal hx.2
    refine (measure_mono hsub4).trans ((meas_ge_le_lintegral_div hfm.aemeasurable
      (ENNReal.ofReal_pos.mpr (pow_pos ht0 2)).ne' ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right (lintegral_etaSq_good hd) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (pow_pos ht0 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 2160270 / 20 / (d : ℝ) / t ^ 2
        = (2160270 / 20 * 44521) * (1 + Real.log d) ^ 2 / (d * δ ^ 2) := by
      rw [ht]
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have p5 : gaussCols d E₅ ≤ ENNReal.ofReal (4880000000 / ((d : ℝ) ^ 2 * δ ^ 2)) := by
    have hm : Measurable fun x : Cols d => ENNReal.ofReal (Sig x ^ 2) := by
      have h : Measurable (Sig : Cols d → ℝ) := by
        unfold Sig
        exact (continuous_lamMin d).measurable.mul
          (Finset.measurable_fun_sum _ fun i _ => measurable_invM_entry i i)
      exact (h.pow_const 2).ennreal_ofReal
    have hsub5 : E₅ ⊆ {x | ENNReal.ofReal (S ^ 2) ≤ ENNReal.ofReal (Sig x ^ 2)} :=
      fun x hx => ENNReal.ofReal_le_ofReal hx
    refine (measure_mono hsub5).trans ((meas_ge_le_lintegral_div hm.aemeasurable
      (ENNReal.ofReal_pos.mpr (pow_pos hS0 2)).ne' ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right (lintegral_Sig_sq hd) _).trans ?_
    rw [show (8100 : ℝ≥0∞) = ENNReal.ofReal 8100 by norm_num,
      ← ENNReal.ofReal_div_of_pos (pow_pos hS0 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 8100 / S ^ 2 = (8100 * (15519 / 20) ^ 2) / ((d : ℝ) ^ 2 * δ ^ 2) := by
      rw [hS]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hunion : gaussCols d Gᶜ ≤ gaussCols d E₀ + (gaussCols d E₁ + (gaussCols d E₂ +
      (gaussCols d E₃ + (gaussCols d E₄ + gaussCols d E₅)))) := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    exact measure_union_le _ _
  refine hunion.trans ?_
  rw [p0, zero_add]
  refine (add_le_add hgap (add_le_add p2 (add_le_add p3 (add_le_add p4 p5)))).trans_eq ?_
  have n2 : 0 ≤ 2 * d * Real.exp (-(d * δ ^ 2) / 3200) := by positivity
  have n3 : 0 ≤ Real.exp (-(d : ℝ) / 4) := (Real.exp_pos _).le
  have n4 : 0 ≤ 4810000000 * (1 + Real.log d) ^ 2 / (d * δ ^ 2) := by positivity
  have n5 : 0 ≤ 4880000000 / ((d : ℝ) ^ 2 * δ ^ 2) := by positivity
  rw [← ENNReal.ofReal_add n4 n5, ← ENNReal.ofReal_add n3 (add_nonneg n4 n5),
    ← ENNReal.ofReal_add n2 (add_nonneg n3 (add_nonneg n4 n5)),
    ← ENNReal.ofReal_add hg (add_nonneg n2 (add_nonneg n3 (add_nonneg n4 n5)))]
  congr 1
  ring

/-- The arithmetic of C1, in the variables `a = d^(1/5)` and `b = (1 + log d)^(1/5)`. -/
theorem arith_fifth {a b δ : ℝ} (hb : 1 ≤ b) (hab : 190 * b ^ 2 < a)
    (hδ : δ = (532 / 5 * b ^ 2 / a) ^ 2) :
    √(2 * δ) + 4810000000 * (b ^ 5) ^ 2 / (a ^ 5 * δ ^ 2)
      + (2 * a ^ 5 * Real.exp (-(a ^ 5 * δ ^ 2) / 3200) + Real.exp (-(a ^ 5) / 4)
        + 4880000000 / ((a ^ 5) ^ 2 * δ ^ 2)) ≤ 190 * b ^ 2 / a := by
  have hb0 : 0 < b := by linarith
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have ha190 : 190 ≤ a := by linarith
  have ha : 0 < a := by linarith
  have h1 : √(2 * δ) ≤ 7524 / 50 * b ^ 2 / a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hδ]
    have e : (7524 / 50 * b ^ 2 / a) ^ 2 = (7524 / 50) ^ 2 * (b ^ 2 / a) ^ 2 := by ring
    have e' : 2 * (532 / 5 * b ^ 2 / a) ^ 2 = 2 * (532 / 5) ^ 2 * (b ^ 2 / a) ^ 2 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h2 : 4810000000 * (b ^ 5) ^ 2 / (a ^ 5 * δ ^ 2) ≤ 3754 / 100 * b ^ 2 / a := by
    have e : 4810000000 * (b ^ 5) ^ 2 / (a ^ 5 * δ ^ 2)
        = 4810000000 / (532 / 5) ^ 4 * (b ^ 2 / a) := by
      rw [hδ]
      field_simp
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h3 : 2 * a ^ 5 * Real.exp (-(a ^ 5 * δ ^ 2) / 3200) ≤ 1 / 10 / a := by
    have hX : 40000 * a ≤ a ^ 5 * δ ^ 2 / 3200 := by
      have e : a ^ 5 * δ ^ 2 = (532 / 5) ^ 4 * b ^ 8 * a := by
        rw [hδ]
        field_simp
      have hb8 : 1 ≤ b ^ 8 := one_le_pow₀ hb
      have h : (532 / 5 : ℝ) ^ 4 * 1 * a ≤ (532 / 5) ^ 4 * b ^ 8 * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb8 (by positivity)) ha.le
      rw [e]
      linarith
    have hexp : 20 * a ^ 6 ≤ Real.exp (40000 * a) := by
      refine le_trans ?_ (Real.pow_div_factorial_le_exp (40000 * a) (by positivity) 6)
      rw [mul_pow, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_num [Nat.factorial]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
    have h := hexp.trans (Real.exp_le_exp.mpr hX)
    have e : 2 * a ^ 5 * a = 1 / 10 * (20 * a ^ 6) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have h4 : Real.exp (-(a ^ 5) / 4) ≤ 1 / 10 / a := by
    have hexp : 10 * a ≤ Real.exp (a ^ 5 / 4) := by
      refine le_trans ?_ (Real.pow_div_factorial_le_exp (a ^ 5 / 4) (by positivity) 2)
      have h9 : (190 : ℝ) ^ 9 ≤ a ^ 9 := pow_le_pow_left₀ (by norm_num) ha190 9
      have e : (a ^ 5 / 4) ^ 2 / (Nat.factorial 2 : ℝ) = a ^ 9 * a / 32 := by
        norm_num [Nat.factorial]
        ring
      rw [e]
      have h := mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (320 : ℝ) ≤ 190 ^ 9) h9) ha.le
      linarith
    rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) ha]
    linarith
  have h5 : 4880000000 / ((a ^ 5) ^ 2 * δ ^ 2) ≤ 1 / 10 / a := by
    have e : (a ^ 5) ^ 2 * δ ^ 2 = (532 / 5) ^ 4 * b ^ 8 * a ^ 6 := by
      rw [hδ]
      field_simp
    have hb8 : 1 ≤ b ^ 8 := one_le_pow₀ hb
    have ha5 : (190 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha190 5
    rw [e, div_le_div_iff₀ (by positivity) ha]
    have h6 : (190 : ℝ) ^ 5 * a ≤ a ^ 6 := by
      rw [pow_succ a 5]
      exact mul_le_mul_of_nonneg_right ha5 ha.le
    have h7 : (532 / 5 : ℝ) ^ 4 * 1 * a ^ 6 ≤ (532 / 5) ^ 4 * b ^ 8 * a ^ 6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb8 (by positivity)) (by positivity)
    nlinarith only [h6, h7, ha]
  have hfin : 7524 / 50 * b ^ 2 / a + 3754 / 100 * b ^ 2 / a
      + (1 / 10 / a + 1 / 10 / a + 1 / 10 / a) ≤ 190 * b ^ 2 / a := by
    have e : 7524 / 50 * b ^ 2 / a + 3754 / 100 * b ^ 2 / a + (1 / 10 / a + 1 / 10 / a + 1 / 10 / a)
        = (18802 / 100 * b ^ 2 + 3 / 10) / a := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  linarith

/-- **Theorem C1.** -/
theorem failProb_limsup_rate_fifth (d : ℕ) (hd : 1 ≤ d) :
    limsup (fun s : ℕ => failProb d s) atTop ≤
      ENNReal.ofReal (190 * (1 + Real.log d) ^ (2/5 : ℝ) * (d : ℝ) ^ (-(1/5) : ℝ)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hL : 0 ≤ 1 + Real.log d := by linarith
  set a : ℝ := (d : ℝ) ^ (1/5 : ℝ) with ha
  set b : ℝ := (1 + Real.log d) ^ (1/5 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hdr _
  have hb1 : 1 ≤ b := Real.one_le_rpow (by linarith) (by norm_num)
  have ha5 : a ^ 5 = d := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
    norm_num
  have hb5 : b ^ 5 = 1 + Real.log d := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have hrhs : 190 * (1 + Real.log d) ^ (2/5 : ℝ) * (d : ℝ) ^ (-(1/5) : ℝ)
      = 190 * b ^ 2 / a := by
    have h1 : (1 + Real.log d) ^ (2/5 : ℝ) = b ^ 2 := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hL]
      norm_num
    rw [h1, Real.rpow_neg hdr.le, ← ha, div_eq_mul_inv]
  rw [hrhs]
  rcases le_or_gt 1 (190 * b ^ 2 / a) with h | h
  · refine (failProb_limsup_le_one d hd).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h
  have hab : 190 * b ^ 2 < a := by rwa [div_lt_one ha0] at h
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have ha190 : 190 ≤ a := by linarith
  have hd1000 : 1000 ≤ d := by
    have h5 : (190 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha190 5
    rw [ha5] at h5
    have : (1000 : ℝ) ≤ d := le_trans (by norm_num) h5
    exact_mod_cast this
  set δ : ℝ := (532 / 5 * b ^ 2 / a) ^ 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < b := by linarith
    positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : 532 / 5 * b ^ 2 / a ≤ 14 / 25 := by
      rw [div_le_iff₀ ha0]
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hδ]
    exact h2.trans (by norm_num)
  refine (failProb_limsup_le_of_gap hd1000 hδ0 hδ1 (Real.sqrt_nonneg _)
    (gap_bound (by omega) hδ0 hδ1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h' := arith_fifth hb1 hab hδ
  rw [ha5, hb5] at h'
  exact h'

end B301Rate
end

/-! # Module GapSetup -/
section
/- Gap estimates, set-up: the gap event of a linear map, its spectral form, the one-column
removal in coordinates, and Lemma E (G1), (G2). Deterministic. -/

open Module
open scoped RealInnerProductSpace BigOperators

namespace B301Rate

noncomputable section

/-! ## The gap event of a linear map -/

/-- "`l₁ ≤ (1-δ) l₂`" for `TᵀT`, in variational form. -/
def GapT {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (δ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V) : Prop :=
  ∃ w u : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ‖u‖ = 1 ∧ ∀ y,
    ‖T u‖ ^ 2 * ‖y - ⟪w, y⟫ • w‖ ^ 2 ≤ (1 - δ) * ‖T (y - ⟪w, y⟫ • w)‖ ^ 2

/-- A vector in the plane of two independent vectors, satisfying one linear condition. -/
theorem exists_comb_orth {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : F}
    (hab : LinearIndependent ℝ ![a, b]) (w : F) :
    ∃ s t : ℝ, s • a + t • b ≠ 0 ∧ ⟪w, s • a + t • b⟫ = 0 := by
  have key : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0 := fun s t h =>
    LinearIndependent.pair_iff.mp hab s t h
  have ha : a ≠ 0 := hab.ne_zero 0
  by_cases h : ⟪w, a⟫ = 0
  · refine ⟨1, 0, ?_, ?_⟩
    · simpa using ha
    · simpa using h
  · refine ⟨⟪w, b⟫, -⟪w, a⟫, fun h0 => ?_, ?_⟩
    · exact h (neg_eq_zero.mp (key _ _ h0).2)
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring

/-! ### Spectral data -/

/-- An orthonormal basis of coefficient space in which `‖T c‖²` is diagonal. -/
structure Spec {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V) where
  v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  m : Fin n → ℝ
  inner_eq : ∀ i c, ⟪T (v i), T c⟫ = m i * ⟪v i, c⟫

namespace Spec

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V} (S : Spec T)

theorem li_pair {i j : Fin n} (h : i ≠ j) : LinearIndependent ℝ ![S.v i, S.v j] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := congrArg (fun z => ⟪S.v i, z⟫) hst
  have h2 := congrArg (fun z => ⟪S.v j, z⟫) hst
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq, S.v.norm_eq_one, S.v.inner_eq_zero h,
    S.v.inner_eq_zero h.symm, one_pow, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

include S in
theorem m_eq (i : Fin n) : S.m i = ‖T (S.v i)‖ ^ 2 := by
  have h := S.inner_eq i (S.v i)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, S.v.norm_eq_one] at h
  linarith

theorem m_nonneg (i : Fin n) : 0 ≤ S.m i := by
  rw [S.m_eq]; positivity

theorem m_pos (hT : Function.Injective T) (i : Fin n) : 0 < S.m i := by
  rw [S.m_eq]
  have h : T (S.v i) ≠ 0 := fun h => by
    have h0 : S.v i = 0 := hT (by rw [h, map_zero])
    have := S.v.norm_eq_one i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := norm_pos_iff.mpr h
  positivity

theorem norm_sq (c : EuclideanSpace ℝ (Fin n)) :
    ‖T c‖ ^ 2 = ∑ i, S.m i * ⟪S.v i, c⟫ ^ 2 := by
  have hc : T c = ∑ i, ⟪S.v i, c⟫ • T (S.v i) := by
    conv_lhs => rw [← S.v.sum_repr' c]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [hc]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, S.inner_eq]
  ring

theorem norm_sq_coeff (c : EuclideanSpace ℝ (Fin n)) : ‖c‖ ^ 2 = ∑ i, ⟪S.v i, c⟫ ^ 2 :=
  (S.v.sum_sq_inner_right c).symm

/-- Upper bound on a set where only eigenvalues at most `ν` occur. -/
theorem norm_sq_le_of {c : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (h : ∀ i, ⟪S.v i, c⟫ ≠ 0 → S.m i ≤ ν) : ‖T c‖ ^ 2 ≤ ν * ‖c‖ ^ 2 := by
  rw [S.norm_sq, S.norm_sq_coeff, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ⟪S.v i, c⟫ = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem le_norm_sq_of {c : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (h : ∀ i, ⟪S.v i, c⟫ ≠ 0 → ν ≤ S.m i) : ν * ‖c‖ ^ 2 ≤ ‖T c‖ ^ 2 := by
  rw [S.norm_sq, S.norm_sq_coeff, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ⟪S.v i, c⟫ = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- The gap event in terms of the eigenvalues, relative to a smallest one. -/
theorem gapT_iff {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) {i₁ : Fin n} (h₁ : ∀ j, S.m i₁ ≤ S.m j) :
    GapT δ T ↔ ∀ j, j ≠ i₁ → S.m i₁ ≤ (1 - δ) * S.m j := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  constructor
  · rintro ⟨w, u, hw, hu, h⟩ j hj
    have hli := S.li_pair hj.symm
    obtain ⟨s, t, hz0, hzw⟩ := exists_comb_orth hli w
    set z := s • S.v i₁ + t • S.v j with hz
    have hPz : z - ⟪w, z⟫ • w = z := by rw [hzw, zero_smul, sub_zero]
    have h1 := h z
    rw [hPz] at h1
    have hzn : 0 < ‖z‖ ^ 2 := by
      have := norm_pos_iff.mpr hz0
      positivity
    have hu1 : S.m i₁ ≤ ‖T u‖ ^ 2 := by
      have := S.le_norm_sq_of (c := u) (ν := S.m i₁) fun i _ => h₁ i
      rwa [hu, one_pow, mul_one] at this
    have hz1 : ‖T z‖ ^ 2 ≤ S.m j * ‖z‖ ^ 2 := by
      refine S.norm_sq_le_of fun i hi => ?_
      by_cases hij : i = j
      · rw [hij]
      by_cases hii : i = i₁
      · rw [hii]; exact h₁ j
      refine absurd ?_ hi
      rw [hz, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        S.v.inner_eq_zero hii, S.v.inner_eq_zero hij, mul_zero, mul_zero, add_zero]
    have h2 : S.m i₁ * ‖z‖ ^ 2 ≤ ((1 - δ) * S.m j) * ‖z‖ ^ 2 :=
      calc S.m i₁ * ‖z‖ ^ 2 ≤ ‖T u‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hu1 hzn.le
        _ ≤ (1 - δ) * ‖T z‖ ^ 2 := h1
        _ ≤ (1 - δ) * (S.m j * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hz1 hpos.le
        _ = ((1 - δ) * S.m j) * ‖z‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 hzn
  · intro h
    refine ⟨S.v i₁, S.v i₁, S.v.norm_eq_one _, S.v.norm_eq_one _, fun y => ?_⟩
    set z := y - ⟪S.v i₁, y⟫ • S.v i₁ with hz
    have hz0 : ⟪S.v i₁, z⟫ = 0 := by
      rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, S.v.norm_eq_one]
      ring
    have h1 : (S.m i₁ / (1 - δ)) * ‖z‖ ^ 2 ≤ ‖T z‖ ^ 2 := by
      refine S.le_norm_sq_of fun i hi => ?_
      have hii : i ≠ i₁ := fun e => hi (e ▸ hz0)
      rw [div_le_iff₀ hpos, mul_comm]
      exact h i hii
    rw [← S.m_eq]
    calc S.m i₁ * ‖z‖ ^ 2 = (1 - δ) * ((S.m i₁ / (1 - δ)) * ‖z‖ ^ 2) := by
          field_simp
      _ ≤ (1 - δ) * ‖T z‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hpos.le

include S in
/-- The smallest eigenvalue is below the Rayleigh quotient, strictly when the quotient is. -/
theorem lt_of_quad_lt {i₁ : Fin n} (h₁ : ∀ j, S.m i₁ ≤ S.m j) {c : EuclideanSpace ℝ (Fin n)}
    {ν : ℝ} (h : ‖T c‖ ^ 2 < ν * ‖c‖ ^ 2) : S.m i₁ < ν := by
  have h2 := S.le_norm_sq_of (c := c) (ν := S.m i₁) fun i _ => h₁ i
  exact lt_of_mul_lt_mul_right (h2.trans_lt h) (sq_nonneg _)

/-- Any plane contains a vector with no component along a chosen eigenvector. -/
theorem exists_quad_ge {i₁ j : Fin n} (h₂ : ∀ i, i ≠ i₁ → S.m j ≤ S.m i)
    {a b : EuclideanSpace ℝ (Fin n)} (hab : LinearIndependent ℝ ![a, b]) :
    ∃ s t : ℝ, s • a + t • b ≠ 0 ∧ S.m j * ‖s • a + t • b‖ ^ 2 ≤ ‖T (s • a + t • b)‖ ^ 2 := by
  obtain ⟨s, t, h0, horth⟩ := exists_comb_orth hab (S.v i₁)
  refine ⟨s, t, h0, S.le_norm_sq_of fun i hi => h₂ i fun e => hi ?_⟩
  rw [e, horth]

end Spec

/-- Every linear map has spectral data. -/
theorem nonempty_spec {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V) : Nonempty (Spec T) := by
  have hA : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨⟨hA.eigenvectorBasis hn, hA.eigenvalues hn, fun i c => ?_⟩⟩
  have h : ⟪(LinearMap.adjoint T ∘ₗ T) (hA.eigenvectorBasis hn i), c⟫
      = hA.eigenvalues hn i * ⟪hA.eigenvectorBasis hn i, c⟫ := by
    rw [hA.apply_eigenvectorBasis, real_inner_smul_left]
    rfl
  rwa [LinearMap.comp_apply, LinearMap.adjoint_inner_left] at h

theorem exists_min_index {k : ℕ} (m : Fin (k + 1) → ℝ) : ∃ i₁, ∀ j, m i₁ ≤ m j := by
  obtain ⟨i, _, h⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  exact ⟨i, fun j => h j (Finset.mem_univ j)⟩

/-! ## One-column removal in coordinates

After an orthogonal change of coefficient basis, adding the column `x` to `Y` gives the form
`r² t² + ∑ (√mᵢ αᵢ + bᵢ t)²`, where `t = c 0` and `αᵢ = c (i+1)`. -/

/-- The secular equation and the facts about the two smallest eigenvalues `μ₁ ≤ μ₂` of the
bordered form. `m` are the eigenvalues of the old columns, `i₁` a smallest one. -/
structure Removal {k : ℕ} (m b : Fin k → ℝ) (r δ : ℝ) (i₁ : Fin k) where
  μ₁ : ℝ
  μ₂ : ℝ
  pos : 0 < μ₁
  lt_m : μ₁ < m i₁
  m_le : m i₁ ≤ μ₂
  gap : (1 - δ) * μ₂ < μ₁
  secular₁ : r ^ 2 / μ₁ - ∑ i, b i ^ 2 / (m i - μ₁) = 1

theorem gap_two {k : ℕ} {m b : Fin k → ℝ} {r δ : ℝ} {i₁ : Fin k} (hm : ∀ i, m i₁ ≤ m i)
    (hδ1 : δ < 1) (R : Removal m b r δ i₁) : b i₁ ^ 2 ≤ r ^ 2 * δ / (1 - δ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1 : 0 < m i₁ - R.μ₁ := sub_pos.mpr R.lt_m
  have hterm : b i₁ ^ 2 / (m i₁ - R.μ₁) ≤ r ^ 2 / R.μ₁ := by
    have hle : b i₁ ^ 2 / (m i₁ - R.μ₁) ≤ ∑ i, b i ^ 2 / (m i - R.μ₁) :=
      Finset.single_le_sum (f := fun i => b i ^ 2 / (m i - R.μ₁))
        (fun i _ => div_nonneg (sq_nonneg _) (by linarith [hm i])) (Finset.mem_univ i₁)
    have := R.secular₁
    linarith
  rw [div_le_div_iff₀ h1 R.pos] at hterm
  have h2 : (m i₁ - R.μ₁) * (1 - δ) ≤ δ * R.μ₁ := by
    have h3 : (m i₁ - R.μ₁) * (1 - δ) ≤ (R.μ₂ - R.μ₁) * (1 - δ) :=
      mul_le_mul_of_nonneg_right (by linarith [R.m_le]) hpos.le
    have h4 := R.gap
    linarith [(by ring : (R.μ₂ - R.μ₁) * (1 - δ) = (1 - δ) * R.μ₂ - R.μ₁ + δ * R.μ₁)]
  rw [le_div_iff₀ hpos]
  refine le_of_mul_le_mul_right ?_ R.pos
  calc b i₁ ^ 2 * (1 - δ) * R.μ₁ = (b i₁ ^ 2 * R.μ₁) * (1 - δ) := by ring
    _ ≤ (r ^ 2 * (m i₁ - R.μ₁)) * (1 - δ) := mul_le_mul_of_nonneg_right hterm hpos.le
    _ = r ^ 2 * ((m i₁ - R.μ₁) * (1 - δ)) := by ring
    _ ≤ r ^ 2 * (δ * R.μ₁) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = r ^ 2 * δ * R.μ₁ := by ring

/-- (G1), the algebra of the paper: `m₂` is a lower bound for the other eigenvalues and `μ₂`
is a second root below `m₂`. -/
theorem gap_one {k : ℕ} {m b : Fin k → ℝ} {r δ : ℝ} {i₁ : Fin k} (R : Removal m b r δ i₁)
    {m₂ : ℝ} (hm₂ : ∀ i, i ≠ i₁ → m₂ ≤ m i) (h12 : m i₁ < m₂)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlt : m i₁ < R.μ₂) (hlt₂ : R.μ₂ < m₂)
    (sec₂ : r ^ 2 / R.μ₂ - ∑ i, b i ^ 2 / (m i - R.μ₂) = 1) :
    b i₁ ^ 2 ≤ r ^ 2 * (m₂ / (m₂ - m i₁)) * δ ^ 2 / (4 * (1 - δ)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = R.μ₁ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = R.μ₂ := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμ ▸ R.pos
  have hμm : μ < m i₁ := hμ ▸ R.lt_m
  have hmν : m i₁ < ν := hν ▸ hlt
  have hνm : ν < m₂ := hν ▸ hlt₂
  have hgap : (1 - δ) * ν < μ := hμ ▸ hν ▸ R.gap
  have sec1 : r ^ 2 / μ - ∑ i, b i ^ 2 / (m i - μ) = 1 := hμ ▸ R.secular₁
  have sec2 : r ^ 2 / ν - ∑ i, b i ^ 2 / (m i - ν) = 1 := hν ▸ sec₂
  have hν0 : 0 < ν := hμ0.trans (hμm.trans hmν)
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨p, hp⟩ : ∃ p, p = m i₁ - μ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ν - m i₁ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  have hD : 0 < m₂ - μ := by linarith
  have hD0 : 0 < m₂ - m i₁ := sub_pos.mpr h12
  -- split off the smallest eigenvalue
  set s := Finset.univ.erase i₁ with hs
  have hsplit : ∀ z : ℝ, ∑ i, b i ^ 2 / (m i - z)
      = b i₁ ^ 2 / (m i₁ - z) + ∑ i ∈ s, b i ^ 2 / (m i - z) := fun z =>
    (Finset.add_sum_erase _ (fun i => b i ^ 2 / (m i - z)) (Finset.mem_univ i₁)).symm
  rw [hsplit] at sec1 sec2
  have hmν' : m i₁ - ν = -q := by rw [hq]; ring
  rw [hmν', div_neg] at sec2
  rw [← hp] at sec1
  set T1 := ∑ i ∈ s, b i ^ 2 / (m i - μ) with hT1
  set T2 := ∑ i ∈ s, b i ^ 2 / (m i - ν) with hT2
  set C := ∑ i ∈ s, b i ^ 2 / ((m i - μ) * (m i - ν)) with hC
  have hmem : ∀ i ∈ s, m₂ ≤ m i := fun i hi => hm₂ i (Finset.mem_erase.mp hi).1
  have hdiff : T2 - T1 = (ν - μ) * C := by
    rw [hT2, hT1, hC, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : m i - μ ≠ 0 := by
      have := hmem i hi
      intro h; linarith
    have h2 : m i - ν ≠ 0 := by
      have := hmem i hi
      intro h; linarith
    field_simp
    ring
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi => by
    have := hmem i hi
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hCle : C ≤ T2 / (m₂ - μ) := by
    rw [hC, hT2, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hmem i hi
    have h2 : 0 < m i - ν := by linarith
    rw [div_div, mul_comm (m i - ν)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hD h2)
      (mul_le_mul_of_nonneg_right (by linarith) h2.le)
  have hT2v : T2 = r ^ 2 / ν - 1 + b i₁ ^ 2 / q := by linarith
  have hsum : p + q = ν - μ := by rw [hp, hq]; ring
  have h5 : b i₁ ^ 2 = p * q * (r ^ 2 / (μ * ν) + C) := by
    have e1 : (ν - μ) * (b i₁ ^ 2 / (p * q) - r ^ 2 / (μ * ν) - C) = 0 := by
      have e2 : (ν - μ) * (b i₁ ^ 2 / (p * q)) = b i₁ ^ 2 / p + b i₁ ^ 2 / q := by
        rw [← hsum]; field_simp; ring
      have e3 : (ν - μ) * (r ^ 2 / (μ * ν)) = r ^ 2 / μ - r ^ 2 / ν := by
        have := hμ0.ne'
        have := hν0.ne'
        field_simp
      rw [mul_sub, mul_sub, e2, e3, ← hdiff]
      linarith
    have hνμ : ν - μ ≠ 0 := by
      have : μ < ν := hμm.trans hmν
      intro h; linarith
    have e4 := (mul_eq_zero.mp e1).resolve_left hνμ
    have e5 : b i₁ ^ 2 / (p * q) = r ^ 2 / (μ * ν) + C := by linarith
    rw [← e5]
    field_simp
  have h6 : b i₁ ^ 2 * (1 - p / (m₂ - μ)) ≤ p * q * (r ^ 2 * m₂ / (μ * ν * (m₂ - μ))) := by
    have h7 : C ≤ (r ^ 2 / ν + b i₁ ^ 2 / q) / (m₂ - μ) :=
      hCle.trans (div_le_div_of_nonneg_right (by linarith) hD.le)
    have h8 : p * q * (r ^ 2 / (μ * ν) + C)
        ≤ p * q * (r ^ 2 / (μ * ν) + (r ^ 2 / ν + b i₁ ^ 2 / q) / (m₂ - μ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp0.le hq0.le)
    have e : p * q * (r ^ 2 / (μ * ν) + (r ^ 2 / ν + b i₁ ^ 2 / q) / (m₂ - μ))
        = p * q * (r ^ 2 * m₂ / (μ * ν * (m₂ - μ))) + b i₁ ^ 2 * (p / (m₂ - μ)) := by
      have := hμ0.ne'
      have := hν0.ne'
      have := hq0.ne'
      have := hD.ne'
      field_simp
      ring
    rw [← h5] at h8
    rw [e] at h8
    rw [mul_sub, mul_one]
    linarith
  have h9 : 1 - p / (m₂ - μ) = (m₂ - m i₁) / (m₂ - μ) := by
    have := hD.ne'
    rw [hp]; field_simp; ring
  have h10 : b i₁ ^ 2 ≤ p * q * r ^ 2 * (m₂ / (m₂ - m i₁)) / (μ * ν) := by
    rw [h9] at h6
    have := hμ0.ne'
    have := hν0.ne'
    have := hD.ne'
    have := hD0.ne'
    have e : p * q * (r ^ 2 * m₂ / (μ * ν * (m₂ - μ)))
        = (p * q * r ^ 2 * (m₂ / (m₂ - m i₁)) / (μ * ν)) * ((m₂ - m i₁) / (m₂ - μ)) := by
      field_simp
    rw [e] at h6
    exact le_of_mul_le_mul_right h6 (div_pos hD0 hD)
  have h11 : p * q / (μ * ν) ≤ δ ^ 2 / (4 * (1 - δ)) := by
    have h12 : 4 * (p * q) ≤ (ν - μ) ^ 2 := by
      rw [← hsum]; nlinarith [sq_nonneg (p - q)]
    have h13 : ν - μ ≤ δ * ν := by linarith
    have h14 : (1 - δ) * ν ≤ μ := hgap.le
    have h15 : 0 ≤ ν - μ := by linarith
    rw [div_le_div_iff₀ (mul_pos hμ0 hν0) (by linarith)]
    have h16 : (ν - μ) ^ 2 ≤ (δ * ν) ^ 2 := pow_le_pow_left₀ h15 h13 2
    calc p * q * (4 * (1 - δ)) = (4 * (p * q)) * (1 - δ) := by ring
      _ ≤ (δ * ν) ^ 2 * (1 - δ) := mul_le_mul_of_nonneg_right (h12.trans h16) hpos.le
      _ = δ ^ 2 * ν * ((1 - δ) * ν) := by ring
      _ ≤ δ ^ 2 * ν * μ := mul_le_mul_of_nonneg_left h14 (mul_nonneg (sq_nonneg _) hν0.le)
      _ = δ ^ 2 * (μ * ν) := by ring
  have hA : 0 ≤ r ^ 2 * (m₂ / (m₂ - m i₁)) := by
    have : 0 < m₂ := lt_trans (hμ0.trans hμm) h12
    exact mul_nonneg (sq_nonneg _) (div_nonneg this.le hD0.le)
  calc b i₁ ^ 2 ≤ p * q * r ^ 2 * (m₂ / (m₂ - m i₁)) / (μ * ν) := h10
    _ = (r ^ 2 * (m₂ / (m₂ - m i₁))) * (p * q / (μ * ν)) := by ring
    _ ≤ (r ^ 2 * (m₂ / (m₂ - m i₁))) * (δ ^ 2 / (4 * (1 - δ))) :=
        mul_le_mul_of_nonneg_left h11 hA
    _ = r ^ 2 * (m₂ / (m₂ - m i₁)) * δ ^ 2 / (4 * (1 - δ)) := by ring

/-! ### The bordered map and its eigenvectors -/

variable {k : ℕ}

/-- The coefficient map of the enlarged column family, in adapted coordinates. -/
def arrowMap (m b : Fin k → ℝ) (r : ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) where
  toFun c := WithLp.toLp 2
    (Fin.cons (r * c 0) fun i => √(m i) * c i.succ + b i * c 0 : Fin (k + 1) → ℝ)
  map_add' x y := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [mul_add]
    · simp; ring
  map_smul' a x := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp; ring
    · simp; ring

theorem arrow_norm_sq (m b : Fin k → ℝ) (r : ℝ) (c : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖arrowMap m b r c‖ ^ 2 = (r * c 0) ^ 2 + ∑ i, (√(m i) * c i.succ + b i * c 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

theorem norm_sq_succ (c : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖c‖ ^ 2 = c 0 ^ 2 + ∑ i : Fin k, c i.succ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

/-- A vector with prescribed first coordinate and tail. -/
def mk (t : ℝ) (α : Fin k → ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons t α : Fin (k + 1) → ℝ)

@[simp] theorem mk_zero (t : ℝ) (α : Fin k → ℝ) : mk t α 0 = t := rfl

@[simp] theorem mk_succ (t : ℝ) (α : Fin k → ℝ) (i : Fin k) : mk t α i.succ = α i := rfl

theorem sum_single_sq (i : Fin k) (a : ℝ) : ∑ j, (Pi.single i a : Fin k → ℝ) j ^ 2 = a ^ 2 := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]; ring
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Old vectors: the form is that of the old columns. -/
theorem arrow_old (m b : Fin k → ℝ) (r : ℝ) (hm : ∀ i, 0 ≤ m i)
    {c : EuclideanSpace ℝ (Fin (k + 1))} (hc : c 0 = 0) :
    ‖arrowMap m b r c‖ ^ 2 = ∑ i, m i * c i.succ ^ 2 := by
  rw [arrow_norm_sq, hc]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hm i)]

/-- The test value at `t e₀ - e_i`. -/
theorem arrow_test (m b : Fin k → ℝ) (r : ℝ) (i : Fin k) (hm : 0 ≤ m i) (t a : ℝ) :
    ‖arrowMap m b r (mk t (Pi.single i a))‖ ^ 2
      = t ^ 2 * (r ^ 2 + ∑ j, b j ^ 2) + 2 * t * a * (√(m i) * b i) + m i * a ^ 2 := by
  rw [arrow_norm_sq]
  have h : ∀ j : Fin k, (√(m j) * mk t (Pi.single i a) j.succ
        + b j * mk t (Pi.single i a) 0) ^ 2
      = t ^ 2 * b j ^ 2 + (Pi.single i (2 * t * a * (√(m i) * b i) + m i * a ^ 2)
          : Fin k → ℝ) j := by
    intro j
    rw [mk_succ, mk_zero]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same]
      have := Real.sq_sqrt hm
      linear_combination a ^ 2 * this
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
      ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
  simp only [Finset.mem_univ, if_true, mk_zero]
  ring

theorem norm_sq_test (i : Fin k) (t a : ℝ) :
    ‖mk t (Pi.single i a)‖ ^ 2 = t ^ 2 + a ^ 2 := by
  rw [norm_sq_succ]
  simp only [mk_zero, mk_succ, sum_single_sq]

/-- A small quadratic is negative. -/
theorem exists_small_neg {C D : ℝ} (hD : 0 < D) : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 * C < ε * D := by
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨D / (2 * (|C| + 1)), by positivity, ?_⟩
  have h1 : D / (2 * (|C| + 1)) * C < D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : C ≤ |C| := le_abs_self C
    nlinarith [abs_nonneg C, mul_le_mul_of_nonneg_left this hD.le]
  have h2 : 0 < D / (2 * (|C| + 1)) := by positivity
  rw [sq, mul_assoc]
  exact mul_lt_mul_of_pos_left h1 h2

/-- The smallest eigenvalue of the enlarged family is strictly below that of the old one. -/
theorem arrow_min_lt (m b : Fin k → ℝ) (r : ℝ) (hm : ∀ i, 0 < m i) (i₁ : Fin k)
    (hb : b i₁ ≠ 0) (S : Spec (arrowMap m b r)) {j : Fin (k + 1)} (hj : ∀ i, S.m j ≤ S.m i) :
    S.m j < m i₁ := by
  set D := 2 * √(m i₁) * |b i₁| with hD
  have hD0 : 0 < D := by
    have := Real.sqrt_pos.mpr (hm i₁)
    have := abs_pos.mpr hb
    positivity
  set C := r ^ 2 + (∑ j, b j ^ 2) - m i₁ with hC
  obtain ⟨ε, hε, hlt⟩ := exists_small_neg (C := C) hD0
  obtain ⟨a, ha, hab⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ a * b i₁ = -|b i₁| := by
    rcases le_or_gt 0 (b i₁) with h | h
    · exact ⟨-1, by norm_num, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_neg h]; ring⟩
  refine S.lt_of_quad_lt hj (c := mk ε (Pi.single i₁ a)) ?_
  rw [arrow_test m b r i₁ (hm i₁).le, norm_sq_test, ha]
  have e : 2 * ε * a * (√(m i₁) * b i₁) = -(ε * D) := by
    rw [hD]; linear_combination (2 * ε * √(m i₁)) * hab
  rw [e, hC] at *
  linarith

/-- Eigen-equations of the bordered form. -/
theorem arrow_eigen (m b : Fin k → ℝ) (r : ℝ) (hm : ∀ i, 0 ≤ m i)
    (S : Spec (arrowMap m b r)) (j : Fin (k + 1)) :
    (r ^ 2 * S.v j 0 + ∑ i, b i * (√(m i) * S.v j i.succ + b i * S.v j 0) = S.m j * S.v j 0)
    ∧ ∀ i, √(m i) * (√(m i) * S.v j i.succ + b i * S.v j 0) = S.m j * S.v j i.succ := by
  have key : ∀ (t : ℝ) (α : Fin k → ℝ),
      (r * S.v j 0) * (r * t) + ∑ i, (√(m i) * S.v j i.succ + b i * S.v j 0)
          * (√(m i) * α i + b i * t)
        = S.m j * (S.v j 0 * t + ∑ i, S.v j i.succ * α i) := by
    intro t α
    have h := S.inner_eq j (mk t α)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [arrowMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
      Fin.cons_succ, mk_zero, mk_succ] at h
    calc (r * S.v j 0) * (r * t) + ∑ i, (√(m i) * S.v j i.succ + b i * S.v j 0)
            * (√(m i) * α i + b i * t)
        = r * t * (r * S.v j 0) + ∑ i, (√(m i) * α i + b i * t)
            * (√(m i) * S.v j i.succ + b i * S.v j 0) := by
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = S.m j * (t * S.v j 0 + ∑ i, α i * S.v j i.succ) := h
      _ = S.m j * (S.v j 0 * t + ∑ i, S.v j i.succ * α i) := by
          congr 1
          rw [mul_comm t]
          congr 1
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · have h := key 1 0
    simp only [Pi.zero_apply, mul_zero, zero_add, mul_one, Finset.sum_const_zero, add_zero] at h
    rw [← h]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro i
    have h := key 0 (Pi.single i 1)
    simp only [mul_zero, zero_add, add_zero] at h
    have h1 : ∑ l, (√(m l) * S.v j l.succ + b l * S.v j 0) * (√(m l) * (Pi.single i 1 : Fin k → ℝ) l)
        = √(m i) * (√(m i) * S.v j i.succ + b i * S.v j 0) := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]; ring
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl]; ring
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ l, S.v j l.succ * (Pi.single i 1 : Fin k → ℝ) l = S.v j i.succ := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, mul_one]
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2] at h
    exact h

/-- The secular equation for an eigenvalue which is not an old one. -/
theorem arrow_secular (m b : Fin k → ℝ) (r : ℝ) (hm : ∀ i, 0 < m i)
    (S : Spec (arrowMap m b r)) (j : Fin (k + 1)) (hμ : 0 < S.m j) (hne : ∀ i, m i ≠ S.m j) :
    r ^ 2 / S.m j - ∑ i, b i ^ 2 / (m i - S.m j) = 1 := by
  obtain ⟨h0, h1⟩ := arrow_eigen m b r (fun i => (hm i).le) S j
  set μ := S.m j with hμd
  set t := S.v j 0 with htd
  have hα : ∀ i, (m i - μ) * S.v j i.succ = -(√(m i) * b i * t) := by
    intro i
    have h := h1 i
    have hs := Real.sq_sqrt (hm i).le
    linear_combination h - (S.v j i.succ) * hs
  have hne' : ∀ i, m i - μ ≠ 0 := fun i => sub_ne_zero.mpr (hne i)
  have ht : t ≠ 0 := by
    intro ht
    have hv : S.v j = 0 := by
      ext l
      refine Fin.cases ?_ (fun i => ?_) l
      · exact ht
      · have h := hα i
        rw [ht, mul_zero, neg_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (hne' i)
    have := S.v.norm_eq_one j
    rw [hv, norm_zero] at this
    exact zero_ne_one this
  have hterm : ∀ i, b i * (√(m i) * S.v j i.succ + b i * t)
      = -(μ * t) * (b i ^ 2 / (m i - μ)) := by
    intro i
    have h2 : √(m i) * S.v j i.succ + b i * t = -(μ * t * b i) / (m i - μ) := by
      rw [eq_div_iff (hne' i)]
      have hs := Real.sq_sqrt (hm i).le
      linear_combination √(m i) * hα i - b i * t * hs
    rw [h2]; ring
  simp only [hterm] at h0
  rw [← Finset.mul_sum] at h0
  have h3 : t * (r ^ 2 - μ * ∑ i, b i ^ 2 / (m i - μ) - μ) = 0 := by
    linear_combination h0
  have h4 := (mul_eq_zero.mp h3).resolve_left ht
  have hμ0 := hμ.ne'
  field_simp
  linear_combination h4

/-- The data of the one-column removal when there is no `δ`-gap. -/
theorem removal_of_not_gap (m b : Fin k → ℝ) (r δ : ℝ) (hm : ∀ i, 0 < m i) (hb : ∀ i, b i ≠ 0)
    (hr : r ≠ 0) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (i₁ : Fin k) (hi₁ : ∀ i, m i₁ ≤ m i)
    (hgap : ¬ GapT δ (arrowMap m b r)) :
    ∃ R : Removal m b r δ i₁,
      ∀ m₂, (∀ i, i ≠ i₁ → m₂ ≤ m i) → m i₁ < m₂ → (∃ i, i ≠ i₁ ∧ m i = m₂) →
        m i₁ < R.μ₂ ∧ R.μ₂ < m₂ ∧ r ^ 2 / R.μ₂ - ∑ i, b i ^ 2 / (m i - R.μ₂) = 1 := by
  obtain ⟨S⟩ := nonempty_spec (arrowMap m b r)
  obtain ⟨j₁, hj₁⟩ := exists_min_index S.m
  rw [S.gapT_iff hδ hδ1 hj₁] at hgap
  push Not at hgap
  obtain ⟨j₀, hj₀, hlt₀⟩ := hgap
  obtain ⟨j₂, hj₂, hmin₂⟩ := Finset.exists_min_image (Finset.univ.erase j₁) S.m
    ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩⟩
  have hj21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
  have h2min : ∀ i, i ≠ j₁ → S.m j₂ ≤ S.m i := fun i hi =>
    hmin₂ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hgap' : (1 - δ) * S.m j₂ < S.m j₁ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h2min j₀ hj₀) hpos.le) hlt₀
  have h1lt : S.m j₁ < m i₁ := arrow_min_lt m b r hm i₁ (hb i₁) S hj₁
  -- positivity
  have h1pos : 0 < S.m j₁ := by
    have hinj : Function.Injective (arrowMap m b r) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have h := arrow_norm_sq m b r c
      rw [hc, norm_zero] at h
      have hsum : 0 ≤ ∑ i, (√(m i) * c i.succ + b i * c 0) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h0 : (r * c 0) ^ 2 = 0 := by nlinarith [sq_nonneg (r * c 0)]
      have hc0 : c 0 = 0 :=
        (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)).resolve_left hr
      have hs : ∑ i, (√(m i) * c i.succ + b i * c 0) ^ 2 = 0 := by nlinarith
      ext l
      refine Fin.cases ?_ (fun i => ?_) l
      · exact hc0
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs i
          (Finset.mem_univ i)
        rw [hc0, mul_zero, add_zero, sq_eq_zero_iff] at hi
        exact (mul_eq_zero.mp hi).resolve_left (Real.sqrt_ne_zero'.mpr (hm i))
    exact S.m_pos hinj j₁
  -- `m i₁ ≤ μ₂`
  have hle : m i₁ ≤ S.m j₂ := by
    have hli := S.li_pair hj21.symm
    obtain ⟨s, t, hz0, hz⟩ : ∃ s t : ℝ, s • S.v j₁ + t • S.v j₂ ≠ 0
        ∧ (s • S.v j₁ + t • S.v j₂) 0 = 0 := by
      obtain ⟨s, t, h0, ho⟩ := exists_comb_orth hli (EuclideanSpace.single 0 1)
      refine ⟨s, t, h0, ?_⟩
      rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at ho
    set z := s • S.v j₁ + t • S.v j₂ with hzd
    have hup : ‖arrowMap m b r z‖ ^ 2 ≤ S.m j₂ * ‖z‖ ^ 2 := by
      refine S.norm_sq_le_of fun i hi => ?_
      by_cases h2 : i = j₂
      · rw [h2]
      by_cases h1 : i = j₁
      · rw [h1]; exact hj₁ j₂
      refine absurd ?_ hi
      rw [hzd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        S.v.inner_eq_zero h1, S.v.inner_eq_zero h2, mul_zero, mul_zero, add_zero]
    have hlo : m i₁ * ‖z‖ ^ 2 ≤ ‖arrowMap m b r z‖ ^ 2 := by
      rw [arrow_old m b r (fun i => (hm i).le) hz, norm_sq_succ, hz]
      rw [zero_pow two_ne_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₁ i) (sq_nonneg _)
    have hzn : 0 < ‖z‖ ^ 2 := by
      have := norm_pos_iff.mpr hz0
      positivity
    exact le_of_mul_le_mul_right (hlo.trans hup) hzn
  have hne1 : ∀ i, m i ≠ S.m j₁ := fun i => ((h1lt.trans_le (hi₁ i)).ne')
  have sec1 := arrow_secular m b r hm S j₁ h1pos hne1
  refine ⟨⟨S.m j₁, S.m j₂, h1pos, h1lt, hle, hgap', sec1⟩, ?_⟩
  rintro m₂ hm₂ h12 ⟨i₂, hi₂, hmi₂⟩
  show m i₁ < S.m j₂ ∧ S.m j₂ < m₂ ∧ r ^ 2 / S.m j₂ - ∑ i, b i ^ 2 / (m i - S.m j₂) = 1
  have h2gt : m i₁ < S.m j₂ := by
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨h0, h1⟩ := arrow_eigen m b r (fun i => (hm i).le) S j₂
    have hα : ∀ i, (m i - S.m j₂) * S.v j₂ i.succ = -(√(m i) * b i * S.v j₂ 0) := by
      intro i
      have h := h1 i
      have hs := Real.sq_sqrt (hm i).le
      linear_combination h - (S.v j₂ i.succ) * hs
    have ht : S.v j₂ 0 = 0 := by
      have h := hα i₁
      rw [← heq, sub_self, zero_mul] at h
      have h' := neg_eq_zero.mp h.symm
      exact (mul_eq_zero.mp h').resolve_left
        (mul_ne_zero (Real.sqrt_ne_zero'.mpr (hm i₁)) (hb i₁))
    have hsupp : ∀ i, i ≠ i₁ → S.v j₂ i.succ = 0 := by
      intro i hi
      have h := hα i
      rw [ht, mul_zero, neg_zero, ← heq] at h
      refine (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ?_)
      exact (h12.trans_le (hm₂ i hi)).ne'
    have h1z : S.v j₂ i₁.succ = 0 := by
      rw [ht] at h0
      simp only [mul_zero, add_zero, zero_add] at h0
      rw [Finset.sum_eq_single i₁ (fun i _ hi => by rw [hsupp i hi, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at h0
      have h' := (mul_eq_zero.mp h0).resolve_left (hb i₁)
      exact (mul_eq_zero.mp h').resolve_left (Real.sqrt_ne_zero'.mpr (hm i₁))
    have hv : S.v j₂ = 0 := by
      ext l
      refine Fin.cases ?_ (fun i => ?_) l
      · exact ht
      · by_cases hi : i = i₁
        · rw [hi]; exact h1z
        · exact hsupp i hi
    have := S.v.norm_eq_one j₂
    rw [hv, norm_zero] at this
    exact zero_ne_one this
  have hlt : S.m j₂ < m₂ := by
    -- a plane on which the form is strictly below `m₂`
    obtain ⟨a, ha, hab⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ a * b i₂ = -|b i₂| := by
      rcases le_or_gt 0 (b i₂) with h | h
      · exact ⟨-1, by norm_num, by rw [abs_of_nonneg h]; ring⟩
      · exact ⟨1, by norm_num, by rw [abs_of_neg h]; ring⟩
    set C := r ^ 2 + (∑ j, b j ^ 2) - m₂ with hC
    set D := 2 * √m₂ * |b i₂| with hD
    have hm₂0 : 0 < m₂ := (hm i₁).trans h12
    have hD0 : 0 < D := by
      have := Real.sqrt_pos.mpr hm₂0
      have := abs_pos.mpr (hb i₂)
      positivity
    have hgapm : 0 < m₂ - m i₁ := sub_pos.mpr h12
    obtain ⟨ε, hε, hεlt⟩ := exists_small_neg (C := m i₁ * b i₁ ^ 2 + (m₂ - m i₁) * C)
      (mul_pos hgapm hD0)
    set u := mk 0 (Pi.single i₁ (1 : ℝ)) with hu
    set c := mk ε (Pi.single i₂ a) with hc
    have hTu : ‖arrowMap m b r u‖ ^ 2 = m i₁ := by
      rw [hu, arrow_test m b r i₁ (hm i₁).le]; ring
    have hun : ‖u‖ ^ 2 = 1 := by rw [hu, norm_sq_test]; ring
    have hTc : ‖arrowMap m b r c‖ ^ 2 - m₂ * ‖c‖ ^ 2 = ε ^ 2 * C - ε * D := by
      rw [hc, arrow_test m b r i₂ (hm i₂).le, norm_sq_test, ha, hmi₂, hC, hD]
      linear_combination (2 * ε * √m₂) * hab
    have huc : ⟪u, c⟫ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_succ, hu, hc]
      simp only [mk_zero, mk_succ, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h : l = i₁
      · rw [h, Pi.single_eq_of_ne hi₂.symm, zero_mul]
      · rw [Pi.single_eq_of_ne h, mul_zero]
    have hTuc : ⟪arrowMap m b r u, arrowMap m b r c⟫ = √(m i₁) * (b i₁ * ε) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_succ]
      simp only [arrowMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
        Fin.cons_succ, hu, hc, mk_zero, mk_succ, mul_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single i₁]
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hi₂.symm]; ring
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    have hli : LinearIndependent ℝ ![u, c] := by
      refine LinearIndependent.pair_iff.mpr fun s t h => ?_
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z i₁.succ) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hu, hc,
        mk_zero, mk_succ, Pi.single_eq_same, Pi.single_eq_of_ne hi₂.symm, mul_zero,
        zero_add, add_zero, mul_one] at h0 h1
      exact ⟨h1, (mul_eq_zero.mp h0).resolve_right hε.ne'⟩
    obtain ⟨s, t, hz0, hz⟩ := S.exists_quad_ge h2min hli
    by_contra hcon
    push Not at hcon
    have hexp1 : ‖arrowMap m b r (s • u + t • c)‖ ^ 2
        = s ^ 2 * ‖arrowMap m b r u‖ ^ 2 + 2 * s * t * ⟪arrowMap m b r u, arrowMap m b r c⟫
          + t ^ 2 * ‖arrowMap m b r c‖ ^ 2 := by
      rw [map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hexp2 : ‖s • u + t • c‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 + t ^ 2 * ‖c‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, huc, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      ring
    have h1 : m₂ * ‖s • u + t • c‖ ^ 2 ≤ ‖arrowMap m b r (s • u + t • c)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hcon (sq_nonneg _)).trans hz
    rw [hexp1, hexp2, hTu, hun, hTuc] at h1
    have h2 : 0 ≤ -(m₂ - m i₁) * s ^ 2 + 2 * s * t * (√(m i₁) * (b i₁ * ε))
        + t ^ 2 * (ε ^ 2 * C - ε * D) := by
      rw [← hTc]; linarith
    have hsq := Real.sq_sqrt (hm i₁).le
    have h3 : ((m₂ - m i₁) * s - t * (√(m i₁) * (b i₁ * ε))) ^ 2
        + t ^ 2 * (ε * ((m₂ - m i₁) * D)
          - ε ^ 2 * (m i₁ * b i₁ ^ 2 + (m₂ - m i₁) * C)) ≤ 0 := by
      have h4 := mul_nonneg hgapm.le h2
      have e : ((m₂ - m i₁) * s - t * (√(m i₁) * (b i₁ * ε))) ^ 2
          + t ^ 2 * (ε * ((m₂ - m i₁) * D) - ε ^ 2 * (m i₁ * b i₁ ^ 2 + (m₂ - m i₁) * C))
          = -((m₂ - m i₁) * (-(m₂ - m i₁) * s ^ 2 + 2 * s * t * (√(m i₁) * (b i₁ * ε))
              + t ^ 2 * (ε ^ 2 * C - ε * D))) := by
        linear_combination (t ^ 2 * b i₁ ^ 2 * ε ^ 2) * hsq
      rw [e]; linarith
    have hpos' : 0 < ε * ((m₂ - m i₁) * D) - ε ^ 2 * (m i₁ * b i₁ ^ 2 + (m₂ - m i₁) * C) := by
      linarith
    have h5 := sq_nonneg ((m₂ - m i₁) * s - t * (√(m i₁) * (b i₁ * ε)))
    have ht : t = 0 := by
      by_contra ht
      have : 0 < t ^ 2 := by positivity
      have := mul_pos this hpos'
      linarith
    have hs : s = 0 := by
      rw [ht] at h3
      simp only [zero_mul, sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        add_zero] at h3
      have h6 : (m₂ - m i₁) * s = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))
      exact (mul_eq_zero.mp h6).resolve_left hgapm.ne'
    exact hz0 (by rw [hs, ht, zero_smul, zero_smul, add_zero])
  refine ⟨h2gt, hlt, arrow_secular m b r hm S j₂ (h1pos.trans (h1lt.trans h2gt)) fun i => ?_⟩
  by_cases hi : i = i₁
  · rw [hi]; exact h2gt.ne
  · exact (hlt.trans_le (hm₂ i hi)).ne'

end

end B301Rate
end

/-! # Module GapLinear -/
section
/- Gap estimates, probability: Lemma F and Theorem L, `P(no δ-gap) ≤ (3/2) δ`. -/

open MeasureTheory ProbabilityTheory Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

noncomputable section

open B301 OMA.S_mo_485413_large_power

/-! ## Column families -/

/-- `n` independent standard Gaussian columns in `ℝ^d`. -/
abbrev fam (n d : ℕ) : Measure (Fin n → E d) := Measure.pi fun _ => stdGaussian (E d)

/-- `c ↦ ∑ c_j x_j`. -/
def comb {n d : ℕ} (x : Fin n → E d) : E n →ₗ[ℝ] E d where
  toFun c := ∑ j, c j • x j
  map_add' a b := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem comb_apply {n d : ℕ} (x : Fin n → E d) (c : E n) : comb x c = ∑ j, c j • x j := rfl

/-- The gap set is closed jointly in the level and the columns. -/
theorem isClosed_gapFam (n d : ℕ) :
    IsClosed {p : ℝ × (Fin n → E d) | GapT p.1 (comb p.2)} := by
  have h : IsClosed {q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) | ∀ y : E n,
      ‖comb q.2.2 (q.1.2 : E n)‖ ^ 2 * ‖y - ⟪(q.1.1 : E n), y⟫ • (q.1.1 : E n)‖ ^ 2
        ≤ (1 - q.2.1) * ‖comb q.2.2 (y - ⟪(q.1.1 : E n), y⟫ • (q.1.1 : E n))‖ ^ 2} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun y => ?_
    have c1 : Continuous fun q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) =>
        (q.1.1 : E n) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have c2 : Continuous fun q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) =>
        (q.1.2 : E n) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have cP : Continuous fun q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) =>
        y - ⟪(q.1.1 : E n), y⟫ • (q.1.1 : E n) := by
      have cI : Continuous fun q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) =>
          ⟪(q.1.1 : E n), y⟫ := c1.inner continuous_const
      exact continuous_const.sub (cI.smul c1)
    have cT : ∀ f : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) → E n, Continuous f →
        Continuous fun q => comb q.2.2 (f q) := by
      intro f hf
      simp only [comb_apply]
      refine continuous_finsetSum _ fun j _ => ?_
      have a1 : Continuous fun q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) =>
          f q j := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp hf
      have a2 : Continuous fun q : (UnitSphere n × UnitSphere n) × (ℝ × (Fin n → E d)) =>
          q.2.2 j := (continuous_apply j).comp (continuous_snd.comp continuous_snd)
      exact a1.smul a2
    exact isClosed_le (((cT _ c2).norm.pow 2).mul (cP.norm.pow 2))
      ((continuous_const.sub (continuous_fst.comp continuous_snd)).mul ((cT _ cP).norm.pow 2))
  have h' := isClosedMap_snd_of_compactSpace _ h
  convert h' using 1
  ext p
  constructor
  · rintro ⟨w, u, hw, hu, hwu⟩
    exact ⟨((⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩), p),
      hwu, rfl⟩
  · rintro ⟨⟨⟨w, u⟩, p'⟩, hwu, rfl⟩
    exact ⟨w, u, mem_sphere_zero_iff_norm.mp w.2, mem_sphere_zero_iff_norm.mp u.2, hwu⟩

theorem measurableSet_gapFam (n d : ℕ) (δ : ℝ) :
    MeasurableSet {x : Fin n → E d | GapT δ (comb x)} :=
  ((isClosed_gapFam n d).preimage (continuous_const.prodMk continuous_id)).measurableSet

/-- An isometric change of coefficients transports the gap event. -/
theorem gapT_of_congr {n : ℕ} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {T : E n →ₗ[ℝ] V} {T' : E n →ₗ[ℝ] V'}
    (O : E n ≃ₗᵢ[ℝ] E n) (h : ∀ c, ‖T c‖ = ‖T' (O c)‖) {δ : ℝ} (hg : GapT δ T') : GapT δ T := by
  obtain ⟨w, u, hw, hu, hwu⟩ := hg
  refine ⟨O.symm w, O.symm u, by rw [O.symm.norm_map, hw], by rw [O.symm.norm_map, hu],
    fun y => ?_⟩
  have hin : ⟪O.symm w, y⟫ = ⟪w, O y⟫ := by
    rw [← O.inner_map_map, O.apply_symm_apply]
  have hP : O (y - ⟪O.symm w, y⟫ • O.symm w) = O y - ⟪w, O y⟫ • w := by
    rw [map_sub, map_smul, O.apply_symm_apply, hin]
  have hn : ‖y - ⟪O.symm w, y⟫ • O.symm w‖ = ‖O y - ⟪w, O y⟫ • w‖ := by
    rw [← hP, O.norm_map]
  rw [h, h, O.apply_symm_apply, hn, hP]
  exact hwu (O y)

/-! ## One-column removal -/

/-- Adapted data for the old columns `Y`: orthonormal images `w i` and the isometry of
coefficient space which turns the enlarged family into the bordered form. -/
theorem exists_adapted {k d : ℕ} (Y : Fin k → E d) (hY : LinearIndependent ℝ Y) :
    ∃ (w : Fin k → E d) (m : Fin k → ℝ), Orthonormal ℝ w ∧ (∀ i, 0 < m i) ∧
      (∀ δ, 0 ≤ δ → δ < 1 → ∀ i₁, (∀ j, m i₁ ≤ m j) →
        (GapT δ (comb Y) ↔ ∀ j, j ≠ i₁ → m i₁ ≤ (1 - δ) * m j)) ∧
      ∀ (x : E d) (δ : ℝ),
        GapT δ (arrowMap m (fun i => ⟪w i, x⟫) ‖x - ∑ i, ⟪w i, x⟫ • w i‖) →
          GapT δ (comb (Fin.cons x Y : Fin (k + 1) → E d)) := by
  obtain ⟨S⟩ := nonempty_spec (comb Y)
  have hinj : Function.Injective (comb Y) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    ext j
    exact Fintype.linearIndependent_iff.mp hY (fun j => c j) hc j
  have hm : ∀ i, 0 < S.m i := S.m_pos hinj
  obtain ⟨w, hw⟩ : ∃ w : Fin k → E d, w = fun i => (√(S.m i))⁻¹ • comb Y (S.v i) := ⟨_, rfl⟩
  have hsq : ∀ i, √(S.m i) ≠ 0 := fun i => Real.sqrt_ne_zero'.mpr (hm i)
  have hTv : ∀ i, comb Y (S.v i) = √(S.m i) • w i := fun i => by
    rw [hw]; simp only [smul_smul, mul_inv_cancel₀ (hsq i), one_smul]
  have hon : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hw]
    simp only [real_inner_smul_left, real_inner_smul_right, S.inner_eq]
    rw [S.v.inner_eq_ite]
    split_ifs with h
    · subst h
      have h2 := Real.mul_self_sqrt (hm i).le
      rw [mul_one]
      nth_rewrite 3 [← h2]
      field_simp [hsq i]
    · simp
  refine ⟨w, S.m, hon, hm, fun δ h0 h1 i₁ hi => S.gapT_iff h0 h1 hi, fun x δ hg => ?_⟩
  -- the change of coefficients
  let tail : E (k + 1) →ₗ[ℝ] E k :=
    { toFun := fun c => WithLp.toLp 2 fun i => c i.succ
      map_add' := fun a b => by ext i; simp
      map_smul' := fun t a => by ext i; simp }
  let L : E (k + 1) →ₗ[ℝ] E (k + 1) :=
    { toFun := fun c => mk (c 0) fun i => ⟪S.v i, tail c⟫
      map_add' := fun a b => by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [map_add, inner_add_right]
      map_smul' := fun t a => by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [map_smul, real_inner_smul_right] }
  have hL : ∀ c, ‖L c‖ = ‖c‖ := by
    intro c
    have h1 : ‖L c‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_sq_succ, norm_sq_succ]
      show c 0 ^ 2 + ∑ i, ⟪S.v i, tail c⟫ ^ 2 = _
      rw [← S.norm_sq_coeff, EuclideanSpace.real_norm_sq_eq]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  let Li : E (k + 1) →ₗᵢ[ℝ] E (k + 1) := ⟨L, hL⟩
  let O : E (k + 1) ≃ₗᵢ[ℝ] E (k + 1) := Li.toLinearIsometryEquiv rfl
  refine gapT_of_congr O (fun c => ?_) hg
  show ‖comb (Fin.cons x Y : Fin (k + 1) → E d) c‖
    = ‖arrowMap S.m (fun i => ⟪w i, x⟫) ‖x - ∑ i, ⟪w i, x⟫ • w i‖ (L c)‖
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set z := x - ∑ i, ⟪w i, x⟫ • w i with hz
  set α : Fin k → ℝ := fun i => ⟪S.v i, tail c⟫ with hα
  have hzw : ∀ i, ⟪z, w i⟫ = 0 := by
    intro i
    rw [hz, inner_sub_left, hon.inner_left_fintype, conj_trivial, real_inner_comm, sub_self]
  have hY' : comb Y (tail c) = ∑ i, (α i * √(S.m i)) • w i := by
    conv_lhs => rw [← S.v.sum_repr' (tail c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hTv, smul_smul]
  have hsplit : comb (Fin.cons x Y : Fin (k + 1) → E d) c = c 0 • x + comb Y (tail c) := by
    rw [comb_apply, comb_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rfl
  have hdec : comb (Fin.cons x Y : Fin (k + 1) → E d) c
      = c 0 • z + ∑ i, (√(S.m i) * α i + ⟪w i, x⟫ * c 0) • w i := by
    have e : ∑ i, (√(S.m i) * α i + ⟪w i, x⟫ * c 0) • w i
        = ∑ i, (α i * √(S.m i)) • w i + c 0 • ∑ i, ⟪w i, x⟫ • w i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_smul, mul_comm (√(S.m i)), mul_comm ⟪w i, x⟫, mul_smul (c 0)]
    rw [hsplit, hY', e, hz, smul_sub]
    abel
  have horth : ⟪c 0 • z, ∑ i, (√(S.m i) * α i + ⟪w i, x⟫ * c 0) • w i⟫ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hzw, mul_zero, mul_zero]
  rw [arrow_norm_sq, hdec, norm_add_sq_real, horth, mul_zero, add_zero]
  have h1 : ‖c 0 • z‖ ^ 2 = (‖z‖ * c 0) ^ 2 := by
    rw [norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  have h2 : ‖∑ i, (√(S.m i) * α i + ⟪w i, x⟫ * c 0) • w i‖ ^ 2
      = ∑ i, (√(S.m i) * α i + ⟪w i, x⟫ * c 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hon.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conj_trivial, sq]
  rw [h1, h2]
  rfl

/-! ## The new column in adapted coordinates -/

/-- `γ` gives a symmetric interval at most its length divided by `√(2π)`. -/
theorem gauss_abs_le {t : ℝ} (ht : 0 ≤ t) :
    γ {a : ℝ | |a| ≤ t} ≤ ENNReal.ofReal (√(2 / Real.pi) * t) := by
  have hset : {a : ℝ | |a| ≤ t} = Set.Icc (-t) t := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [hset, pl_gamma_eq, withDensity_apply _ measurableSet_Icc]
  have hle : ∀ a : ℝ, gaussianPDF 0 1 a ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
    intro a
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pl_pdf]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg a
    linarith
  calc ∫⁻ a in Set.Icc (-t) t, gaussianPDF 0 1 a
      ≤ ∫⁻ _ in Set.Icc (-t) t, ENNReal.ofReal (√(2 * Real.pi))⁻¹ := lintegral_mono fun a => hle a
    _ = ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ENNReal.ofReal (t - -t) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal (√(2 / Real.pi) * t) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : √(2 / Real.pi) = 2 * (√(2 * Real.pi))⁻¹ := by
          have h2 : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
          have h3 : √(2 / Real.pi) * √(2 * Real.pi) = 2 := by
            rw [← Real.sqrt_mul (by positivity)]
            have : 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 := by field_simp
            rw [this, Real.sqrt_sq (by norm_num)]
          rw [← div_eq_mul_inv, eq_div_iff h2.ne']
          exact h3
        rw [h1]; ring

/-- `E |g| = √(2/π)`. -/
theorem lintegral_abs_gauss : ∫⁻ a, ENNReal.ofReal |a| ∂γ = ENNReal.ofReal √(2 / Real.pi) := by
  have hint : Integrable (fun a : ℝ => |a|) γ :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by norm_num)).integrable le_rfl).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun a => abs_nonneg a)]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|)
      = fun x => (fun y : ℝ => (√(2 * Real.pi))⁻¹ * (Real.exp (-y ^ 2 / 2) * y)) |x| := by
    funext x
    simp only [pl_pdf, smul_eq_mul, sq_abs]
    ring
  have h2 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) * y = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have e : ∀ y ∈ Set.Ioi (0 : ℝ),
        y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)) = Real.exp (-y ^ 2 / 2) * y := by
      intro y _
      rw [Real.rpow_one, Real.rpow_two, mul_comm]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e] at h
    rw [h]
    have e2 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    have e3 : -((1 : ℝ) + 1) / 2 = -1 := by norm_num
    rw [e2, e3, Real.Gamma_one, Real.rpow_neg_one]
    norm_num
  rw [h1, integral_comp_abs (f := fun y : ℝ => (√(2 * Real.pi))⁻¹ * (Real.exp (-y ^ 2 / 2) * y)),
    integral_const_mul, h2, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3 : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← div_eq_mul_inv, eq_comm, eq_div_iff h3.ne', ← Real.sqrt_mul (by positivity)]
  have : 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by norm_num)]

/-- `E χ_K ≤ √K`. -/
theorem lintegral_chi_le {n K : ℕ} (hK : 0 < K) (q : Fin K → Fin n) :
    ∫⁻ x, ENNReal.ofReal √(∑ l, x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
      ≤ ENNReal.ofReal √K := by
  set s := √(K : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hss : s ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
  have hpt : ∀ x : Fin n → ℝ, ENNReal.ofReal √(∑ l, x (q l) ^ 2)
      ≤ ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * ∑ l, ENNReal.ofReal (x (q l) ^ 2) := by
    intro x
    set z := ∑ l, x (q l) ^ 2 with hz
    have hz0 : 0 ≤ z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← hz,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.sq_sqrt hz0
    have h2 : 0 ≤ (√z - s) ^ 2 := sq_nonneg _
    have e : s / 2 + 1 / (2 * s) * z = (s ^ 2 + z) / (2 * s) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hm : ∀ l : Fin K, Measurable fun x : Fin n → ℝ => ENNReal.ofReal (x (q l) ^ 2) := by
    intro l; fun_prop
  have h1 : ∀ l : Fin K, ∫⁻ x, ENNReal.ofReal (x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ) = 1 := by
    intro l
    have h := (measurePreserving_eval (fun _ : Fin n => γ) (q l)).lintegral_comp
      (f := fun a : ℝ => ENNReal.ofReal (a ^ 2)) (by fun_prop)
    exact h.trans pg_lintegral_sq
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (Finset.measurable_fun_sum _ fun l _ => hm l),
    lintegral_finsetSum _ fun l _ => hm l]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [← hss]
  field_simp
  ring

/-- Coordinates of the new column: the old directions `w` and `K` kernel directions. -/
structure Coords (k K : ℕ) (w : Fin k → E (k + K)) where
  f : OrthonormalBasis (Fin (k + K)) ℝ (E (k + K))
  hf : ∀ i, f (Fin.castAdd K i) = w i

theorem nonempty_coords {k K : ℕ} {w : Fin k → E (k + K)} (hw : Orthonormal ℝ w) :
    Nonempty (Coords k K w) := by
  set v : Fin (k + K) → E (k + K) := Fin.append w 0 with hv
  have hon : Orthonormal ℝ ((Set.range (Fin.castAdd K (n := k))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ⟨i, rfl⟩⟩ ⟨b, ⟨j, rfl⟩⟩
    show ⟪v (Fin.castAdd K i), v (Fin.castAdd K j)⟫ = _
    rw [hv, Fin.append_left, Fin.append_left, orthonormal_iff_ite.mp hw]
    split_ifs with h h' h'
    · rfl
    · exact absurd (by subst h; rfl) h'
    · exact absurd (Fin.castAdd_injective k K (congrArg Subtype.val h')) h
    · rfl
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨b, fun i => ?_⟩⟩
  rw [hb _ ⟨i, rfl⟩, hv, Fin.append_left]

namespace Coords

variable {k K : ℕ} {w : Fin k → E (k + K)} (C : Coords k K w)

/-- The vector with coordinates `g`. -/
def vec (g : Fin (k + K) → ℝ) : E (k + K) := ∑ i, g i • C.f i

theorem measurable_vec : Measurable C.vec := by
  unfold vec; fun_prop

theorem map_vec : (Measure.pi fun _ : Fin (k + K) => γ).map C.vec = stdGaussian (E (k + K)) :=
  (stdGaussian_eq_map_pi_orthonormalBasis C.f).symm

theorem inner_f (g : Fin (k + K) → ℝ) (j : Fin (k + K)) : ⟪C.f j, C.vec g⟫ = g j := by
  unfold vec
  rw [C.f.orthonormal.inner_right_fintype]

theorem inner_w (g : Fin (k + K) → ℝ) (i : Fin k) : ⟪w i, C.vec g⟫ = g (Fin.castAdd K i) := by
  rw [← C.hf, C.inner_f]

theorem norm_res (g : Fin (k + K) → ℝ) :
    ‖C.vec g - ∑ i, ⟪w i, C.vec g⟫ • w i‖ = √(∑ l : Fin K, g (Fin.natAdd k l) ^ 2) := by
  have h : C.vec g - ∑ i, ⟪w i, C.vec g⟫ • w i
      = ∑ l : Fin K, g (Fin.natAdd k l) • C.f (Fin.natAdd k l) := by
    have h2 : C.vec g = ∑ i : Fin k, g (Fin.castAdd K i) • C.f (Fin.castAdd K i)
        + ∑ l : Fin K, g (Fin.natAdd k l) • C.f (Fin.natAdd k l) :=
      Fin.sum_univ_add fun i => g i • C.f i
    have h3 : ∑ i, ⟪w i, C.vec g⟫ • w i
        = ∑ i : Fin k, g (Fin.castAdd K i) • C.f (Fin.castAdd K i) :=
      Finset.sum_congr rfl fun i _ => by rw [C.inner_w, C.hf]
    rw [h3, h2, add_sub_cancel_left]
  have hon : Orthonormal ℝ fun l : Fin K => C.f (Fin.natAdd k l) :=
    C.f.orthonormal.comp _ (Fin.natAdd_injective K k)
  rw [h, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hon.inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [conj_trivial, sq]

end Coords

/-- The probability that one Gaussian coordinate is at most `c` times the kernel norm, when the
expected kernel norm is at most `e`. -/
theorem prob_coord_le {k K : ℕ} (i₁ : Fin k) {c : ℝ} (hc : 0 ≤ c) {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ (n : ℕ) (q : Fin K → Fin n),
      ∫⁻ x, ENNReal.ofReal √(∑ l, x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
        ≤ ENNReal.ofReal e) (hK : 0 < K) :
    (Measure.pi fun _ : Fin (k + K) => γ)
        {g | |g (Fin.castAdd K i₁)| ≤ c * √(∑ l : Fin K, g (Fin.natAdd k l) ^ 2)}
      ≤ ENNReal.ofReal (√(2 / Real.pi) * c * e) := by
  obtain ⟨n, hn⟩ : ∃ n, k + K = n + 1 := ⟨k + K - 1, by omega⟩
  have key : ∀ (p : Fin (n + 1)) (r : Fin K → Fin (n + 1)), (∀ l, r l ≠ p) →
      (Measure.pi fun _ : Fin (n + 1) => γ) {g | |g p| ≤ c * √(∑ l, g (r l) ^ 2)}
        ≤ ENNReal.ofReal (√(2 / Real.pi) * c * e) := by
    intro p r hr
    choose q hq using fun l => Fin.exists_succAbove_eq (hr l)
    have hs : MeasurableSet {g : Fin (n + 1) → ℝ | |g p| ≤ c * √(∑ l, g (r l) ^ 2)} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    rw [pg_measure_eq γ p hs]
    have hslice : ∀ x' : Fin n → ℝ,
        γ {a | (p.insertNth a x' : Fin (n + 1) → ℝ)
            ∈ {g : Fin (n + 1) → ℝ | |g p| ≤ c * √(∑ l, g (r l) ^ 2)}}
          ≤ ENNReal.ofReal (√(2 / Real.pi) * c) * ENNReal.ofReal √(∑ l, x' (q l) ^ 2) := by
      intro x'
      have h : {a | (p.insertNth a x' : Fin (n + 1) → ℝ)
            ∈ {g : Fin (n + 1) → ℝ | |g p| ≤ c * √(∑ l, g (r l) ^ 2)}}
          = {a | |a| ≤ c * √(∑ l, x' (q l) ^ 2)} := by
        ext a
        have h1 : ∀ l, (p.insertNth a x' : Fin (n + 1) → ℝ) (r l) = x' (q l) := fun l => by
          rw [← hq l, Fin.insertNth_apply_succAbove]
        simp only [Set.mem_ofPred_eq, Fin.insertNth_apply_same, h1]
      rw [h, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact gauss_abs_le (mul_nonneg hc (Real.sqrt_nonneg _))
    refine (lintegral_mono hslice).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    calc ENNReal.ofReal (√(2 / Real.pi) * c)
          * ∫⁻ x', ENNReal.ofReal √(∑ l, x' (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
        ≤ ENNReal.ofReal (√(2 / Real.pi) * c) * ENNReal.ofReal e := by
          gcongr
          exact hE n q
      _ = ENNReal.ofReal (√(2 / Real.pi) * c * e) := (ENNReal.ofReal_mul (by positivity)).symm
  have hne : ∀ l : Fin K, Fin.natAdd k l ≠ Fin.castAdd K i₁ := by
    intro l h
    have := congrArg Fin.val h
    simp at this
    omega
  revert hne
  generalize Fin.castAdd K i₁ = p
  generalize Fin.natAdd k (m := K) = r
  revert p r
  rw [hn]
  intro p r hne
  exact key p r hne

theorem ae_coord_ne {n : ℕ} (p : Fin n) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin n => γ), g p ≠ 0 := by
  haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h : ∀ᵐ a ∂γ, a ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  exact (measurePreserving_eval (fun _ : Fin n => γ) p).quasiMeasurePreserving.ae h

/-- A.s. every old coordinate of the new column, and its kernel part, are nonzero. -/
theorem ae_column {k K : ℕ} (hK : 0 < K) {w : Fin k → E (k + K)} (C : Coords k K w) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin (k + K) => γ),
      (∀ i : Fin k, ⟪w i, C.vec g⟫ ≠ 0) ∧ ‖C.vec g - ∑ i, ⟪w i, C.vec g⟫ • w i‖ ≠ 0 := by
  have h1 : ∀ᵐ g ∂(Measure.pi fun _ : Fin (k + K) => γ), ∀ p, g p ≠ 0 :=
    ae_all_iff.mpr ae_coord_ne
  filter_upwards [h1] with g hg
  refine ⟨fun i => ?_, ?_⟩
  · rw [C.inner_w]; exact hg _
  · rw [C.norm_res, Real.sqrt_ne_zero']
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (hg (Fin.natAdd k ⟨0, hK⟩)))
      (Finset.single_le_sum (f := fun l : Fin K => g (Fin.natAdd k l) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

/-- Linear independence of at most `d` Gaussian columns. -/
theorem ae_linearIndependent {d : ℕ} : ∀ {n : ℕ}, n ≤ d →
    ∀ᵐ x ∂fam n d, LinearIndependent ℝ x := by
  intro n
  induction n with
  | zero => exact fun _ => ae_of_all _ fun x => linearIndependent_empty_type
  | succ n ih =>
    intro hn
    have hm : MeasurableSet {x : Fin (n + 1) → E d | ¬ LinearIndependent ℝ x} :=
      (isOpen_setOfPred_linearIndependent.measurableSet).compl
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    rw [pg_measure_eq (stdGaussian (E d)) 0 hm]
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [ih (by omega)] with Y hY
    have hne : Submodule.span ℝ (Set.range Y) ≠ ⊤ := by
      intro h
      have h1 : finrank ℝ (Submodule.span ℝ (Set.range Y)) = n := by
        rw [finrank_span_eq_card hY, Fintype.card_fin]
      rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
    have h0 : stdGaussian (E d) (Submodule.span ℝ (Set.range Y) : Set (E d)) = 0 :=
      stdGaussian_ac_volume d (Measure.addHaar_submodule volume _ hne)
    refine le_antisymm ((measure_mono fun a ha => ?_).trans h0.le) zero_le
    have ha' : ¬ LinearIndependent ℝ (Fin.insertNth 0 a Y : Fin (n + 1) → E d) := ha
    rw [Fin.insertNth_zero'] at ha'
    by_contra h
    exact ha' (linearIndependent_finCons.mpr ⟨hY, h⟩)

end

end B301Rate
end

/-! # Module GapLinearThm -/
section
/- Gap estimates: Lemma F and Theorem L, `P(no δ-gap) ≤ (3/2) δ`. -/

open MeasureTheory ProbabilityTheory Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

noncomputable section

open B301 OMA.S_mo_485413_large_power

/-- Conditional bound for fixed old columns: any `c` which dominates the coefficient `b i₁`
on the no-gap event bounds the conditional probability. -/
theorem slice_le {k K : ℕ} (hK : 0 < K) (Y : Fin k → E (k + K)) {w : Fin k → E (k + K)}
    {m : Fin k → ℝ} (hon : Orthonormal ℝ w) (hm : ∀ i, 0 < m i) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hred : ∀ (x : E (k + K)),
      GapT δ (arrowMap m (fun i => ⟪w i, x⟫) ‖x - ∑ i, ⟪w i, x⟫ • w i‖) →
        GapT δ (comb (Fin.cons x Y : Fin (k + 1) → E (k + K))))
    (i₁ : Fin k) (hi₁ : ∀ i, m i₁ ≤ m i) {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ (b : Fin k → ℝ) (r : ℝ) (R : Removal m b r δ i₁),
      (∀ m₂, (∀ i, i ≠ i₁ → m₂ ≤ m i) → m i₁ < m₂ → (∃ i, i ≠ i₁ ∧ m i = m₂) →
        m i₁ < R.μ₂ ∧ R.μ₂ < m₂ ∧ r ^ 2 / R.μ₂ - ∑ i, b i ^ 2 / (m i - R.μ₂) = 1) →
      b i₁ ^ 2 ≤ c ^ 2 * r ^ 2)
    {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ (n : ℕ) (q : Fin K → Fin n),
      ∫⁻ x, ENNReal.ofReal √(∑ l, x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
        ≤ ENNReal.ofReal e) :
    stdGaussian (E (k + K)) {a | ¬ GapT δ (comb (Fin.cons a Y : Fin (k + 1) → E (k + K)))}
      ≤ ENNReal.ofReal (√(2 / Real.pi) * c * e) := by
  obtain ⟨C⟩ := nonempty_coords hon
  have hs : MeasurableSet
      {a : E (k + K) | ¬ GapT δ (comb (Fin.cons a Y : Fin (k + 1) → E (k + K)))} := by
    have hf : Continuous fun a : E (k + K) => (Fin.cons a Y : Fin (k + 1) → E (k + K)) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; exact continuous_id
      · simp only [Fin.cons_succ]; exact continuous_const
    exact ((measurableSet_gapFam (k + 1) (k + K) δ).preimage hf.measurable).compl
  rw [← C.map_vec, Measure.map_apply C.measurable_vec hs]
  refine le_trans (measure_mono_ae ?_) (prob_coord_le i₁ hc he hE hK)
  filter_upwards [ae_column hK C] with g hg hmem
  change ¬ GapT δ (comb (Fin.cons (C.vec g) Y : Fin (k + 1) → E (k + K))) at hmem
  show |g (Fin.castAdd K i₁)| ≤ c * √(∑ l : Fin K, g (Fin.natAdd k l) ^ 2)
  obtain ⟨R, hR⟩ := removal_of_not_gap m (fun i => ⟪w i, C.vec g⟫)
    ‖C.vec g - ∑ i, ⟪w i, C.vec g⟫ • w i‖ δ hm hg.1 hg.2 hδ hδ1 i₁ hi₁
    (fun h => hmem (hred _ h))
  have h := H _ _ R hR
  rw [C.inner_w, C.norm_res, ← mul_pow] at h
  exact abs_le_of_sq_le_sq h (mul_nonneg hc (Real.sqrt_nonneg _))

/-- Lemma F (i), from (G2), for any expectation bound `e` on the kernel norm. -/
theorem gap_fam_G2 {k K d : ℕ} (hd : d = k + 1 + K) (hK : 0 < K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ (n : ℕ) (q : Fin K → Fin n),
      ∫⁻ x, ENNReal.ofReal √(∑ l, x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
        ≤ ENNReal.ofReal e) :
    fam (k + 1 + 1) d {x | ¬ GapT δ (comb x)}
      ≤ ENNReal.ofReal (√(2 / Real.pi) * √(δ / (1 - δ)) * e) := by
  subst hd
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hs : MeasurableSet {x : Fin (k + 1 + 1) → E (k + 1 + K) | ¬ GapT δ (comb x)} :=
    (measurableSet_gapFam _ _ δ).compl
  unfold fam
  rw [pg_measure_eq (stdGaussian (E (k + 1 + K))) 0 hs]
  have hpt : ∀ᵐ Y ∂fam (k + 1) (k + 1 + K),
      stdGaussian (E (k + 1 + K))
          {a | (Fin.insertNth 0 a Y : Fin (k + 1 + 1) → E (k + 1 + K))
            ∈ {x | ¬ GapT δ (comb x)}}
        ≤ ENNReal.ofReal (√(2 / Real.pi) * √(δ / (1 - δ)) * e) := by
    filter_upwards [ae_linearIndependent (d := k + 1 + K) (n := k + 1) (by omega)] with Y hY
    obtain ⟨w, m, hon, hm, _, hred⟩ := exists_adapted Y hY
    obtain ⟨i₁, hi₁⟩ := exists_min_index m
    have hsl := slice_le (k := k + 1) (K := K) hK Y hon hm hδ hδ1
      (fun x => hred x δ) i₁ hi₁ (Real.sqrt_nonneg (δ / (1 - δ))) (fun b r R _ => by
        rw [Real.sq_sqrt (div_nonneg hδ hpos.le)]
        exact (gap_two hi₁ hδ1 R).trans (le_of_eq (by ring))) he hE
    have e1 : ∀ a : E (k + 1 + K),
        (Fin.insertNth 0 a Y : Fin (k + 1 + 1) → E (k + 1 + K)) = Fin.cons a Y :=
      fun a => Fin.insertNth_zero' a Y
    simp only [Set.mem_ofPred_eq, e1]
    exact hsl
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]

/-- The no-gap events for all levels together have probability zero. -/
theorem gap_of_forall_ae {k K d : ℕ} (hd : d = k + 1 + K) (hK : 0 < K) :
    ∀ᵐ Y ∂fam (k + 1 + 1) d, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ GapT δ (comb Y) := by
  rw [ae_iff]
  set A := √(2 / Real.pi) * √K with hA
  have hbound : ∀ n : ℕ, fam (k + 1 + 1) d
      {Y | ¬ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ GapT δ (comb Y)}
      ≤ ENNReal.ofReal (A * √((1 / ((n : ℝ) + 2)) / (1 - 1 / ((n : ℝ) + 2)))) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    refine (measure_mono fun Y hY => ?_).trans
      ((gap_fam_G2 hd hK h0.le h1 (Real.sqrt_nonneg _)
        (fun _ q => lintegral_chi_le hK q)).trans (le_of_eq ?_))
    · exact fun hg => hY ⟨_, h0, h1, hg⟩
    · rw [hA]; congr 1; ring
  refine le_antisymm ?_ zero_le
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (A * √((1 / ((n : ℝ) + 2)) / (1 - 1 / ((n : ℝ) + 2))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := h.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : Tendsto (fun n : ℕ => A * √((1 / ((n : ℝ) + 2)) / (1 - 1 / ((n : ℝ) + 2))))
        atTop (𝓝 (A * √(0 / (1 - 0)))) :=
      ((h1.div (tendsto_const_nhds.sub h1) (by norm_num)).sqrt).const_mul A
    have e : A * √(0 / (1 - (0 : ℝ))) = 0 := by simp
    rw [e] at h2
    simpa using ENNReal.tendsto_ofReal h2
  exact ge_of_tendsto' hlim hbound

/-- `√(min 𝒴 L)` as an integral of the indicator of the tail. -/
theorem sqrt_min_le {Z L : ℝ} (hZ : 0 ≤ Z) (hL : 4 ≤ L) (s : Set ℝ) (hs : MeasurableSet s)
    (h : ∀ y ∈ Set.Ioo 4 L, y < Z → y ∈ s) :
    ENNReal.ofReal √(min Z L)
      ≤ 2 + ∫⁻ y in Set.Ioo 4 L, s.indicator (fun y => ENNReal.ofReal (1 / (2 * √y))) y := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set M := min Z L with hM
  by_cases hM4 : M ≤ 4
  · refine le_trans ?_ le_self_add
    have : √M ≤ 2 := h4 ▸ Real.sqrt_le_sqrt hM4
    exact (ENNReal.ofReal_le_ofReal this).trans_eq (by norm_num)
  have hM4' : (4 : ℝ) ≤ M := (not_le.mp hM4).le
  have hint : ∫ y in (4 : ℝ)..M, 1 / (2 * √y) = √M - 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => √y), h4]
    · intro y hy
      rw [Set.uIcc_of_le hM4'] at hy
      exact Real.hasDerivAt_sqrt (by linarith [hy.1])
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
        fun y hy => ?_
      rw [Set.uIcc_of_le hM4'] at hy
      have : 0 < √y := Real.sqrt_pos.mpr (by linarith [hy.1])
      positivity
  have hlin : ENNReal.ofReal (√M - 2)
      = ∫⁻ y in Set.Ioo 4 M, ENNReal.ofReal (1 / (2 * √y)) := by
    rw [← hint, intervalIntegral.integral_of_le hM4', integral_Ioc_eq_integral_Ioo]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun y => by positivity)
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
      fun y hy => ?_
    have : 0 < √y := Real.sqrt_pos.mpr (by linarith [hy.1])
    positivity
  have hsub : ∫⁻ y in Set.Ioo 4 M, ENNReal.ofReal (1 / (2 * √y))
      ≤ ∫⁻ y in Set.Ioo 4 L, s.indicator (fun y => ENNReal.ofReal (1 / (2 * √y))) y := by
    rw [lintegral_indicator hs, Measure.restrict_restrict hs]
    refine lintegral_mono_set fun y hy => ?_
    have hyL : y ∈ Set.Ioo 4 L := ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_right _ _)⟩
    exact ⟨h y hyL (lt_of_lt_of_le hy.2 (min_le_left _ _)), hyL⟩
  calc ENNReal.ofReal √M = ENNReal.ofReal (2 + (√M - 2)) := by ring_nf
    _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal (√M - 2) := ENNReal.ofReal_add_le
    _ ≤ 2 + ∫⁻ y in Set.Ioo 4 L, s.indicator (fun y => ENNReal.ofReal (1 / (2 * √y))) y := by
        rw [hlin]
        exact add_le_add (by norm_num) hsub

/-- Lemma F (ii), integrated: the tail of `𝒴` enters through the old columns' own gap bound `h`,
and `I` bounds the resulting integral. -/
theorem gap_fam_G1 {k K d : ℕ} (hd : d = k + 1 + 1 + K) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ (n : ℕ) (q : Fin K → Fin n),
      ∫⁻ x, ENNReal.ofReal √(∑ l, x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
        ≤ ENNReal.ofReal e)
    (h : ℝ → ℝ)
    (hh : ∀ y ∈ Set.Ioo 4 (4 / δ),
      fam (k + 1 + 1) d {Y | ¬ GapT (1 / y) (comb Y)} ≤ ENNReal.ofReal (h y))
    {I : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in Set.Ioo 4 (4 / δ), ENNReal.ofReal (1 / (2 * √y) * h y) ≤ ENNReal.ofReal I) :
    fam (k + 1 + 1 + 1) d {x | ¬ GapT δ (comb x)}
      ≤ ENNReal.ofReal (√(2 / Real.pi) * (δ / √3) * e * (2 + I)) := by
  subst hd
  have hδ' : δ < 1 := by linarith
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  set A := √(2 / Real.pi) * (δ / √3) * e with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hL : (4 : ℝ) ≤ 4 / δ := by
    rw [le_div_iff₀ hδ]; linarith
  -- the joint bad set of the level and the old columns
  set B : Set ((Fin (k + 1 + 1) → E (k + 1 + 1 + K)) × ℝ) :=
    {p | ¬ GapT (1 / p.2) (comb p.1)} with hB
  have hBm : MeasurableSet B := by
    have hf : Measurable fun p : (Fin (k + 1 + 1) → E (k + 1 + 1 + K)) × ℝ => (1 / p.2, p.1) :=
      (measurable_const.div measurable_snd).prodMk measurable_fst
    exact ((isClosed_gapFam _ _).measurableSet.preimage hf).compl
  set G : (Fin (k + 1 + 1) → E (k + 1 + 1 + K)) → ℝ → ℝ≥0∞ := fun Y y =>
    B.indicator (fun p => ENNReal.ofReal (1 / (2 * √p.2))) (Y, y) with hG
  have hGm : Measurable (Function.uncurry G) := by
    have : Function.uncurry G = B.indicator (fun p => ENNReal.ofReal (1 / (2 * √p.2))) := by
      funext p; rfl
    rw [this]
    exact Measurable.indicator (by fun_prop) hBm
  have hs : MeasurableSet
      {x : Fin (k + 1 + 1 + 1) → E (k + 1 + 1 + K) | ¬ GapT δ (comb x)} :=
    (measurableSet_gapFam _ _ δ).compl
  unfold fam
  rw [pg_measure_eq (stdGaussian (E (k + 1 + 1 + K))) 0 hs]
  have hpt : ∀ᵐ Y ∂fam (k + 1 + 1) (k + 1 + 1 + K),
      stdGaussian (E (k + 1 + 1 + K))
          {a | (Fin.insertNth 0 a Y : Fin (k + 1 + 1 + 1) → E (k + 1 + 1 + K))
            ∈ {x | ¬ GapT δ (comb x)}}
        ≤ ENNReal.ofReal A * (2 + ∫⁻ y in Set.Ioo 4 (4 / δ), G Y y) := by
    filter_upwards [ae_linearIndependent (d := k + 1 + 1 + K) (n := k + 1 + 1) (by omega),
      gap_of_forall_ae (k := k) (K := K + 1) (d := k + 1 + 1 + K) (by omega) (by omega)]
      with Y hY hgapY
    obtain ⟨δ₀, hδ₀, hδ₀1, hg₀⟩ := hgapY
    obtain ⟨w, m, hon, hm, hiff, hred⟩ := exists_adapted Y hY
    obtain ⟨i₁, hi₁⟩ := exists_min_index m
    have hne : (Finset.univ.erase i₁).Nonempty := by
      obtain ⟨j, hj⟩ := exists_ne i₁
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
    obtain ⟨i₂, hi₂, hmin₂⟩ := Finset.exists_min_image (Finset.univ.erase i₁) m hne
    have hi₂₁ : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
    have hothers : ∀ i, i ≠ i₁ → m i₂ ≤ m i := fun i hi =>
      hmin₂ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    have h12 : m i₁ < m i₂ := by
      have h := (hiff δ₀ hδ₀.le hδ₀1 i₁ hi₁).mp hg₀ i₂ hi₂₁
      have := mul_pos hδ₀ (hm i₂)
      nlinarith
    set Z := m i₂ / (m i₂ - m i₁) with hZ
    have hD : 0 < m i₂ - m i₁ := sub_pos.mpr h12
    have hZ0 : 0 ≤ Z := div_nonneg (hm i₂).le hD.le
    set M := min Z (4 / δ) with hM
    have hM0 : 0 ≤ M := le_min hZ0 (by positivity)
    set c := δ / √3 * √M with hc
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hc2 : c ^ 2 = δ ^ 2 / 3 * M := by
      rw [hc, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hM0]
    have hsl := slice_le (k := k + 1 + 1) (K := K) hK Y hon hm hδ.le hδ'
      (fun x => hred x δ) i₁ hi₁ hc0 ?_ he hE
    · have e1 : ∀ a : E (k + 1 + 1 + K),
          (Fin.insertNth 0 a Y : Fin (k + 1 + 1 + 1) → E (k + 1 + 1 + K)) = Fin.cons a Y :=
        fun a => Fin.insertNth_zero' a Y
      simp only [Set.mem_ofPred_eq, e1]
      refine hsl.trans ?_
      have e2 : √(2 / Real.pi) * c * e = A * √M := by rw [hc, hA]; ring
      rw [e2, ENNReal.ofReal_mul hA0]
      gcongr
      have hsm : MeasurableSet {y : ℝ | (Y, y) ∈ B} := hBm.preimage measurable_prodMk_left
      have h := sqrt_min_le hZ0 hL {y : ℝ | (Y, y) ∈ B} hsm ?_
      · refine h.trans (le_of_eq ?_)
        congr 1
      · intro y hy hyZ
        show ¬ GapT (1 / y) (comb Y)
        have hy0 : (0 : ℝ) < y := by linarith [hy.1]
        have hy1 : 1 / y < 1 := by
          rw [div_lt_one hy0]; linarith [hy.1]
        intro hg
        have h' := (hiff (1 / y) (by positivity) hy1 i₁ hi₁).mp hg i₂ hi₂₁
        rw [hZ, lt_div_iff₀ hD] at hyZ
        have h'' := mul_le_mul_of_nonneg_left h' hy0.le
        have e3 : y * ((1 - 1 / y) * m i₂) = y * m i₂ - m i₂ := by
          field_simp
        rw [e3] at h''
        linarith
    · intro b r R hR
      obtain ⟨hlt, hlt₂, sec⟩ := hR (m i₂) hothers h12 ⟨i₂, hi₂₁, rfl⟩
      have hG2 := gap_two hi₁ hδ' R
      have hG1 := gap_one R hothers h12 hδ hδ' hlt hlt₂ sec
      have h34 : (3 : ℝ) / 4 ≤ 1 - δ := by linarith
      have hr := sq_nonneg r
      rw [hc2]
      rcases le_total Z (4 / δ) with hcase | hcase
      · rw [hM, min_eq_left hcase]
        refine hG1.trans ?_
        rw [← hZ, div_le_iff₀ (by linarith)]
        have h0 : 0 ≤ r ^ 2 * Z * δ ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left h34 h0
        linarith [h1, (by ring : δ ^ 2 / 3 * Z * r ^ 2 * (4 * (1 - δ))
          = 4 / 3 * (r ^ 2 * Z * δ ^ 2 * (1 - δ)))]
      · rw [hM, min_eq_right hcase]
        refine hG2.trans ?_
        rw [div_le_iff₀ (by linarith)]
        have h0 : 0 ≤ r ^ 2 * δ := mul_nonneg hr hδ.le
        have h1 := mul_le_mul_of_nonneg_left h34 h0
        have e3 : δ ^ 2 / 3 * (4 / δ) * r ^ 2 * (1 - δ) = 4 / 3 * (r ^ 2 * δ * (1 - δ)) := by
          field_simp
        rw [e3]
        linarith [h1]
  refine (lintegral_mono_ae hpt).trans ?_
  have hinner : Measurable fun Y => ∫⁻ y in Set.Ioo 4 (4 / δ), G Y y :=
    hGm.lintegral_prod_right'
  have hswap : ∫⁻ Y, (∫⁻ y in Set.Ioo 4 (4 / δ), G Y y) ∂fam (k + 1 + 1) (k + 1 + 1 + K)
      ≤ ENNReal.ofReal I := by
    rw [lintegral_lintegral_swap hGm.aemeasurable]
    refine le_trans (lintegral_mono_ae ?_) hI
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hset : MeasurableSet {Y : Fin (k + 1 + 1) → E (k + 1 + 1 + K) | (Y, y) ∈ B} :=
      hBm.preimage measurable_prodMk_right
    have e1 : (fun Y => G Y y)
        = {Y | (Y, y) ∈ B}.indicator fun _ => ENNReal.ofReal (1 / (2 * √y)) := by
      funext Y; rfl
    rw [e1, lintegral_indicator_const hset, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact hh y hy
  change ∫⁻ Y, ENNReal.ofReal A * (2 + ∫⁻ y in Set.Ioo 4 (4 / δ), G Y y)
      ∂fam (k + 1 + 1) (k + 1 + 1 + K) ≤ _
  rw [lintegral_const_mul _ (measurable_const.fun_add hinner),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_mul hA0, ENNReal.ofReal_add (by norm_num) hI0]
  gcongr
  norm_num

theorem sqrt_two_div_pi_le : √(2 / Real.pi) ≤ 4 / 5 := by
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]
  have := Real.pi_gt_d2
  nlinarith

/-- `K = 3`. -/
theorem gap_fam_three {k d : ℕ} (hd : d = k + 1 + 3) {y : ℝ} (hy : 4 < y) :
    fam (k + 1 + 1) d {x | ¬ GapT (1 / y) (comb x)} ≤ ENNReal.ofReal (8 / 5 / √y) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have h1 : 1 / y < 1 := by rw [div_lt_one hy0]; linarith
  refine (gap_fam_G2 hd (by norm_num) (by positivity) h1 (Real.sqrt_nonneg _)
    (fun _ q => lintegral_chi_le (by norm_num) q)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : 0 < √y := Real.sqrt_pos.mpr hy0
  have h2 : (1 / y) / (1 - 1 / y) ≤ 4 / (3 * y) := by
    have e : (1 / y) / (1 - 1 / y) = 1 / (y - 1) := by
      have : y - 1 ≠ 0 := by intro h; linarith
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h3 : √((1 / y) / (1 - 1 / y)) * √((3 : ℕ) : ℝ) ≤ 2 / √y := by
    rw [← Real.sqrt_mul' _ (Nat.cast_nonneg 3), Real.sqrt_le_left (by positivity), div_pow,
      Real.sq_sqrt hy0.le]
    have h4 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 3)
    have h5 : (1 / y) / (1 - 1 / y) * ((3 : ℕ) : ℝ) ≤ 4 / (3 * y) * 3 := by
      push_cast; exact h4
    have h6 : 4 / (3 * y) * 3 = 2 ^ 2 / y := by field_simp <;> norm_num
    exact h5.trans h6.le
  calc √(2 / Real.pi) * √((1 / y) / (1 - 1 / y)) * √((3 : ℕ) : ℝ)
      = √(2 / Real.pi) * (√((1 / y) / (1 - 1 / y)) * √((3 : ℕ) : ℝ)) := by ring
    _ ≤ 4 / 5 * (2 / √y) :=
        mul_le_mul sqrt_two_div_pi_le h3 (by positivity) (by norm_num)
    _ = 8 / 5 / √y := by ring

/-- `K = 2`. -/
theorem gap_fam_two {k d : ℕ} (hd : d = k + 1 + 1 + 2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    fam (k + 1 + 1 + 1) d {x | ¬ GapT δ (comb x)}
      ≤ ENNReal.ofReal (0.66 * δ * (2 + 4 / 5 * Real.log (1 / δ))) := by
  have hlog : 0 ≤ Real.log (1 / δ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ]; linarith
  have hL : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
  refine (gap_fam_G1 hd (by norm_num) hδ hδ1 (Real.sqrt_nonneg _)
    (fun _ q => lintegral_chi_le (by norm_num) q) (fun y => 8 / 5 / √y)
    (fun y hy => gap_fam_three (k := k) (by omega) hy.1)
    (I := 4 / 5 * Real.log (1 / δ)) (by positivity) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have e : ∀ y ∈ Set.Ioo 4 (4 / δ),
        ENNReal.ofReal (1 / (2 * √y) * (8 / 5 / √y)) = ENNReal.ofReal (4 / 5 * y⁻¹) := by
      intro y hy
      have hy0 : (0 : ℝ) < y := by linarith [hy.1]
      have hs : √y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
      congr 1
      have h2 := Real.sq_sqrt hy0.le
      field_simp
      nlinarith
    rw [setLIntegral_congr_fun measurableSet_Ioo e, ← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
        intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by positivity)]
      congr 2
      field_simp
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun y hy => ?_)
      exact (by linarith [hy.1] : (0 : ℝ) < y).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy0 : (0 : ℝ) < y := by linarith [hy.1]
      exact mul_nonneg (by norm_num) (inv_nonneg.mpr hy0.le)
  · have h3 : √((2 : ℕ) : ℝ) / √3 ≤ 0.82 := by
      rw [← Real.sqrt_div (by positivity), Real.sqrt_le_left (by norm_num)]
      norm_num
    have h4 : √(2 / Real.pi) * (√((2 : ℕ) : ℝ) / √3) ≤ 0.66 :=
      (mul_le_mul sqrt_two_div_pi_le h3 (by positivity) (by norm_num)).trans (by norm_num)
    have h5 : 0 ≤ δ * (2 + 4 / 5 * Real.log (1 / δ)) := mul_nonneg hδ.le (by linarith)
    calc √(2 / Real.pi) * (δ / √3) * √((2 : ℕ) : ℝ) * (2 + 4 / 5 * Real.log (1 / δ))
        = (√(2 / Real.pi) * (√((2 : ℕ) : ℝ) / √3)) * (δ * (2 + 4 / 5 * Real.log (1 / δ))) := by
          ring
      _ ≤ 0.66 * (δ * (2 + 4 / 5 * Real.log (1 / δ))) := mul_le_mul_of_nonneg_right h4 h5
      _ = 0.66 * δ * (2 + 4 / 5 * Real.log (1 / δ)) := by ring

theorem lintegral_chi_one (n : ℕ) (q : Fin 1 → Fin n) :
    ∫⁻ x, ENNReal.ofReal √(∑ l, x (q l) ^ 2) ∂(Measure.pi fun _ : Fin n => γ)
      ≤ ENNReal.ofReal √(2 / Real.pi) := by
  simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have h := (measurePreserving_eval (fun _ : Fin n => γ) (q 0)).lintegral_comp
    (f := fun a : ℝ => ENNReal.ofReal |a|) (by fun_prop)
  exact (h.trans lintegral_abs_gauss).le

/-- `K = 1`, `δ ≤ 1/4`. -/
theorem gap_fam_one {k d : ℕ} (hd : d = k + 1 + 1 + 1 + 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) :
    fam (k + 1 + 1 + 1 + 1) d {x | ¬ GapT δ (comb x)} ≤ ENNReal.ofReal (3 / 2 * δ) := by
  have hL : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog4 : Real.log 4 ≤ 1.3864 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hlog40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set F : ℝ → ℝ := fun y => -(0.33 * ((7.2 + 1.6 * Real.log y) / √y)) with hF
  set g : ℝ → ℝ := fun y => 0.33 * ((2 + 4 / 5 * Real.log y) / (y * √y)) with hg
  have hderiv : ∀ y : ℝ, 0 < y → HasDerivAt F (g y) y := by
    intro y hy
    have hs : √y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have h1 : HasDerivAt (fun y => 7.2 + 1.6 * Real.log y) (1.6 * y⁻¹) y :=
      ((Real.hasDerivAt_log hy.ne').const_mul 1.6).const_add 7.2
    have h2 := ((h1.fun_div (Real.hasDerivAt_sqrt hy.ne') hs).const_mul 0.33).fun_neg
    refine h2.congr_deriv ?_
    obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 < t ∧ y = t ^ 2 :=
      ⟨√y, Real.sqrt_pos.mpr hy, (Real.sq_sqrt hy.le).symm⟩
    rw [hg]
    simp only [Real.sqrt_sq ht0.le]
    field_simp
    ring
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn g (Set.Icc a b) := by
    intro a b ha
    rw [hg]
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · refine continuousOn_const.add (continuousOn_const.mul
        (Real.continuousOn_log.mono fun y hy => ?_))
      exact (lt_of_lt_of_le ha hy.1).ne'
    · exact continuousOn_id.mul Real.continuous_sqrt.continuousOn
    · intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
      exact mul_ne_zero hy0.ne' (Real.sqrt_pos.mpr hy0).ne'
  have hg0 : ∀ y ∈ Set.Ioo 4 (4 / δ), 0 ≤ g y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    have : 0 ≤ Real.log y := Real.log_nonneg (by linarith [hy.1])
    rw [hg]
    have := Real.sqrt_nonneg y
    positivity
  have hint : ∫⁻ y in Set.Ioo 4 (4 / δ), ENNReal.ofReal (g y) ≤ ENNReal.ofReal 1.56 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont 4 (4 / δ) (by norm_num)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hg0 y hy)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hFTC : ∫ y in (4 : ℝ)..(4 / δ), g y = F (4 / δ) - F 4 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => ?_) ?_
      · rw [Set.uIcc_of_le hL] at hy
        exact hderiv y (by linarith [hy.1])
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hL]
        exact hcont _ _ (by norm_num)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL, hFTC]
    have h1 : F (4 / δ) ≤ 0 := by
      have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by linarith)
      have := Real.sqrt_nonneg (4 / δ)
      rw [hF]
      exact neg_nonpos.mpr (by positivity)
    have h2 : -F 4 ≤ 1.56 := by
      simp only [hF, neg_neg, h4]
      linarith
    linarith
  refine (gap_fam_G1 (k := k + 1) (K := 1) hd (by norm_num) hδ hδ1 (Real.sqrt_nonneg _)
    lintegral_chi_one (fun y => 0.66 / y * (2 + 4 / 5 * Real.log y)) (fun y hy => ?_)
    (I := 1.56) (by norm_num) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    have h1 : 1 / y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hy.1.le
    refine (gap_fam_two (k := k) (by omega) (by positivity) h1).trans (le_of_eq ?_)
    rw [one_div_one_div]
    congr 1
    ring
  · refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_)) hint
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    have hs : √y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
    simp only [hg]
    congr 1
    field_simp
    ring
  · have h3 : (1 : ℝ) / √3 ≤ 0.578 := by
      have h0 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      have : (1.731 : ℝ) ≤ √3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [div_le_iff₀ h0]
      linarith
    have h4 : √(2 / Real.pi) * √(2 / Real.pi) ≤ 0.637 := by
      rw [Real.mul_self_sqrt (by positivity), div_le_iff₀ Real.pi_pos]
      have := Real.pi_gt_d4
      linarith
    have h5 : √(2 / Real.pi) * √(2 / Real.pi) * (1 / √3) ≤ 0.637 * 0.578 :=
      mul_le_mul h4 h3 (by positivity) (by norm_num)
    calc √(2 / Real.pi) * (δ / √3) * √(2 / Real.pi) * (2 + 1.56)
        = (√(2 / Real.pi) * √(2 / Real.pi) * (1 / √3)) * (δ * (2 + 1.56)) := by ring
      _ ≤ (0.637 * 0.578) * (δ * (2 + 1.56)) :=
          mul_le_mul_of_nonneg_right h5 (mul_nonneg hδ.le (by norm_num))
      _ ≤ 3 / 2 * δ := by linarith

/-- For a square family with independent columns the two gap events agree (one direction). -/
theorem gapAmb_of_gapT {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : GapT δ (comb x)) : GapAmb δ x := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨S⟩ := nonempty_spec (comb x)
  have hinj : Function.Injective (comb x) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    ext j
    exact Fintype.linearIndependent_iff.mp hx (fun j => c j) hc j
  have hm : ∀ i, 0 < S.m i := S.m_pos hinj
  obtain ⟨i₁, hi₁⟩ := exists_min_index S.m
  have hgap := (S.gapT_iff hδ hδ1 hi₁).mp h
  have hsq : ∀ i, √(S.m i) ≠ 0 := fun i => Real.sqrt_ne_zero'.mpr (hm i)
  set f : Fin (n + 1) → E (n + 1) := fun i => (√(S.m i))⁻¹ • comb x (S.v i) with hf
  have hTv : ∀ i, comb x (S.v i) = √(S.m i) • f i := fun i => by
    rw [hf]; simp only [smul_smul, mul_inv_cancel₀ (hsq i), one_smul]
  have hon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hf]
    simp only [real_inner_smul_left, real_inner_smul_right, S.inner_eq]
    rw [S.v.inner_eq_ite]
    split_ifs with h
    · subst h
      have h2 := Real.mul_self_sqrt (hm i).le
      rw [mul_one]
      nth_rewrite 3 [← h2]
      field_simp [hsq i]
    · simp
  have hbasis : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  set F := OrthonormalBasis.mk hon hbasis with hF
  have hFi : ∀ i, F i = f i := fun i => by rw [hF, OrthonormalBasis.coe_mk]
  have hQ : ∀ y : E (n + 1), ∑ j, ⟪x j, y⟫ ^ 2 = ∑ i, S.m i * ⟪f i, y⟫ ^ 2 := by
    intro y
    set a : E (n + 1) := WithLp.toLp 2 fun j => ⟪x j, y⟫ with ha
    have h1 : ‖a‖ ^ 2 = ∑ j, ⟪x j, y⟫ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have h2 : ∀ i, ⟪S.v i, a⟫ = ⟪comb x (S.v i), y⟫ := by
      intro i
      rw [comb_apply, sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [← h1, S.norm_sq_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, hTv, real_inner_smul_left, mul_pow, Real.sq_sqrt (hm i).le]
  have hfn : ∀ i, ‖f i‖ = 1 := hon.norm_eq_one
  refine ⟨⟨f i₁, mem_sphere_zero_iff_norm.mpr (hfn i₁)⟩,
    ⟨f i₁, mem_sphere_zero_iff_norm.mpr (hfn i₁)⟩, fun y => ?_⟩
  show (∑ j, ⟪x j, f i₁⟫ ^ 2) * ‖y - ⟪f i₁, y⟫ • f i₁‖ ^ 2
      ≤ (1 - δ) * ∑ j, ⟪x j, y - ⟪f i₁, y⟫ • f i₁⟫ ^ 2
  set z := y - ⟪f i₁, y⟫ • f i₁ with hz
  have hz0 : ⟪f i₁, z⟫ = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hfn]
    ring
  have h1 : ∑ j, ⟪x j, f i₁⟫ ^ 2 = S.m i₁ := by
    rw [hQ, Finset.sum_eq_single i₁]
    · rw [real_inner_self_eq_norm_sq, hfn]; ring
    · intro i _ hi
      rw [hon.inner_eq_zero hi]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ‖z‖ ^ 2 = ∑ i, ⟪f i, z⟫ ^ 2 := by
    rw [← F.sum_sq_inner_right z]
    exact Finset.sum_congr rfl fun i _ => by rw [hFi]
  rw [h1, hQ, h2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = i₁
  · rw [hi, hz0]; simp
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hgap i hi) (sq_nonneg _)

/-- **Theorem L.** The linear gap bound, on the event of the compiled `gap_bound`. -/
theorem gap_bound_linear {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    gaussCols d {x | ¬ GapAmb δ x} ≤ ENNReal.ofReal (3 / 2 * δ) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 + 1 + 1 + 1 := ⟨d - 4, by omega⟩
  have hδ' : δ < 1 := by linarith
  have h1 : gaussCols (k + 1 + 1 + 1 + 1) {x | ¬ GapAmb δ x}
      ≤ fam (k + 1 + 1 + 1 + 1) (k + 1 + 1 + 1 + 1) {x | ¬ GapT δ (comb x)} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_linearIndependent (d := k + 1 + 1 + 1 + 1) le_rfl] with x hx hmem hg
    exact hmem (gapAmb_of_gapT (by omega) hx hδ.le hδ' hg)
  refine h1.trans ?_
  rcases le_or_gt δ (1 / 4) with h | h
  · exact gap_fam_one rfl hδ h
  · refine (gap_fam_G2 (k := k + 1 + 1) (K := 1) rfl (by norm_num) hδ.le hδ'
      (Real.sqrt_nonneg _) lintegral_chi_one).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpos : 0 < 1 - δ := by linarith
    have h4 : √(2 / Real.pi) * √(2 / Real.pi) ≤ 0.64 := by
      rw [Real.mul_self_sqrt (by positivity), div_le_iff₀ Real.pi_pos]
      have := Real.pi_gt_d2
      linarith
    have h5 : √(δ / (1 - δ)) ≤ 3 / 2 * δ / 0.64 := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hpos]
      have h6 : 0.1875 ≤ δ * (1 - δ) := by
        have h7 : 0 ≤ (δ - 1 / 4) * (3 / 4 - δ) := mul_nonneg (by linarith) (by linarith)
        linarith [h7, (by ring : (δ - 1 / 4) * (3 / 4 - δ) = δ * (1 - δ) - 0.1875)]
      have h8 := mul_le_mul_of_nonneg_left h6 hδ.le
      have e : (3 / 2 * δ / 0.64) ^ 2 * (1 - δ) = (3 / 2 / 0.64) ^ 2 * (δ * (δ * (1 - δ))) := by
        ring
      rw [e]
      have : (1 : ℝ) ≤ (3 / 2 / 0.64) ^ 2 * 0.1875 := by norm_num
      nlinarith
    calc √(2 / Real.pi) * √(δ / (1 - δ)) * √(2 / Real.pi)
        = (√(2 / Real.pi) * √(2 / Real.pi)) * √(δ / (1 - δ)) := by ring
      _ ≤ 0.64 * (3 / 2 * δ / 0.64) := mul_le_mul h4 h5 (Real.sqrt_nonneg _) (by norm_num)
      _ = 3 / 2 * δ := by ring

end

end B301Rate
end

/-! # Module RateThird -/
section
/- B3-01 rate theorem C2: `F(d) ≤ 4200 (1 + log d)^(2/3) d^(-1/3)` -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301 OMA.S_mo_485413_large_power

/-- The arithmetic of C2, in the variables `a = d^(1/3)` and `b = (1 + log d)^(1/3)`. -/
theorem arith_third {a b δ : ℝ} (hb : 1 ≤ b) (hab : 4200 * b ^ 2 < a)
    (hδ : δ = 1858 * b ^ 2 / a) :
    3 / 2 * δ + 4810000000 * (b ^ 3) ^ 2 / (a ^ 3 * δ ^ 2)
      + (2 * a ^ 3 * Real.exp (-(a ^ 3 * δ ^ 2) / 3200) + Real.exp (-(a ^ 3) / 4)
        + 4880000000 / ((a ^ 3) ^ 2 * δ ^ 2)) ≤ 4200 * b ^ 2 / a := by
  have hb0 : 0 < b := by linarith
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have hb4 : 1 ≤ b ^ 4 := one_le_pow₀ hb
  have ha4200 : 4200 ≤ a := by linarith
  have ha : 0 < a := by linarith
  have h1 : 3 / 2 * δ = 2787 * b ^ 2 / a := by
    rw [hδ]
    ring
  have h2 : 4810000000 * (b ^ 3) ^ 2 / (a ^ 3 * δ ^ 2) ≤ 1394 * b ^ 2 / a := by
    have e : 4810000000 * (b ^ 3) ^ 2 / (a ^ 3 * δ ^ 2)
        = 4810000000 / 1858 ^ 2 * (b ^ 2 / a) := by
      rw [hδ]
      field_simp
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h3 : 2 * a ^ 3 * Real.exp (-(a ^ 3 * δ ^ 2) / 3200) ≤ 1 / a := by
    have hX : 1000 * a ≤ a ^ 3 * δ ^ 2 / 3200 := by
      have e : a ^ 3 * δ ^ 2 = 1858 ^ 2 * b ^ 4 * a := by
        rw [hδ]
        field_simp
      have h : (1858 : ℝ) ^ 2 * 1 * a ≤ 1858 ^ 2 * b ^ 4 * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb4 (by positivity)) ha.le
      rw [e]
      linarith
    have hexp : 2 * a ^ 4 ≤ Real.exp (1000 * a) := by
      refine le_trans ?_ (Real.pow_div_factorial_le_exp (1000 * a) (by positivity) 4)
      rw [mul_pow, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_num [Nat.factorial]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
    have h := hexp.trans (Real.exp_le_exp.mpr hX)
    have e : 2 * a ^ 3 * a = 2 * a ^ 4 := by ring
    rw [e, one_mul]
    exact h
  have h4 : Real.exp (-(a ^ 3) / 4) ≤ 1 / a := by
    have hexp : a ≤ Real.exp (a ^ 3 / 4) := by
      have h6 : 4 ≤ a ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4200) ha4200 2
        exact le_trans (by norm_num) this
      have h7 : 4 * a ≤ a ^ 3 := by
        rw [pow_succ a 2]
        exact mul_le_mul_of_nonneg_right h6 ha.le
      have h8 := Real.add_one_le_exp (a ^ 3 / 4)
      linarith
    rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) ha]
    linarith
  have h5 : 4880000000 / ((a ^ 3) ^ 2 * δ ^ 2) ≤ 1 / a := by
    have e : (a ^ 3) ^ 2 * δ ^ 2 = 1858 ^ 2 * b ^ 4 * a ^ 4 := by
      rw [hδ]
      field_simp
    have ha3 : (4200 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha4200 3
    rw [e, div_le_div_iff₀ (by positivity) ha]
    have h6 : (4200 : ℝ) ^ 3 * a ≤ a ^ 4 := by
      rw [pow_succ a 3]
      exact mul_le_mul_of_nonneg_right ha3 ha.le
    have h7 : (1858 : ℝ) ^ 2 * 1 * a ^ 4 ≤ 1858 ^ 2 * b ^ 4 * a ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb4 (by positivity)) (by positivity)
    nlinarith only [h6, h7, ha]
  have hfin : 2787 * b ^ 2 / a + 1394 * b ^ 2 / a + (1 / a + 1 / a + 1 / a)
      ≤ 4200 * b ^ 2 / a := by
    have e : 2787 * b ^ 2 / a + 1394 * b ^ 2 / a + (1 / a + 1 / a + 1 / a)
        = (4181 * b ^ 2 + 3) / a := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  linarith

/-- **Theorem C2.** -/
theorem failProb_limsup_rate_third (d : ℕ) (hd : 1 ≤ d) :
    limsup (fun s : ℕ => failProb d s) atTop ≤
      ENNReal.ofReal (4200 * (1 + Real.log d) ^ (2/3 : ℝ) * (d : ℝ) ^ (-(1/3) : ℝ)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hL : 0 ≤ 1 + Real.log d := by linarith
  set a : ℝ := (d : ℝ) ^ (1/3 : ℝ) with ha
  set b : ℝ := (1 + Real.log d) ^ (1/3 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hdr _
  have hb1 : 1 ≤ b := Real.one_le_rpow (by linarith) (by norm_num)
  have ha3 : a ^ 3 = d := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
    norm_num
  have hb3 : b ^ 3 = 1 + Real.log d := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have hrhs : 4200 * (1 + Real.log d) ^ (2/3 : ℝ) * (d : ℝ) ^ (-(1/3) : ℝ)
      = 4200 * b ^ 2 / a := by
    have h1 : (1 + Real.log d) ^ (2/3 : ℝ) = b ^ 2 := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hL]
      norm_num
    rw [h1, Real.rpow_neg hdr.le, ← ha, div_eq_mul_inv]
  rw [hrhs]
  rcases le_or_gt 1 (4200 * b ^ 2 / a) with h | h
  · refine (failProb_limsup_le_one d hd).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h
  have hab : 4200 * b ^ 2 < a := by rwa [div_lt_one ha0] at h
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have ha4200 : 4200 ≤ a := by linarith
  have hd1000 : 1000 ≤ d := by
    have h3 : (4200 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha4200 3
    rw [ha3] at h3
    have : (1000 : ℝ) ≤ d := le_trans (by norm_num) h3
    exact_mod_cast this
  set δ : ℝ := 1858 * b ^ 2 / a with hδ
  have hδ0 : 0 < δ := by
    have : 0 < b := by linarith
    positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ ha0]
    linarith
  refine (failProb_limsup_le_of_gap hd1000 hδ0 hδ1 (by positivity : (0 : ℝ) ≤ 3 / 2 * δ)
    (gap_bound_linear (by omega) hδ0 hδ1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h' := arith_third hb1 hab hδ
  rw [ha3, hb3] at h'
  exact h'

end B301Rate
end
