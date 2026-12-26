/-
`mo-485413-large-power`: the iterated limit of the failure probability is zero.
AI-assisted proof. PRIVATE DRAFT, not submitted. Generated from B301/*.lean by concatenation.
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
end -- noncomputable section
end -- LargePower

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
end -- noncomputable section
end -- Deterministic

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
end -- ProbLaw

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
end -- ProbResolvent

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
    · rw [pg_invM_eq_zero hx, Matrix.zero_apply, inv_zero] at ha'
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
end -- ProbGap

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
end -- ProbMoments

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
end -- Final

theorem OMA.solution : type_of% @OMA.S_mo_485413_large_power.main :=
  B301.main_proved
