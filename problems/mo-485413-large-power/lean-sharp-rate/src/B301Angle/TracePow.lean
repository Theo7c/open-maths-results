/- For E4 and E5: the trace of `A^s` is the sum of the `s`-th powers of the roots of the
characteristic polynomial, with multiplicity, and hence the asymptotics of `tr A^s - ‖A^s‖²`
relative to `r^s` when the largest modulus is `r < 1`. -/
import B301.LargePower

open Filter Topology Polynomial Matrix
open B301

namespace B301Angle

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma det_aeval_mul (B : Matrix n n ℂ) {p q : ℂ[X]}
    (hp : (aeval B p).det = (B.charpoly.roots.map fun z => p.eval z).prod)
    (hq : (aeval B q).det = (B.charpoly.roots.map fun z => q.eval z).prod) :
    (aeval B (p * q)).det = (B.charpoly.roots.map fun z => (p * q).eval z).prod := by
  rw [map_mul, Matrix.det_mul, hp, hq, ← Multiset.prod_map_mul]
  simp only [eval_mul]

lemma card_roots_charpoly (B : Matrix n n ℂ) :
    Multiset.card B.charpoly.roots = Fintype.card n := by
  rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim]

lemma det_aeval_C (B : Matrix n n ℂ) (a : ℂ) :
    (aeval B (C a)).det = (B.charpoly.roots.map fun z => (C a).eval z).prod := by
  have h : aeval B (C a) = Matrix.diagonal fun _ : n => a := by
    rw [aeval_C]
    rfl
  rw [h, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  simp only [eval_C]
  rw [Multiset.map_const', Multiset.prod_replicate, card_roots_charpoly]

lemma det_aeval_C_sub_X (B : Matrix n n ℂ) (a : ℂ) :
    (aeval B (C a - X)).det = (B.charpoly.roots.map fun z => (C a - X).eval z).prod := by
  have h : aeval B (C a - X) = Matrix.scalar n a - B := by
    rw [map_sub, aeval_C, aeval_X]
    rfl
  rw [h, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits B.charpoly).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic B)]
  simp only [eval_sub, eval_C, eval_X]

/-- The determinant of a polynomial in `B` is the product of its values at the eigenvalues. -/
lemma det_aeval (B : Matrix n n ℂ) (q : ℂ[X]) :
    (aeval B q).det = (B.charpoly.roots.map fun z => q.eval z).prod := by
  have hX : ∀ a : ℂ, (aeval B (X - C a)).det =
      (B.charpoly.roots.map fun z => (X - C a).eval z).prod := by
    intro a
    have h : (X - C a : ℂ[X]) = C (-1) * (C a - X) := by
      rw [C_neg, C_1]
      ring
    rw [h]
    exact det_aeval_mul B (det_aeval_C B _) (det_aeval_C_sub_X B a)
  have hprod : ∀ m : Multiset ℂ, (aeval B (m.map fun a => X - C a).prod).det =
      (B.charpoly.roots.map fun z => ((m.map fun a => X - C a).prod).eval z).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1]
      exact det_aeval_C B 1
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact det_aeval_mul B (hX a) ih
  rw [(IsAlgClosed.splits q).eq_prod_roots]
  exact det_aeval_mul B (det_aeval_C B _) (hprod _)

/-- The eigenvalues of `B^s`, with multiplicity, are the `s`-th powers of those of `B`. -/
theorem charpoly_pow_roots (B : Matrix n n ℂ) (s : ℕ) :
    (B ^ s).charpoly.roots = B.charpoly.roots.map fun z => z ^ s := by
  have h : (B ^ s).charpoly = ((B.charpoly.roots.map fun z => z ^ s).map fun a => X - C a).prod := by
    refine Polynomial.funext fun a => ?_
    have h1 : Matrix.scalar n a - B ^ s = aeval B (C a - X ^ s) := by
      rw [map_sub, aeval_C, map_pow, aeval_X]
      rfl
    rw [Matrix.eval_charpoly, h1, det_aeval, eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp_apply, eval_sub, eval_C, eval_X, eval_pow]
  rw [h, roots_multiset_prod_X_sub_C]

theorem trace_pow_eq (B : Matrix n n ℂ) (s : ℕ) :
    (B ^ s).trace = (B.charpoly.roots.map fun z => z ^ s).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow_roots]

/-- Roots of modulus below `r` do not count at scale `r^s`. -/
lemma small_sum {r : ℝ} (hr : 0 < r) (m : Multiset ℂ) (h : ∀ z ∈ m, ‖z‖ < r) :
    Tendsto (fun s : ℕ => (m.map fun z => z ^ s).sum / (r : ℂ) ^ s) atTop (𝓝 0) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h1 : Tendsto (fun s : ℕ => (a / (r : ℂ)) ^ s) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact h a (Multiset.mem_cons_self a m)
    have h2 := h1.add (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))
    rw [add_zero] at h2
    refine h2.congr fun s => ?_
    rw [Multiset.map_cons, Multiset.sum_cons, add_div, div_pow]

open scoped Matrix.Norms.Frobenius in
/-- If all eigenvalues have modulus at most `r < 1`, then `‖A^s‖² = o(r^s)`. -/
lemma small_frob (A : Matrix n n ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : ∀ z ∈ spectrum ℂ (cx A), ‖z‖ ≤ r) :
    Tendsto (fun s : ℕ => (∑ i, ∑ j, (A ^ s) i j ^ 2) / r ^ s) atTop (𝓝 0) := by
  obtain ⟨c, hrc, hc⟩ := exists_between ((Real.lt_sqrt hr.le).2 (by nlinarith : r ^ 2 < r))
  have hc0 : 0 < c := hr.trans hrc
  have hc2 : c ^ 2 < r := (Real.lt_sqrt hc0.le).1 hc
  have hG := eventually_norm_pow_le (cx A) ⟨r, hr.le⟩ ⟨c, hc0.le⟩ hrc
    fun z hz => by change ‖z‖ ≤ r; exact h z hz
  have t1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := c ^ 2 / r)
    (by positivity) ((div_lt_one hr).2 hc2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t1
    (Eventually.of_forall fun s => by positivity) ?_
  filter_upwards [hG] with s hs
  have hs' : ‖cx A ^ s‖ ≤ c ^ s := hs
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hr s).le
  rw [← frobenius_sq_cx, cx_pow, ← pow_mul, mul_comm 2 s, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hs' 2

/-- **Asymptotics.** Split the eigenvalues as `M + m`, with `m` strictly below the largest modulus
`r`. Then `tr A^s - ‖A^s‖² = Re ∑_{z ∈ M} z^s + o(r^s)`. -/
theorem trace_sub_frob (A : Matrix n n ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (M m : Multiset ℂ)
    (hroots : (cx A).charpoly.roots = M + m) (hM : ∀ z ∈ M, ‖z‖ ≤ r) (hm : ∀ z ∈ m, ‖z‖ < r) :
    Tendsto (fun s : ℕ => ((A ^ s).trace - ∑ i, ∑ j, (A ^ s) i j ^ 2
      - (M.map fun z => z ^ s).sum.re) / r ^ s) atTop (𝓝 0) := by
  have h1 : ∀ z ∈ spectrum ℂ (cx A), ‖z‖ ≤ r := by
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← mem_roots (Matrix.charpoly_monic (cx A)).ne_zero, hroots, Multiset.mem_add] at hz
    exact hz.elim (hM z) fun h => (hm z h).le
  have h2 := (Complex.continuous_re.tendsto _).comp (small_sum hr m hm)
  have h3 := h2.sub (small_frob A hr hr1 h1)
  rw [Complex.zero_re, sub_zero] at h3
  refine h3.congr fun s => ?_
  have h4 : (A ^ s).trace = (M.map fun z => z ^ s).sum.re + (m.map fun z => z ^ s).sum.re := by
    have h := trace_pow_eq (cx A) s
    rw [← cx_pow, trace_cx, hroots, Multiset.map_add, Multiset.sum_add] at h
    rw [← Complex.add_re, ← h, Complex.ofReal_re]
  have h5 : ((m.map fun z => z ^ s).sum / (r : ℂ) ^ s).re = (m.map fun z => z ^ s).sum.re / r ^ s := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  simp only [Function.comp_apply]
  rw [h5, h4, ← sub_div]
  congr 1
  ring

end B301Angle

#print axioms B301Angle.trace_pow_eq
#print axioms B301Angle.trace_sub_frob
