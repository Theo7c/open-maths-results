import Mathlib

/-! General tools: intertwining for the functional calculus, quadratic forms, integral formula. -/

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- `X ^ p` by real functional calculus. -/
noncomputable def pw (p : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => x ^ p) X

lemma cont (f : ℝ → ℝ) (X : Matrix n n ℂ) : ContinuousOn f (spectrum ℝ X) :=
  (Matrix.finite_real_spectrum (A := X)).continuousOn f

lemma spec_nonneg {X : Matrix n n ℂ} (hX : X.PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ X) : 0 ≤ x := by
  rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx; exact hX.eigenvalues_nonneg i

/-- One polynomial does the functional calculus for two matrices. -/
lemma exists_poly (f : ℝ → ℝ) {X : Matrix n n ℂ} {Y : Matrix m m ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    ∃ p : Polynomial ℝ, cfc f X = Polynomial.aeval X p ∧ cfc f Y = Polynomial.aeval Y p := by
  classical
  let S : Finset ℝ := (Matrix.finite_real_spectrum (A := X)).toFinset ∪ (Matrix.finite_real_spectrum (A := Y)).toFinset
  have key : ∀ x ∈ S, (Lagrange.interpolate S id f).eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) hx
  refine ⟨Lagrange.interpolate S id f, ?_, ?_⟩
  · rw [← cfc_polynomial (R := ℝ) _ X hX]
    exact cfc_congr fun x hx => (key x (by simp [S, hx])).symm
  · rw [← cfc_polynomial (R := ℝ) _ Y hY]
    exact cfc_congr fun x hx => (key x (by simp [S, hx])).symm

lemma intertwine (f : ℝ → ℝ) {X : Matrix n n ℂ} {Y : Matrix m m ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (G : Matrix m n ℂ) (h : G * X = Y * G) :
    G * cfc f X = cfc f Y * G := by
  obtain ⟨p, h1, h2⟩ := exists_poly f hX hY
  rw [h1, h2]
  have pow : ∀ k : ℕ, G * X ^ k = Y ^ k * G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_succ]
  simp only [Polynomial.aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, pow]

lemma cfc_transpose (f : ℝ → ℝ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    cfc f Xᵀ = (cfc f X)ᵀ := by
  obtain ⟨p, h1, h2⟩ := exists_poly f hX hX.transpose
  rw [h1, h2]
  simp only [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow]

lemma cfc_herm (f : ℝ → ℝ) (X : Matrix n n ℂ) : (cfc f X).IsHermitian := cfc_predicate f X

lemma pw_psd (p : ℝ) {X : Matrix n n ℂ} (hX : X.PosSemidef) : (pw p X).PosSemidef := by
  rw [← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x hx => Real.rpow_nonneg (spec_nonneg hX hx) p

/-- Real quadratic form. -/
noncomputable def qf (X : Matrix n n ℂ) (x : n → ℂ) : ℝ := (star x ⬝ᵥ (X *ᵥ x)).re

lemma le_of_qf {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : ∀ x, qf X x ≤ qf Y x) : X ≤ Y := by
  rw [Matrix.le_iff]
  refine .of_dotProduct_mulVec_nonneg (hY.sub hX) fun x => ?_
  have him := (hY.sub hX).im_star_dotProduct_mulVec_self x
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  have := h x
  simp only [qf] at this
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]; linarith

lemma qf_mono {X Y : Matrix n n ℂ} (h : X ≤ Y) (x : n → ℂ) : qf X x ≤ qf Y x := by
  have := (Matrix.le_iff.1 h).re_dotProduct_nonneg x
  rw [sub_mulVec, dotProduct_sub] at this
  simp only [qf]; simpa using this

/-- The quadratic form of `f(X)` is a finite positive combination of values of `f` on the spectrum. -/
lemma qf_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (x : n → ℂ) :
    ∃ d : n → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ f : ℝ → ℝ, qf (cfc f X) x = ∑ i, d i * f (hX.eigenvalues i) := by
  let U : Matrix n n ℂ := hX.eigenvectorUnitary
  refine ⟨fun i => Complex.normSq ((Uᴴ *ᵥ x) i), fun i => Complex.normSq_nonneg _, fun f => ?_⟩
  have h1 : cfc f X = U * diagonal (fun i => ((f (hX.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hX.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have h2 : star x ⬝ᵥ (cfc f X *ᵥ x) =
      ∑ i, ((Complex.normSq ((Uᴴ *ᵥ x) i) * f (hX.eigenvalues i) : ℝ) : ℂ) := by
    rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, show star x ᵥ* U = star (Uᴴ *ᵥ x) by rw [star_mulVec, conjTranspose_conjTranspose]]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [← Complex.mul_conj]; simp only [Complex.star_def]; ring
  rw [qf, h2, ← Complex.ofReal_sum, Complex.ofReal_re]

/-! Calculus rules without continuity side conditions (the spectrum is finite). -/

lemma fc_mul (f g : ℝ → ℝ) (X : Matrix n n ℂ) : cfc f X * cfc g X = cfc (fun x => f x * g x) X :=
  (cfc_mul f g X (cont f X) (cont g X)).symm
lemma fc_add (f g : ℝ → ℝ) (X : Matrix n n ℂ) : cfc f X + cfc g X = cfc (fun x => f x + g x) X :=
  (cfc_add X f g (cont f X) (cont g X)).symm
lemma fc_sub (f g : ℝ → ℝ) (X : Matrix n n ℂ) : cfc f X - cfc g X = cfc (fun x => f x - g x) X :=
  (cfc_sub f g X (cont f X) (cont g X)).symm
lemma fc_smul (c : ℝ) (f : ℝ → ℝ) (X : Matrix n n ℂ) : c • cfc f X = cfc (fun x => c * f x) X :=
  (cfc_const_mul c f X (cont f X)).symm
lemma fc_const (c : ℝ) {X : Matrix n n ℂ} (hX : X.IsHermitian) : cfc (fun _ => c) X = c • 1 := by
  rw [cfc_const c X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
lemma fc_id {X : Matrix n n ℂ} (hX : X.IsHermitian) : cfc (fun x : ℝ => x) X = X := cfc_id' ℝ X hX.isSelfAdjoint
lemma fc_mono {f g : ℝ → ℝ} {X : Matrix n n ℂ} (h : ∀ x ∈ spectrum ℝ X, f x ≤ g x) :
    cfc f X ≤ cfc g X := cfc_mono h (cont f X) (cont g X)
lemma fc_nonneg {f : ℝ → ℝ} {X : Matrix n n ℂ} (h : ∀ x ∈ spectrum ℝ X, 0 ≤ f x) :
    0 ≤ cfc f X := cfc_nonneg h
lemma fc_congr {f g : ℝ → ℝ} {X : Matrix n n ℂ} (h : ∀ x ∈ spectrum ℝ X, f x = g x) :
    cfc f X = cfc g X := cfc_congr h

lemma spec_le {X : Matrix n n ℂ} (hX : X.IsHermitian) {c : ℝ} (h : X ≤ c • 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ X) : x ≤ c := by
  have := (cfc_le_algebraMap_iff (fun x : ℝ => x) c X (cont _ X) hX.isSelfAdjoint).1
    (by rw [fc_id hX, Algebra.algebraMap_eq_smul_one]; exact h)
  exact this x hx

lemma le_of_spec {X : Matrix n n ℂ} (hX : X.IsHermitian) {c : ℝ}
    (h : ∀ x ∈ spectrum ℝ X, x ≤ c) : X ≤ c • 1 := by
  conv_lhs => rw [← fc_id hX]
  rw [← fc_const c hX]; exact fc_mono h

lemma tr_eig {X : Matrix n n ℂ} (hX : X.IsHermitian) : X.trace.re = ∑ i, hX.eigenvalues i := by
  rw [hX.trace_eq_sum_eigenvalues]; simp

lemma le_tr {X : Matrix n n ℂ} (hX : X.PosSemidef) : X ≤ X.trace.re • 1 := by
  refine le_of_spec hX.1 fun x hx => ?_
  rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [tr_eig hX.1]
  exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- `L f` is a finite real combination of values of `f` at nonnegative points. -/
def Comb (L : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ l : List (ℝ × ℝ), (∀ p ∈ l, 0 ≤ p.2) ∧ ∀ f, L f = (l.map fun p => p.1 * f p.2).sum

lemma Comb.add {L M : (ℝ → ℝ) → ℝ} (hL : Comb L) (hM : Comb M) : Comb fun f => L f + M f := by
  obtain ⟨l, h1, h2⟩ := hL; obtain ⟨k, h3, h4⟩ := hM
  refine ⟨l ++ k, fun p hp => (List.mem_append.1 hp).elim (h1 p) (h3 p), fun f => ?_⟩
  simp [h2, h4]

lemma Comb.smul {L : (ℝ → ℝ) → ℝ} (hL : Comb L) (c : ℝ) : Comb fun f => c * L f := by
  obtain ⟨l, h1, h2⟩ := hL
  refine ⟨l.map fun p => (c * p.1, p.2), ?_, fun f => ?_⟩
  · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h1 q hq
  · change c * L f = _
    rw [h2, ← List.sum_map_mul_left, List.map_map]; congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]; ring

lemma Comb.sub {L M : (ℝ → ℝ) → ℝ} (hL : Comb L) (hM : Comb M) : Comb fun f => L f - M f := by
  have := hL.add (hM.smul (-1)); simpa [sub_eq_add_neg] using this

lemma Comb.eval {x : ℝ} (hx : 0 ≤ x) : Comb fun f => f x :=
  ⟨[(1, x)], by simpa using hx, fun f => by simp⟩

lemma comb_qf {X : Matrix n n ℂ} (hX : X.PosSemidef) (x : n → ℂ) :
    Comb fun f => qf (cfc f X) x := by
  obtain ⟨d, -, h⟩ := qf_cfc hX.1 x
  refine ⟨Finset.univ.toList.map fun i => (d i, hX.1.eigenvalues i), ?_, fun f => ?_⟩
  · intro p hp; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact hX.eigenvalues_nonneg i
  · change qf (cfc f X) x = _
    rw [h, List.map_map]; exact (Finset.sum_map_toList _ _).symm

/-- Positivity for all `x^k · x/(x+l)` gives positivity for `x^(k+s)`, `0 < s < 1`. -/
lemma Comb.integral {L : (ℝ → ℝ) → ℝ} (hL : Comb L) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : ∀ l : ℝ, 0 < l → 0 ≤ L fun x => x ^ k * (x / (x + l))) :
    0 ≤ L fun x => x ^ ((k : ℝ) + s) := by
  obtain ⟨l, h1, h2⟩ := hL
  set C := ∫ t in Ioi 0, Real.rpowIntegrand₀₁ s t 1 with hC
  have hCpos : 0 < C := Real.integral_rpowIntegrand₀₁_one_pos hs
  have key : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      IntegrableOn (fun t => (l.map fun p => p.1 * (p.2 ^ k * Real.rpowIntegrand₀₁ s t p.2)).sum)
        (Ioi 0) ∧
      (l.map fun p => p.1 * p.2 ^ ((k : ℝ) + s)).sum = C⁻¹ * ∫ t in Ioi 0,
        (l.map fun p => p.1 * (p.2 ^ k * Real.rpowIntegrand₀₁ s t p.2)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hl
      obtain ⟨i1, i2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hp : 0 ≤ p.2 := hl p List.mem_cons_self
      have i3 : IntegrableOn (fun t => p.1 * (p.2 ^ k * Real.rpowIntegrand₀₁ s t p.2)) (Ioi 0) :=
        ((Real.integrableOn_rpowIntegrand₀₁_Ioi hs hp).const_mul _).const_mul _
      constructor
      · simp only [List.map_cons, List.sum_cons]; exact i3.add i1
      · simp only [List.map_cons, List.sum_cons]
        rw [integral_add i3 i1, mul_add, ← i2, integral_const_mul, integral_const_mul,
          Real.rpow_add_of_nonneg hp (Nat.cast_nonneg k) hs.1.le, Real.rpow_natCast,
          Real.rpow_eq_const_mul_integral hs hp]
        ring
  rw [h2, (key l h1).2]
  refine mul_nonneg (inv_nonneg.2 hCpos.le) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht : 0 < t := ht
  have := mul_nonneg (Real.rpow_nonneg ht.le (s - 1)) (h t ht)
  rw [h2, ← List.sum_map_mul_left] at this
  convert this using 2
  refine List.map_congr_left fun p hp => ?_
  have hp := h1 p hp
  rw [Real.rpowIntegrand₀₁, Real.rpow_sub_one ht.ne']
  have : t + p.2 ≠ 0 := by positivity
  have : p.2 + t ≠ 0 := by positivity
  field_simp; ring

/-- Two families at once: powers `1 + s` and `s` with the same `s`. -/
lemma Comb.integral₂ {L M : (ℝ → ℝ) → ℝ} (hL : Comb L) (hM : Comb M) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : ∀ l : ℝ, 0 < l → 0 ≤ (L fun x => x ^ 1 * (x / (x + l))) + M fun x => x / (x + l)) :
    0 ≤ (L fun x => x ^ (1 + s)) + M fun x => x ^ s := by
  -- `f ↦ L (x f)` is again a combination
  have hL' : Comb fun f => L fun x => x * f x := by
    obtain ⟨l, h1, h2⟩ := hL
    refine ⟨l.map fun p => (p.1 * p.2, p.2), ?_, fun f => ?_⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h1 q hq
    · change L (fun x => x * f x) = _
      rw [h2, List.map_map]; congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp]; ring
  have := (hL'.add hM).integral 0 hs (fun l hl => by simpa using h l hl)
  simp only [Nat.cast_zero, zero_add] at this
  have e : (L fun x => x ^ (1 + s)) = L fun x => x * x ^ s := by
    obtain ⟨l, h1, h2⟩ := hL
    rw [h2, h2]; congr 1
    refine List.map_congr_left fun p hp => ?_
    rw [Real.rpow_add_of_nonneg (h1 p hp) zero_le_one hs.1.le, Real.rpow_one]
  rw [e]; exact this

end TSALLIS
