/- Bridge D3, part 2: the characteristic polynomial behind the pencil, the change of variable
`lam = (z - l)/(z + l)` with multiplicities, and the comparison of moduli. -/
import B301Sharp.BlockTwo

open Matrix Finset B301 Polynomial
open scoped BigOperators Topology

namespace B301Sharp

/-! ### The two conclusions, for a polynomial -/

/-- A simple root in `(0,1)`, strictly larger in modulus than all other roots. For
`p = charpoly A` this is `Good_d`. -/
def GoodPoly (p : ℂ[X]) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ p.rootMultiplicity (r : ℂ) = 1 ∧
    ∀ z : ℂ, p.IsRoot z → z ≠ (r : ℂ) → ‖z‖ < r

/-- The roots of largest modulus are exactly one simple nonreal conjugate pair. For
`p = charpoly A` this is `N_d`. -/
def NonrealPoly (p : ℂ[X]) : Prop :=
  ∃ z₀ : ℂ, z₀.im ≠ 0 ∧ p.rootMultiplicity z₀ = 1 ∧
    ∀ z : ℂ, p.IsRoot z → z ≠ z₀ → z ≠ (starRingEnd ℂ) z₀ → ‖z‖ < ‖z₀‖

variable {d : ℕ}

/-- The characteristic polynomial of `1 - (low W)⁻¹ W`, over `ℂ`. -/
noncomputable def pencilPoly (W : Matrix (Fin d) (Fin d) ℝ) : ℂ[X] :=
  ((1 - (low W)⁻¹ * W).charpoly).map (algebraMap ℝ ℂ)

lemma cx_charpoly (M : Matrix (Fin d) (Fin d) ℝ) :
    M.charpoly.map (algebraMap ℝ ℂ) = (cx M).charpoly :=
  (Matrix.charpoly_map M (algebraMap ℝ ℂ)).symm

lemma cx_det (M : Matrix (Fin d) (Fin d) ℝ) : (cx M).det = ((M.det : ℝ) : ℂ) :=
  ((algebraMap ℝ ℂ).map_det M).symm

lemma isUnit_low_det {W : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, 0 < W i i) :
    IsUnit (low W).det := by
  rw [det_low]
  exact (Finset.prod_pos fun i _ => hdiag i).ne'.isUnit

lemma pencilPoly_isRoot {W : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, 0 < W i i) (lam : ℂ) :
    (pencilPoly W).IsRoot lam ↔ Pencil W lam := by
  unfold pencilPoly
  rw [cx_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun y =>
    and_congr_right fun _ => det_clear_iff _ _ (isUnit_low_det hdiag) lam y

/-- `det (low W) · charpoly(lam) = det ((lam - 1) low W + W)`. -/
lemma det_low_mul_eval {W : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, 0 < W i i) (lam : ℂ) :
    ((low W).det : ℂ) * (pencilPoly W).eval lam = ((lam - 1) • cx (low W) + cx W).det := by
  unfold pencilPoly
  rw [cx_charpoly, Matrix.eval_charpoly, ← cx_det, ← Matrix.det_mul,
    det_clear_inverse _ _ (isUnit_low_det hdiag)]

/-- The same in the variable `z`. -/
lemma det_low_mul_eval_z {W : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, 0 < W i i) (l : ℝ) (z : ℂ)
    (hz : z + (l : ℂ) ≠ 0) :
    ((low W).det : ℂ) * (z + l) ^ d * (pencilPoly W).eval ((z - l) / (z + l)) =
      (z • cx W - cx (Qmat W l)).det := by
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
  rw [← hmat, Matrix.det_smul, Fintype.card_fin, ← det_low_mul_eval hdiag]
  ring

/-! ### Simple roots through the change of variable -/

/-- If `c₁ (z+l)^d p((z-l)/(z+l)) = c₂ q(z)`, a simple root of `q` gives a simple root of `p`. -/
lemma simple_transfer {p q : ℂ[X]} {c₁ c₂ : ℂ} {l : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (d : ℕ)
    (h : ∀ z : ℂ, z + (l : ℂ) ≠ 0 →
      c₁ * (z + l) ^ d * p.eval ((z - l) / (z + l)) = c₂ * q.eval z)
    {z₀ : ℂ} (hz : z₀ + (l : ℂ) ≠ 0) (hq : q.eval z₀ = 0) (hq' : q.derivative.eval z₀ ≠ 0) :
    p.rootMultiplicity ((z₀ - l) / (z₀ + l)) = 1 := by
  let u : ℂ → ℂ := fun z => (z - (l : ℂ)) / (z + (l : ℂ))
  let w : ℂ → ℂ := fun z => c₁ * (z + (l : ℂ)) ^ d
  have hw0 : w z₀ ≠ 0 := mul_ne_zero hc₁ (pow_ne_zero d hz)
  have hroot : p.eval (u z₀) = 0 := by
    have h1 : w z₀ * p.eval (u z₀) = c₂ * q.eval z₀ := h z₀ hz
    rw [hq, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hw0
  have hud : DifferentiableAt ℂ u z₀ :=
    (differentiableAt_id.sub (differentiableAt_const (l : ℂ))).div
      (differentiableAt_id.add (differentiableAt_const (l : ℂ))) hz
  have hwd : DifferentiableAt ℂ w z₀ :=
    (differentiableAt_const c₁).mul
      ((differentiableAt_id.add (differentiableAt_const (l : ℂ))).pow d)
  have hcomp : HasDerivAt (fun z => p.eval (u z))
      (p.derivative.eval (u z₀) * deriv u z₀) z₀ :=
    HasDerivAt.comp z₀ (p.hasDerivAt (u z₀)) hud.hasDerivAt
  have hF : HasDerivAt (fun z => w z * p.eval (u z))
      (deriv w z₀ * p.eval (u z₀) + w z₀ * (p.derivative.eval (u z₀) * deriv u z₀)) z₀ :=
    hwd.hasDerivAt.mul hcomp
  have hG : HasDerivAt (fun z => c₂ * q.eval z) (c₂ * q.derivative.eval z₀) z₀ :=
    (q.hasDerivAt z₀).const_mul c₂
  have hcont : ContinuousAt (fun z : ℂ => z + (l : ℂ)) z₀ :=
    (continuous_id.add continuous_const).continuousAt
  have hev : ∀ᶠ z in 𝓝 z₀, z + (l : ℂ) ≠ 0 := hcont.eventually_ne hz
  have heq : (fun z => c₂ * q.eval z) =ᶠ[𝓝 z₀] fun z => w z * p.eval (u z) := by
    filter_upwards [hev] with z hz'
    exact (h z hz').symm
  have hE := (hF.congr_of_eventuallyEq heq).unique hG
  have hder : p.derivative.eval (u z₀) ≠ 0 := by
    intro h0
    rw [hroot, h0, mul_zero, zero_mul, mul_zero, add_zero] at hE
    exact mul_ne_zero hc₂ hq' hE.symm
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at hder
    exact hder rfl
  change p.rootMultiplicity (u z₀) = 1
  have h1 : 0 < p.rootMultiplicity (u z₀) := (Polynomial.rootMultiplicity_pos hp).2 hroot
  have h2 : ¬ 1 < p.rootMultiplicity (u z₀) := fun h3 =>
    hder ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).1 h3).2
  omega

/-! ### Moduli -/

/-- `|z-l|/|z+l|` is increasing in `(|z|² + l²)/Re z`. -/
lemma mobius_lt_gen {l : ℝ} {z z₀ : ℂ} (hl : 0 < l) (hz : 0 < z.re) (hz₀ : 0 < z₀.re)
    (h : (z.re ^ 2 + z.im ^ 2 + l ^ 2) * z₀.re < (z₀.re ^ 2 + z₀.im ^ 2 + l ^ 2) * z.re) :
    ‖(z - l) / (z + l)‖ < ‖(z₀ - l) / (z₀ + l)‖ := by
  have hne : ∀ y : ℂ, 0 < y.re → y + (l : ℂ) ≠ 0 := by
    intro y hy h0
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
    linarith
  have e1 : ∀ y : ℂ, ‖y - (l : ℂ)‖ ^ 2 = (y.re - l) ^ 2 + y.im ^ 2 := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e2 : ∀ y : ℂ, ‖y + (l : ℂ)‖ ^ 2 = (y.re + l) ^ 2 + y.im ^ 2 := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hp : 0 < ‖z + (l : ℂ)‖ := norm_pos_iff.2 (hne z hz)
  have hp₀ : 0 < ‖z₀ + (l : ℂ)‖ := norm_pos_iff.2 (hne z₀ hz₀)
  rw [norm_div, norm_div, div_lt_div_iff₀ hp hp₀]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) hp.le) ?_
  rw [mul_pow, mul_pow, e1, e2, e1, e2]
  have h1 := mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < 4 * l)
  have h2 : ((z₀.re - l) ^ 2 + z₀.im ^ 2) * ((z.re + l) ^ 2 + z.im ^ 2) -
      ((z.re - l) ^ 2 + z.im ^ 2) * ((z₀.re + l) ^ 2 + z₀.im ^ 2) =
      4 * l * ((z₀.re ^ 2 + z₀.im ^ 2 + l ^ 2) * z.re) -
        4 * l * ((z.re ^ 2 + z.im ^ 2 + l ^ 2) * z₀.re) := by ring
  linarith

/-- The comparison used for all eigenvalues away from the top pair. -/
lemma mobius_lt_of_bounds {l c₁ c₂ : ℝ} {z z₀ : ℂ} (hl : 0 < l) (hz : 0 < z.re)
    (hz₀ : 0 < z₀.re) (h1 : z.im ^ 2 ≤ c₁ * z.re) (h2 : l ^ 2 ≤ c₂ * z.re)
    (h3 : z.re + c₁ + c₂ < z₀.re) : ‖(z - l) / (z + l)‖ < ‖(z₀ - l) / (z₀ + l)‖ := by
  refine mobius_lt_gen hl hz hz₀ ?_
  have h4 : z.re ^ 2 + z.im ^ 2 + l ^ 2 ≤ (z.re + c₁ + c₂) * z.re := by
    have e : (z.re + c₁ + c₂) * z.re = z.re ^ 2 + c₁ * z.re + c₂ * z.re := by ring
    rw [e]
    linarith
  have h5 : (z.re + c₁ + c₂) * z.re < z₀.re * z.re := mul_lt_mul_of_pos_right h3 hz
  have h6 : (z.re ^ 2 + z.im ^ 2 + l ^ 2) * z₀.re < z₀.re * z.re * z₀.re :=
    mul_lt_mul_of_pos_right (h4.trans_lt h5) hz₀
  have h7 : 0 ≤ (z₀.im ^ 2 + l ^ 2) * z.re :=
    mul_nonneg (add_nonneg (sq_nonneg z₀.im) (sq_nonneg l)) hz.le
  have e : (z₀.re ^ 2 + z₀.im ^ 2 + l ^ 2) * z.re =
      z₀.re * z.re * z₀.re + (z₀.im ^ 2 + l ^ 2) * z.re := by ring
  rw [e]
  linarith

/-- For real `z₂ < z₁` with `l² < z₁ z₂` the larger one wins. -/
lemma mobius_lt_real {l z₁ z₂ : ℝ} (hl : 0 < l) (h2 : 0 < z₂) (h12 : z₂ < z₁)
    (h : l ^ 2 < z₁ * z₂) :
    ‖((z₂ : ℂ) - l) / ((z₂ : ℂ) + l)‖ < ‖((z₁ : ℂ) - l) / ((z₁ : ℂ) + l)‖ := by
  refine mobius_lt_gen hl (by rw [Complex.ofReal_re]; exact h2)
    (by rw [Complex.ofReal_re]; exact h2.trans h12) ?_
  rw [Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
  have h3 := mul_pos (sub_pos.2 h12) (sub_pos.2 h)
  have e : (z₁ - z₂) * (z₁ * z₂ - l ^ 2) =
      (z₁ ^ 2 + 0 ^ 2 + l ^ 2) * z₂ - (z₂ ^ 2 + 0 ^ 2 + l ^ 2) * z₁ := by ring
  linarith

/-- The change of variable keeps nonreal numbers nonreal. -/
lemma mobius_im_ne {l : ℝ} {z : ℂ} (hl : 0 < l) (hz : z + (l : ℂ) ≠ 0) (him : z.im ≠ 0) :
    ((z - l) / (z + l)).im ≠ 0 := by
  intro h0
  have h1 : (z - l) / (z + l) * (z + l) = z - l := div_mul_cancel₀ _ hz
  set q := (z - (l : ℂ)) / (z + (l : ℂ)) with hq
  have hre := congrArg Complex.re h1
  have him' := congrArg Complex.im h1
  rw [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, h0] at hre
  rw [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, h0] at him'
  have h2 : q.re = 1 := by
    have h3 : (q.re - 1) * z.im = 0 := by linear_combination him'
    linarith [(mul_eq_zero.1 h3).resolve_right him]
  rw [h2] at hre
  linarith

lemma mobius_conj (l : ℝ) (z : ℂ) :
    ((starRingEnd ℂ) z - l) / ((starRingEnd ℂ) z + l) = (starRingEnd ℂ) ((z - l) / (z + l)) := by
  rw [map_div₀, map_sub, map_add, Complex.conj_ofReal]

/-! ### Real 2 x 2 matrices -/

lemma eval_charpoly_two (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (M.charpoly.map (algebraMap ℝ ℂ)).eval z =
      z ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * z + ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.coe_algebraMap]

lemma eval_derivative_charpoly_two (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (M.charpoly.map (algebraMap ℝ ℂ)).derivative.eval z =
      2 * z - ((M 0 0 + M 1 1 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * z +
      ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ))
      ((2 : ℕ) * z ^ (2 - 1) - ((M 0 0 + M 1 1 : ℝ) : ℂ) * 1) z :=
    ((hasDerivAt_pow 2 z).sub ((hasDerivAt_id' z).const_mul ((M 0 0 + M 1 1 : ℝ) : ℂ))).add_const _
  have h2 := (M.charpoly.map (algebraMap ℝ ℂ)).hasDerivAt z
  have h3 : (fun z : ℂ => (M.charpoly.map (algebraMap ℝ ℂ)).eval z) =
      fun z : ℂ => z ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * z +
        ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) := funext fun z => eval_charpoly_two M z
  rw [h3] at h2
  have h4 := h2.unique h1
  rw [h4]
  norm_num

/-- Derivative of a product at a root of the first factor. -/
lemma derivative_mul_ne {p q : ℂ[X]} {z : ℂ} (hp : p.eval z = 0) (hp' : p.derivative.eval z ≠ 0)
    (hq : q.eval z ≠ 0) : (p * q).derivative.eval z ≠ 0 := by
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    hp, zero_mul, add_zero]
  exact mul_ne_zero hp' hq

end B301Sharp

#check @B301Sharp.simple_transfer
#print axioms B301Sharp.det_low_mul_eval_z
#print axioms B301Sharp.simple_transfer
#print axioms B301Sharp.mobius_lt_of_bounds
#print axioms B301Sharp.eval_derivative_charpoly_two
