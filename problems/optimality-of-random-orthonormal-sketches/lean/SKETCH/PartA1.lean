import SKETCH.Haar
import SKETCH.Common

/-! Conjecture 7.1(a): sketch-and-solve. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SKETCH
set_option linter.unusedSectionVars false

section
variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p : ℕ}

/-- The matrix with the vector `(x, z)` in column `p₀` and zeros elsewhere. -/
def pad (p₀ : Fin p) (x : ι → 𝕜) (z : κ → 𝕜) : Matrix (ι ⊕ κ) (Fin p) 𝕜 :=
  Matrix.of fun i c => if c = p₀ then Sum.elim x z i else 0

/-- The inclusion of the first block. -/
def inc (𝕜 : Type) [RCLike 𝕜] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    Matrix (ι ⊕ κ) ι 𝕜 := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜).submatrix id Sum.inl

/-- The matrix with column `p₀` equal to `x` and zeros elsewhere. -/
def vecAt (p₀ : Fin p) (x : ι → 𝕜) : Matrix ι (Fin p) 𝕜 :=
  Matrix.of fun a c => if c = p₀ then x a else 0

theorem inc_iso : (inc 𝕜 ι κ)ᴴ * inc 𝕜 ι κ = 1 := by
  ext a b; simp [inc, mul_apply, one_apply]

theorem inc_mul_inl (M : Matrix ι (Fin p) 𝕜) (a : ι) (c) :
    ((inc 𝕜 ι κ) * M) (Sum.inl a) c = M a c := by simp [inc, mul_apply, one_apply]

theorem inc_mul_inr (M : Matrix ι (Fin p) 𝕜) (b : κ) (c) :
    ((inc 𝕜 ι κ) * M) (Sum.inr b) c = 0 := by simp [inc, mul_apply, one_apply]

theorem loss_lower (p₀ : Fin p) (x : ι → 𝕜) (z : κ → 𝕜) (hz : ∑ b, ‖z b‖ ^ 2 = 1)
    (M : Matrix ι (Fin p) 𝕜) :
    1 + ∑ a, ‖x a - M a p₀‖ ^ 2 ≤ frobSq (pad p₀ x z - inc 𝕜 ι κ * M) := by
  rw [frobSq, Fintype.sum_sum_type, add_comm]
  refine add_le_add (Finset.sum_le_sum fun a _ => ?_) ?_
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun c => ‖(pad p₀ x z - inc 𝕜 ι κ * M) (Sum.inl a) c‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ p₀))
    simp [pad, inc_mul_inl]
  · rw [← hz]
    refine Finset.sum_le_sum fun b _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun c => ‖(pad p₀ x z - inc 𝕜 ι κ * M) (Sum.inr b) c‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ p₀))
    simp [pad, inc_mul_inr]

theorem loss_best (p₀ : Fin p) (x : ι → 𝕜) (z : κ → 𝕜) (hz : ∑ b, ‖z b‖ ^ 2 = 1) :
    frobSq (pad p₀ x z - inc 𝕜 ι κ * vecAt p₀ x) = 1 := by
  rw [frobSq, Fintype.sum_sum_type, ← hz]
  have h1 : ∀ a c, (pad p₀ x z - inc 𝕜 ι κ * vecAt p₀ x)
      (Sum.inl a) c = 0 := by
    intro a c; rw [Matrix.sub_apply, inc_mul_inl]; simp [pad, vecAt]
  have h2 : ∀ b c, ‖(pad p₀ x z - inc 𝕜 ι κ * vecAt p₀ x)
      (Sum.inr b) c‖ ^ 2 = if c = p₀ then ‖z b‖ ^ 2 else 0 := by
    intro b c; rw [Matrix.sub_apply, inc_mul_inr]; by_cases h : c = p₀ <;> simp [pad, h]
  simp only [h1, h2]
  simp

/-- The shift `δ` attached to column `j` of `S`. -/
noncomputable def shift {pc : ℕ} (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (j : κ) (S : unitaryGroup κ 𝕜) :
    EuclideanSpace 𝕜 ι :=
  toLp 2 fun a => -2 * (top B * ((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1) a j

theorem col_unit (S : unitaryGroup κ 𝕜) (j : κ) : ∑ b, ‖S.1 b j‖ ^ 2 = 1 := by
  have h := ((orth_cols S.1).1 (mem_unitaryGroup_iff'.1 S.2)).1 j
  have h2 := EuclideanSpace.norm_sq_eq (toLp 2 fun i => S.1 i j : EuclideanSpace 𝕜 κ)
  rw [h] at h2
  simpa using h2.symm

/-- The reflection changes the input by an element of the range of `B`. -/
theorem pad_diff {pc : ℕ} (p₀ : Fin p) (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (j : κ)
    (S : unitaryGroup κ 𝕜) (x : EuclideanSpace 𝕜 ι) :
    pad p₀ (ofLp (x + shift B j S)) (fun b => (refl (bot B) * S).1 b j) =
      pad p₀ (ofLp x) (fun b => S.1 b j) + B * Matrix.of fun i c => if c = p₀ then
        -2 * (((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1) i j else 0 := by
  ext i c
  by_cases hc : c = p₀
  swap
  · simp [pad, hc, mul_apply]
  have hB : ∀ i, (B * Matrix.of fun i c => if c = p₀ then
        -2 * (((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1) i j else 0) i c =
        -2 * (B * (((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1)) i j := by
    intro i
    rw [mul_apply, mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [of_apply, hc, ite_true]; ring
  rw [Matrix.add_apply, hB]
  rcases i with a | b
  · have : (B * (((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1)) (Sum.inl a) j =
        (top B * ((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1) a j := by
      rw [Matrix.mul_assoc (top B), Matrix.mul_assoc (top B)]; rfl
    rw [this]
    simp [pad, hc, shift]
  · have : (B * (((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1)) (Sum.inr b) j =
        (prj (bot B) * S.1) b j := by
      rw [prj, Matrix.mul_assoc (bot B), Matrix.mul_assoc (bot B)]; rfl
    rw [this]
    have h2 : (refl (bot B) * S).1 = S.1 - (prj (bot B) * S.1 + prj (bot B) * S.1) := by
      change (1 - (prj (bot B) + prj (bot B))) * S.1 = _
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul]
    simp only [pad, of_apply, hc, ite_true, Sum.elim_inr, h2, Matrix.sub_apply, Matrix.add_apply]
    ring

theorem shift_sum {pc : ℕ} (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (S : unitaryGroup κ 𝕜) :
    ∑ j, ‖shift B j S‖ ^ 2 / 4 = chi B := by
  have h1 : ∀ j, ‖shift B j S‖ ^ 2 / 4 =
      ∑ a, ‖(top B * ((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ * S.1) a j‖ ^ 2 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [shift, norm_mul, norm_neg, RCLike.norm_ofNat]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 := frobSq_mul_unitary (S.1)ᴴ (by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.1 S.2)
    (top B * ((bot B)ᴴ * bot B)⁻¹ * (bot B)ᴴ)
  rw [conjTranspose_conjTranspose] at h2
  change frobSq _ = _
  rw [h2, ← frobSq_conjTranspose, conjTranspose_mul, conjTranspose_mul, gram_inv_star,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc, frob_quot]
  rfl

theorem meas_pad {X : Type*} [MeasurableSpace X] (p₀ : Fin p) {x : X → ι → 𝕜} {z : X → κ → 𝕜}
    (hx : ∀ a, Measurable fun t => x t a) (hz : ∀ b, Measurable fun t => z t b) :
    Measurable fun t => pad p₀ (x t) (z t) := by
  refine Measurable.of_eval_matrix _ fun i c => ?_
  by_cases hc : c = p₀
  · rcases i with a | b
    · simpa [pad, hc] using hx a
    · simpa [pad, hc] using hz b
  · simp [pad, hc]

end

section main
variable {𝕜 : Type} [RCLike 𝕜] {n l r m d p : ℕ} {Θ : Type*} [MeasurableSpace Θ]

/-- Parameters of the prior. -/
abbrev XA (𝕜 : Type) [RCLike 𝕜] (r m : ℕ) : Type :=
  unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜 × EuclideanSpace 𝕜 (Fin r)

variable (J : Matrix (Fin n) (Fin r ⊕ Fin m) 𝕜) (K : Matrix (Fin d) (Fin r) 𝕜) (p₀ : Fin p)

def AA (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜) : Matrix (Fin n) (Fin d) 𝕜 := (J * V.1 * inc 𝕜 (Fin r) (Fin m)) * Kᴴ

def BB (j : Fin m) (x : XA 𝕜 r m) : Matrix (Fin n) (Fin p) 𝕜 :=
  J * x.1.1 * pad p₀ (ofLp x.2.2) (fun b => x.2.1.1 b j)

variable (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜)
  (ALG : Θ → Matrix (Fin l) (Fin d) 𝕜 → Matrix (Fin l) (Fin p) 𝕜 → Matrix (Fin d) (Fin p) 𝕜)

noncomputable def lossA (j : Fin m) (t : Θ × XA 𝕜 r m) : ℝ≥0∞ :=
  ENNReal.ofReal (frobSq (BB J p₀ j t.2 - AA J K t.2.1 *
    ALG t.1 ((Ω t.1)ᴴ * AA J K t.2.1) ((Ω t.1)ᴴ * BB J p₀ j t.2)))

theorem lossA_meas (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin l) (Fin d) 𝕜 × Matrix (Fin l) (Fin p) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (j : Fin m) : Measurable (lossA J K p₀ Ω ALG j) := by
  have hV : Measurable fun t : Θ × XA 𝕜 r m => t.2.1.1 := meas_unitary.comp (by fun_prop)
  have hS : Measurable fun t : Θ × XA 𝕜 r m => t.2.2.1.1 := meas_unitary.comp (by fun_prop)
  have h1 : Measurable fun t : Θ × XA 𝕜 r m => AA J K t.2.1 :=
    meas_mul (meas_mul (meas_mul measurable_const hV) measurable_const) measurable_const
  have h2 : Measurable fun t : Θ × XA 𝕜 r m => BB J p₀ j t.2 :=
    meas_mul (meas_mul measurable_const hV)
      (meas_pad p₀ (fun a => by fun_prop) (fun b => hS.eval_matrix))
  have h3 : Measurable fun t : Θ × XA 𝕜 r m => (Ω t.1)ᴴ := meas_star (hΩ.comp measurable_fst)
  exact ENNReal.measurable_ofReal.comp (meas_frob (meas_sub h2 (meas_mul h1
    (hA.comp (measurable_fst.prodMk ((meas_mul h3 h1).prodMk (meas_mul h3 h2)))))))

variable {J K}

theorem JV_iso (hJ : Jᴴ * J = 1) (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜) :
    (J * V.1)ᴴ * (J * V.1) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  exact mem_unitaryGroup_iff'.1 V.2

theorem res_eq (hJ : Jᴴ * J = 1) (j : Fin m) (x : XA 𝕜 r m) (X : Matrix (Fin d) (Fin p) 𝕜) :
    frobSq (BB J p₀ j x - AA J K x.1 * X) =
      frobSq (pad p₀ (ofLp x.2.2) (fun b => x.2.1.1 b j) - inc 𝕜 (Fin r) (Fin m) * (Kᴴ * X)) := by
  rw [← frobSq_unitary_mul (J * x.1.1) (JV_iso hJ x.1)]
  congr 1
  rw [Matrix.mul_sub, BB, AA]
  simp only [Matrix.mul_assoc]

theorem res_ge (hJ : Jᴴ * J = 1) (j : Fin m) (x : XA 𝕜 r m) (X : Matrix (Fin d) (Fin p) 𝕜) :
    1 + ‖x.2.2 - toLp 2 (fun a => (Kᴴ * X) a p₀)‖ ^ 2 ≤ frobSq (BB J p₀ j x - AA J K x.1 * X) := by
  rw [res_eq p₀ hJ j x X, EuclideanSpace.norm_sq_eq]
  have h := loss_lower p₀ (ofLp x.2.2) (fun b => x.2.1.1 b j) (col_unit x.2.1 j) (Kᴴ * X)
  simpa only [PiLp.sub_apply] using h

theorem lsq_le_one (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (j : Fin m) (x : XA 𝕜 r m) :
    lsq (AA J K x.1) (BB J p₀ j x) ≤ 1 := by
  let X : Matrix (Fin d) (Fin p) 𝕜 := K * vecAt p₀ (ofLp x.2.2)
  have h : lsq (AA J K x.1) (BB J p₀ j x) ≤ frobSq (BB J p₀ j x - AA J K x.1 * X) :=
    lsq_le _ _ X
  refine h.trans ?_
  have hX : Kᴴ * X = vecAt p₀ (ofLp x.2.2) := by
    simp only [X]; rw [← Matrix.mul_assoc, hK, Matrix.one_mul]
  rw [res_eq p₀ hJ j x X, hX, loss_best p₀ (ofLp x.2.2) (fun b => x.2.1.1 b j) (col_unit x.2.1 j)]

theorem AA_rank (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜) :
    (AA J K V).rank = r := by
  refine rank_sandwich (by simp) _ _ (J * V.1 * inc 𝕜 (Fin r) (Fin m))ᴴ K ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, hK, Matrix.mul_one, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (J * V.1)ᴴ, JV_iso hJ, Matrix.one_mul, inc_iso]

theorem AA_ne (hJ : Jᴴ * J = 1) (j : Fin m) (x : XA 𝕜 r m) (X : Matrix (Fin d) (Fin p) 𝕜) :
    AA J K x.1 * X ≠ BB J p₀ j x := by
  intro h
  have := res_ge (K := K) p₀ hJ j x X
  rw [h, sub_self] at this
  have h0 : frobSq (0 : Matrix (Fin n) (Fin p) 𝕜) = 0 := by simp [frobSq]
  rw [h0] at this
  linarith [sq_nonneg ‖x.2.2 - toLp 2 (fun a => (Kᴴ * X) a p₀)‖]

variable (J K)

/-- Uniform law on the ball of radius `k + 1`. -/
noncomputable def ballLaw (𝕜 : Type) [RCLike 𝕜] (r : ℕ) (k : ℕ) :
    Measure (EuclideanSpace 𝕜 (Fin r)) :=
  ((Measure.addHaar : Measure (EuclideanSpace 𝕜 (Fin r))) (Metric.ball 0 (k + 1)))⁻¹ •
    (Measure.addHaar).restrict (Metric.ball 0 (k + 1))

instance (k : ℕ) : IsProbabilityMeasure (ballLaw 𝕜 r k) := ⟨by
  rw [ballLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos _ 0 (by positivity)).ne'
    measure_ball_lt_top.ne⟩

noncomputable def priorA (𝕜 : Type) [RCLike 𝕜] (r m : ℕ) (k : ℕ) : Measure (XA 𝕜 r m) :=
  (haarU 𝕜 (Fin r ⊕ Fin m)).prod ((haarU 𝕜 (Fin m)).prod (ballLaw 𝕜 r k))

instance (k : ℕ) : IsProbabilityMeasure (priorA 𝕜 r m k) := by unfold priorA; infer_instance

theorem shift_meas {pc : ℕ} (C : Matrix (Fin r ⊕ Fin m) (Fin pc) 𝕜) (j : Fin m) :
    Measurable fun y : unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜 =>
      shift ((y.1⁻¹).1 * C) j y.2 := by
  have hB : Measurable fun y : unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜 =>
      (y.1⁻¹).1 * C := meas_mul (meas_unitary_inv.comp measurable_fst) measurable_const
  have hb := meas_bot.comp hB
  have h := meas_mul (meas_mul (meas_mul (meas_top.comp hB) (meas_inv (meas_mul (meas_star hb) hb)))
    (meas_star hb)) (meas_unitary.comp (measurable_snd (α := unitaryGroup (Fin r ⊕ Fin m) 𝕜)))
  refine (by fun_prop : Measurable (toLp 2 : (Fin r → 𝕜) → EuclideanSpace 𝕜 (Fin r))).comp ?_
  exact Measurable.of_eval fun a => (h.eval_matrix (i := a) (j := j)).const_mul (-2)

end main
end SKETCH
