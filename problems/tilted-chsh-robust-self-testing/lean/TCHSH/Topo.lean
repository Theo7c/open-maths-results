import TCHSH.Corner
/-! A continuous family of symmetric matrices with nonzero determinant that is positive definite once is so everywhere; continuity of the operator. -/
open Matrix Real Set Topology
noncomputable section
namespace TCHSH
theorem cont_quad {Z : Type*} [TopologicalSpace Z] {M : Z → Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, Continuous fun z => M z i j) :
    Continuous fun p : Z × (Fin 4 → ℝ) => p.2 ⬝ᵥ (M p.1 *ᵥ p.2) := by
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul ?_
  exact continuous_finsetSum _ fun j _ => ((hc i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
theorem posDef_connected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {M : Z → Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, Continuous fun z => M z i j)
    (hH : ∀ z, (M z).IsHermitian) (hd : ∀ z, (M z).det ≠ 0) {z0 : Z} (h0 : (M z0).PosDef) (z : Z) : (M z).PosDef := by
  have hq := cont_quad hc
  have e1 : {z | (M z).PosDef} = ⋂ x : Fin 4 → ℝ, {z | 0 ≤ x ⬝ᵥ (M z *ᵥ x)} := by
    ext z; simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h x; simpa using h.posSemidef.dotProduct_mulVec_nonneg x
    · intro h
      exact (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hH z) (fun x => by simpa using h x)).posDef_iff_det_ne_zero.mpr (hd z)
  have c1 : IsClosed {z | (M z).PosDef} := by
    rw [e1]; exact isClosed_iInter fun x => isClosed_le continuous_const (hq.comp (continuous_id.prodMk continuous_const))
  have c2 : IsOpen {z | (M z).PosDef} := by
    rw [isOpen_iff_eventually]; intro z hz
    have hK := (isCompact_sphere (0 : Fin 4 → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := z) (P := fun z x => 0 < x ⬝ᵥ (M z *ᵥ x)) (by
      intro x hx
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have : 0 < x ⬝ᵥ (M z *ᵥ x) := by simpa using (show (M z).PosDef from hz).dotProduct_mulVec_pos hx0
      exact hq.continuousAt.eventually (lt_mem_nhds this))
    filter_upwards [hK] with w hw
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hH w) fun x hx => ?_
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h2 := hw (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
    rw [star_trivial]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 (by positivity)) (by positivity)
  have := IsClopen.eq_univ ⟨c1, c2⟩ ⟨z0, h0⟩
  exact (this ▸ mem_univ z : z ∈ {z | (M z).PosDef})

/-- the closed quarter without `α = 2` -/
def Q' : Set (ℝ × ℝ × ℝ) := Ioc 0 (π / 2) ×ˢ (Icc 0 (π / 4) ×ˢ Icc 0 (π / 2))
theorem cont_mat4 {Z : Type*} [TopologicalSpace Z] {d xi zi ix xx zx xz zz yy : Z → ℝ} (h0 : Continuous d) (h1 : Continuous xi) (h2 : Continuous zi) (h3 : Continuous ix)
    (h4 : Continuous xx) (h5 : Continuous zx) (h6 : Continuous xz) (h7 : Continuous zz) (h8 : Continuous yy) (i j : Fin 4) :
    Continuous fun z => mat4 (d z) (xi z) (zi z) (ix z) (xx z) (zx z) (xz z) (zz z) (yy z) i j := by
  fin_cases i <;> fin_cases j <;>
  first
  | exact (h0.add h2).add h7 | exact (h0.add h2).sub h7 | exact (h0.sub h2).sub h7 | exact (h0.sub h2).add h7
  | exact h3.add h5 | exact h3.sub h5 | exact h1.add h6 | exact h1.sub h6 | exact h4.sub h8 | exact h4.add h8
theorem cont_RR (i j : Fin 4) : Continuous fun z : Q' => RR z.1.1 z.1.2.1 z.1.2.2 i j := by
  have ct : Continuous fun z : Q' => z.1.1 := continuous_fst.comp continuous_subtype_val
  have ca : Continuous fun z : Q' => z.1.2.1 := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have cb : Continuous fun z : Q' => z.1.2.2 := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have t0 : ∀ z : Q', 0 < z.1.1 := fun z => z.2.1.1
  have t1 : ∀ z : Q', z.1.1 ≤ π / 2 := fun z => z.2.1.2
  have cbe : Continuous fun z : Q' => be z.1.1 := Real.continuous_arcsin.comp ((Real.continuous_sin.comp ct).mul continuous_const)
  have b0 : ∀ z : Q', 0 < be z.1.1 := fun z => be_pos (t0 z) (t1 z)
  have b1 : ∀ z : Q', be z.1.1 < π / 2 := fun z => Real.arcsin_lt_pi_div_two.mpr (by
    have := Real.sin_le_one z.1.1; have := sqrt2_hi; rw [half2]; nlinarith [Real.sqrt_nonneg 2])
  have cg' : Continuous g := by unfold g; fun_prop
  have ch : Continuous fun z : Q' => h (Real.cos z.1.1 * 2) z.1.2.2 := by
    have e : (fun z : Q' => h (Real.cos z.1.1 * 2) z.1.2.2) = fun z : Q' =>
        if z.1.2.2 ≤ be z.1.1 then π / 4 * (z.1.2.2 / be z.1.1) else π / 2 - π / 4 * ((π - 2 * z.1.2.2) / (π - 2 * be z.1.1)) := by
      funext z; unfold h; rw [bs_eq (t0 z) (t1 z)]; rfl
    rw [e]
    refine Continuous.if_le (continuous_const.mul (cb.div cbe fun z => (b0 z).ne')) (continuous_const.sub (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul cb)).div (continuous_const.sub (continuous_const.mul cbe)) fun z => by linarith [b1 z]))) cb cbe ?_
    intro z hz; have h1 := (b0 z).ne'; have h2 : π - 2 * be z.1.1 ≠ 0 := by linarith [b1 z]
    rw [hz, div_self h1, div_self h2]; ring
  have cgh : Continuous fun z : Q' => g (h (Real.cos z.1.1 * 2) z.1.2.2) := cg'.comp ch
  have g1 : g (π / 4) = 1 := by unfold g; rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; linear_combination r2_sq
  have cx : Continuous fun z : Q' => if h (Real.cos z.1.1 * 2) z.1.2.2 ≤ π / 4 then (1 : ℝ) else g (h (Real.cos z.1.1 * 2) z.1.2.2) :=
    Continuous.if_le continuous_const cgh ch continuous_const fun z hz => by rw [hz, g1]
  have cz : Continuous fun z : Q' => if h (Real.cos z.1.1 * 2) z.1.2.2 ≤ π / 4 then g (h (Real.cos z.1.1 * 2) z.1.2.2) else (1 : ℝ) :=
    Continuous.if_le cgh continuous_const ch continuous_const fun z hz => by rw [hz, g1]
  have cc : Continuous fun z : Q' => Real.cos z.1.1 := Real.continuous_cos.comp ct
  have cs : Continuous fun z : Q' => Real.sin z.1.1 := Real.continuous_sin.comp ct
  have cw : Continuous fun z : Q' => √(Real.cos z.1.1 ^ 2 + 1) := ((cc.pow 2).add continuous_const).sqrt
  have cwi : Continuous fun z : Q' => (√(Real.cos z.1.1 ^ 2 + 1))⁻¹ := cw.inv₀ fun z => (w_pos z.1.1).ne'
  have cS : Continuous fun z : Q' => s (Real.cos z.1.1 * 2) := by
    have e : (fun z : Q' => s (Real.cos z.1.1 * 2)) = _ := funext fun z => s_eq (t0 z) (t1 z)
    rw [e]
    refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
    have := w_pos z.1.1; have h3 : 0 < 1 - Real.cos z.1.1 := by linarith [cg_lt (t0 z) (t1 z)]
    positivity
  have cga : Continuous fun z : Q' => g z.1.2.1 := cg'.comp ca
  have cca : Continuous fun z : Q' => Real.cos z.1.2.1 := Real.continuous_cos.comp ca
  have csa : Continuous fun z : Q' => Real.sin z.1.2.1 := Real.continuous_sin.comp ca
  have ccb : Continuous fun z : Q' => Real.cos z.1.2.2 := Real.continuous_cos.comp cb
  have csb : Continuous fun z : Q' => Real.sin z.1.2.2 := Real.continuous_sin.comp cb
  unfold RR FF; simp only [mat4_sub, decide_eq_true_eq]
  apply cont_mat4 <;> fun_prop
end TCHSH
#print axioms TCHSH.posDef_connected
#print axioms TCHSH.cont_RR
