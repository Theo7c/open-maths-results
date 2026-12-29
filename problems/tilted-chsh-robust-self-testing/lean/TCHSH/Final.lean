import TCHSH.Cover
import TCHSH.Topo
import TCHSH.Sym
/-! **The operator inequality.** -/
open Matrix Real Set Topology
open scoped Kronecker ComplexOrder
noncomputable section
namespace TCHSH
attribute [local irreducible] RR
/-- the open quarter -/
def Q0 : Set (ℝ × ℝ × ℝ) := Ioo 0 (π / 2) ×ˢ (Ioo 0 (π / 4) ×ˢ Ioo 0 (π / 2))
theorem Q0_sub : Q0 ⊆ Q' := prod_mono Ioo_subset_Ioc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
theorem RR_herm (t a b : ℝ) : (RR t a b).IsHermitian := by unfold RR; ext i j; exact FF_symm _ _ _ _ _ _ _ _ _ _
/-- one point where the operator is positive definite -/
theorem base_pt : ((3 / 2, 1 / 10, 1 / 10) : ℝ × ℝ × ℝ) ∈ Q0 ∧ (RR (3 / 2) (1 / 10) (1 / 10)).PosDef := by
  have p4 := Real.pi_gt_d4
  have h32 : (3 / 2 : ℝ) < π / 2 := by linarith
  have hb := be_lower (β := 0.6982) (t0 := 77 / 64) (t := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h32 (by norm_num)
  refine ⟨mem_prod.mpr ⟨mem_Ioo.mpr ⟨by norm_num, h32⟩, mem_prod.mpr ⟨mem_Ioo.mpr ⟨by norm_num, ?_⟩, mem_Ioo.mpr ⟨by norm_num, ?_⟩⟩⟩, ?_⟩
  · change (1 / 10 : ℝ) < π / 4; linarith
  · change (1 / 10 : ℝ) < π / 2; linarith
  · refine corner3 ?_ h32 ?_ ?_ ?_ ?_ ?_ <;> first | linarith | norm_num
theorem cont_RR0 (i j : Fin 4) : Continuous fun z : Q0 => RR z.1.1 z.1.2.1 z.1.2.2 i j :=
  continuousOn_iff_continuous_domRestrict.mp ((continuousOn_iff_continuous_domRestrict (f := fun w : ℝ × ℝ × ℝ => RR w.1 w.2.1 w.2.2 i j).mpr (cont_RR i j)).mono Q0_sub)
theorem det_ne {z : ℝ × ℝ × ℝ} (hz : z ∈ Q0) : (RR z.1 z.2.1 z.2.2).det ≠ 0 := by
  obtain ⟨⟨t0, t1⟩, ⟨a0, a1⟩, b0, b1⟩ := hz
  exact (det_pos_all t1 a0 a1 b1 t0 b0).ne'
instance : PreconnectedSpace Q0 := isPreconnected_iff_preconnectedSpace.mp ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPreconnected
theorem posDef_open {z : ℝ × ℝ × ℝ} (hz : z ∈ Q0) : (RR z.1 z.2.1 z.2.2).PosDef := by
  obtain ⟨z0, hz0, hb⟩ : ∃ z0 : ℝ × ℝ × ℝ, z0 ∈ Q0 ∧ (RR z0.1 z0.2.1 z0.2.2).PosDef := ⟨_, base_pt⟩
  have := posDef_connected (M := fun z : Q0 => RR z.1.1 z.1.2.1 z.1.2.2) cont_RR0 (fun z => RR_herm _ _ _) (fun z => det_ne z.2) (z0 := ⟨z0, hz0⟩) hb ⟨z, hz⟩
  exact this
theorem psd_closed {z : ℝ × ℝ × ℝ} (hz : z ∈ Q') : (RR z.1 z.2.1 z.2.2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (RR_herm _ _ _) fun x => ?_
  have p := Real.pi_pos
  have hcl : z ∈ closure Q0 := by
    unfold Q0; rw [closure_prod_eq, closure_prod_eq, closure_Ioo (by positivity), closure_Ioo (by positivity)]
    exact ⟨Ioc_subset_Icc_self hz.1, hz.2.1, hz.2.2⟩
  have hc : ContinuousOn (fun z : ℝ × ℝ × ℝ => x ⬝ᵥ (RR z.1 z.2.1 z.2.2 *ᵥ x)) Q' := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cont_quad (Z := Q') (M := fun z => RR z.1.1 z.1.2.1 z.1.2.2) cont_RR).comp (continuous_id.prodMk continuous_const)
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  rw [star_trivial]
  exact ge_of_tendsto ((hc z hz).mono Q0_sub) (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using (posDef_open hw).posSemidef.dotProduct_mulVec_nonneg x)
/-- a real positive semidefinite matrix is one over the complex numbers -/
theorem psd_complex {M : Matrix (Fin 4) (Fin 4) ℝ} (h : M.PosSemidef) : (M.map Complex.ofRealHom).PosSemidef := by
  have hs : ∀ i j, M i j = M j i := fun i j => by have := h.isHermitian.apply j i; simpa using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp [hs j i]
  · have h1 := h.dotProduct_mulVec_nonneg (fun i => (x i).re); have h2 := h.dotProduct_mulVec_nonneg (fun i => (x i).im)
    have e : star x ⬝ᵥ (M.map Complex.ofRealHom *ᵥ x) = (((fun i => (x i).re) ⬝ᵥ (M *ᵥ fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ (M *ᵥ fun i => (x i).im) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
        rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]; ring
    rw [e]; simp only [star_trivial] at h1 h2
    exact_mod_cast add_nonneg h1 h2
theorem T_psd {α a b : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) (ha : a ∈ Icc 0 (π / 4)) (hb : b ∈ Icc 0 (π / 2)) : (T α a b).PosSemidef := by
  obtain ⟨t, ht⟩ : ∃ t, t = arccos (α / 2) := ⟨_, rfl⟩
  have hct : Real.cos t * 2 = α := by rw [ht, Real.cos_arccos (by linarith) (by linarith)]; ring
  have t1 : t ≤ π / 2 := by rw [ht]; exact Real.arccos_le_pi_div_two.mpr (by linarith)
  have t0 : 0 < t := by rw [ht]; exact Real.arccos_pos.mpr (by linarith)
  have h := (psd_complex (psd_closed (z := (t, a, b)) ⟨⟨t0, t1⟩, ha, hb⟩)).submatrix (fun p : Fin 2 × Fin 2 => (finProdFinEquiv p : Fin 4))
  rw [← hct, T_FF t0 t1 ha.2 rfl]
  unfold RR at h; exact h
/-- **Tilted CHSH: `K_α(a,b) ≥ s_α W_α(a,b) + μ_α` for all `α ∈ [0,2)` and all angles.** -/
theorem operatorInequality : OperatorInequality := by
  intro α a b h0 h2 ha hb
  change (T α a b).PosSemidef
  rcases le_or_gt a (π / 4) with h | h
  · exact T_psd h0 h2 ⟨ha.1, h⟩ hb
  · rw [← Cj_T h]; exact Cj_psd (T_psd h0 h2 ⟨by linarith [ha.2], by linarith⟩ hb)
end TCHSH
#print axioms TCHSH.operatorInequality
