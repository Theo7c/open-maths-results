import TwoCapVerify

/-! `Setting` is invariant under linear isometries, so fixed coordinates lose nothing. -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace TwoCap
open TStar

lemma supp_image (R : E3 ≃ₗᵢ[ℝ] E3) (K : Set E3) (u : E3) :
    supp (R '' K) u = supp K (R.symm u) := by
  unfold supp
  congr 1
  rw [image_image]
  refine image_congr fun y _ => ?_
  rw [← R.inner_map_map y (R.symm u), R.apply_symm_apply]

lemma cap_image (R : E3 ≃ₗᵢ[ℝ] E3) (K : Set E3) (u : E3) (a : ℝ) :
    cap (R '' K) u a = cap K (R.symm u) a := by
  unfold cap
  rw [measureReal_def, measureReal_def]
  congr 1
  have e : {y : E3 | y ∈ K ∧ a ≤ ⟪y, R.symm u⟫} = R ⁻¹' {y : E3 | y ∈ R '' K ∧ a ≤ ⟪y, u⟫} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, R.injective.mem_set_image]
    rw [← R.inner_map_map y (R.symm u), R.apply_symm_apply]
  rw [e, R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

/-- the form `q ∘ R` -/
def pull (R : E3 ≃ₗᵢ[ℝ] E3) (q : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, ∑ l, q k l * ((R (EuclideanSpace.single i 1)) k * (R (EuclideanSpace.single j 1)) l)

lemma apply_coord (R : E3 ≃ₗᵢ[ℝ] E3) (y : E3) (k : Fin 3) :
    (R y) k = ∑ i, y i * (R (EuclideanSpace.single i 1)) k := by
  have h : y = ∑ i, y i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
    ext j; simp [Fin.sum_univ_three]; fin_cases j <;> simp
  conv_lhs => rw [h, map_sum]
  simp [Fin.sum_univ_three]

lemma quad_pull (R : E3 ≃ₗᵢ[ℝ] E3) (q) (y : E3) : quad (pull R q) y = quad q (R y) := by
  unfold quad pull
  simp only [apply_coord R y]
  simp only [Fin.sum_univ_three]
  ring

lemma trace_pull (R : E3 ≃ₗᵢ[ℝ] E3) {q : Fin 3 → Fin 3 → ℝ} (hq : ∑ i, q i i = 0) :
    ∑ i, pull R q i i = 0 := by
  have key : ∀ k l : Fin 3, ∑ i, (R (EuclideanSpace.single i 1)) k * (R (EuclideanSpace.single i 1)) l =
      if k = l then 1 else 0 := by
    intro k l
    have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).map R).sum_inner_mul_inner
      (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l 1)
    simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply] at h
    have e : ∀ (v : E3) (i : Fin 3), ⟪(EuclideanSpace.single i (1 : ℝ) : E3), v⟫ = v i := by
      intro v i; simp [EuclideanSpace.inner_single_left]
    have e' : ∀ (v : E3) (i : Fin 3), ⟪v, (EuclideanSpace.single i (1 : ℝ) : E3)⟫ = v i := by
      intro v i; rw [real_inner_comm, e]
    simp only [e, e'] at h
    rw [h]; simp
  have : ∑ i, pull R q i i = ∑ k, ∑ l, q k l *
      ∑ i, (R (EuclideanSpace.single i 1)) k * (R (EuclideanSpace.single i 1)) l := by
    unfold pull; simp only [Fin.sum_univ_three]; ring
  rw [this]
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hq

lemma setting_image (R : E3 ≃ₗᵢ[ℝ] E3) {K : Set E3} {lam D v : ℝ} {u0 u1 : E3}
    (h : Setting K lam D v u0 u1) : Setting (R '' K) lam D v (R u0) (R u1) where
  convex := h.convex.linear_image R.toLinearEquiv.toLinearMap
  compact := h.compact.image R.continuous
  nonempty := h.nonempty.image _
  symm := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, h.symm y hy, map_neg R y⟩
  inertia q hq := by
    rw [R.measurePreserving.setIntegral_image_emb R.toHomeomorph.measurableEmbedding]
    simp only [← quad_pull]
    exact h.inertia _ (trace_pull R hq)
  caps u hu := by
    rw [supp_image, cap_image]; exact h.caps _ (by simpa using hu)
  norm_u0 := by simpa using h.norm_u0
  norm_u1 := by simpa using h.norm_u1
  supp_min u hu := by rw [supp_image]; exact h.supp_min _ (by simpa using hu)
  supp_max u hu := by rw [supp_image]; exact h.supp_max _ (by simpa using hu)
  supp_u0 := by rw [supp_image, R.symm_apply_apply]; exact h.supp_u0
  supp_u1 := by rw [supp_image, R.symm_apply_apply]; exact h.supp_u1

/-- A frame that sends `u0` to `e3` and `u1` to `uu t`. -/
lemma exists_rotation {u0 u1 : E3} {t : ℝ} (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1)
    (hs : 0 < Real.sin t) (h : ⟪u0, u1⟫ = Real.cos t) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, R u0 = e3 ∧ R u1 = uu t := by
  let w : E3 := (Real.sin t)⁻¹ • (u1 - Real.cos t • u0)
  have hw0 : ⟪w, u0⟫ = 0 := by
    simp only [w, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, h0]
    rw [real_inner_comm, h]; ring
  have hw1 : u1 = Real.sin t • w + Real.cos t • u0 := by
    simp only [w, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
  have hn : ‖w‖ = 1 := by
    have e : ‖u1 - Real.cos t • u0‖ ^ 2 = Real.sin t ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, h0, h1, real_inner_smul_right, real_inner_comm, h,
        Real.norm_eq_abs, mul_one, sq_abs]
      linarith [Real.sin_sq_add_cos_sq t]
    have e' : ‖u1 - Real.cos t • u0‖ = Real.sin t := (sq_eq_sq₀ (norm_nonneg _) hs.le).1 e
    simp only [w]
    rw [norm_smul, e', norm_inv, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne']
  let f : Fin 3 → E3 := fun i => if i = 0 then w else u0
  have hv : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict f) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | hi
      · simpa [f] using hn
      · rw [mem_singleton_iff] at hi; subst hi; simpa [f] using h0
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact (hij rfl).elim
      · rw [mem_singleton_iff] at hj; subst hj; simpa [f] using hw0
      · rw [mem_singleton_iff] at hi; subst hi
        simpa [f, real_inner_comm] using hw0
      · rw [mem_singleton_iff] at hi hj; subst hi; subst hj; exact (hij rfl).elim
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : b 0 = w := by simpa [f] using hb 0 (by simp)
  have b2 : b 2 = u0 := by simpa [f] using hb 2 (by simp)
  have r0 : b.repr u0 = e3 := by
    rw [← b2, b.repr_self]; ext i; fin_cases i <;> simp [e3]
  refine ⟨b.repr, r0, ?_⟩
  clear_value w
  have r1 : b.repr w = EuclideanSpace.single 0 1 := by rw [← b0, b.repr_self]
  rw [hw1, map_add, map_smul, map_smul, r0, r1]
  ext i; fin_cases i <;> simp [uu, e3]

/-- Exclusion in fixed coordinates gives exclusion for every pair of directions at angle `t`. -/
theorem no_setting_of_angle {u0 u1 : E3} {lam D t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi)
    (h : ⟪u0, u1⟫ = Real.cos t)
    (hno : ¬ ∃ (K : Set E3) (v : ℝ), Setting K lam D v e3 (uu t)) :
    ¬ ∃ (K : Set E3) (v : ℝ), Setting K lam D v u0 u1 := by
  rintro ⟨K, v, hK⟩
  obtain ⟨R, r0, r1⟩ := exists_rotation hK.norm_u0 hK.norm_u1 (Real.sin_pos_of_pos_of_lt_pi h0 hpi) h
  refine hno ⟨R '' K, v, ?_⟩
  have := setting_image R hK
  rwa [r0, r1] at this

end TwoCap
