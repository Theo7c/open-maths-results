import BLOCK.Local
/-! Section 3: the uniform constant. -/
namespace BLOCK
open Matrix Topology Filter

/-- The Lipschitz property of `f⁻¹` on `K(A)`, in the maximum norm. -/
def LipF {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x, ∀ p ∈ K A, ∃ x', f A x' = p ∧ ‖x' - x‖ ≤ C * ‖p - f A x‖

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def LocOn (A : Matrix ι ι ℝ) (U : Set (ι → ℝ)) : Prop :=
  ∃ C, 0 ≤ C ∧ ∃ r, 0 < r ∧ ∀ x ∈ U, ∀ p ∈ K A, ‖p - f A x‖ < r →
    ∃ x', f A x' = p ∧ ‖x' - x‖ ≤ C * ‖p - f A x‖

lemma loc_base {A : Matrix ι ι ℝ} (hA : B0 A) {x0 : ι → ℝ} {ν : Finset ι} (hx : Base x0 ν)
    (hL : LipF (blk A ν ν)) : ∃ U ∈ 𝓝 x0, LocOn A U := by
  obtain ⟨C1, h1, hC1⟩ := hL
  obtain ⟨C2, h2, hC2⟩ := lift_dist A ν
  have hfx : f A x0 = x0 := f_nonneg A x0 hx.nonneg
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    (inter_mem (lemma2 hA hx) ((isOpen_Pos ν).mem_nhds hx.off))
  set D := C2 * (C1 + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hcont := (continuous_f A).tendsto x0
  rw [hfx] at hcont
  have h2ε : 0 < ε / 2 := by positivity
  refine ⟨Metric.ball x0 (ε / 2) ∩ (f A) ⁻¹' Metric.ball x0 (ε / 2),
    inter_mem (Metric.ball_mem_nhds _ h2ε) (hcont (Metric.ball_mem_nhds _ h2ε)),
    D, hD0, ε / 2 / (D + 1), by positivity, ?_⟩
  rintro x ⟨hx1, hx2⟩ p hp hpr
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx2
  rw [Metric.mem_ball, dist_eq_norm] at hx1
  rw [lt_div_iff₀ (by positivity)] at hpr
  have n0 := norm_nonneg (p - f A x)
  have hpr1 : ‖p - f A x‖ < ε / 2 := by nlinarith
  have hpr2 : D * ‖p - f A x‖ < ε / 2 := by nlinarith
  have hxP : x ∈ Pos ν := (hb (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).2
  have hpV : res ν p ∈ K (blk A ν ν) := by
    refine (hb ?_).1 hp
    rw [Metric.mem_ball, dist_eq_norm]
    have : p - x0 = (p - f A x) + (f A x - x0) := by abel
    rw [this]; exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨u, hu, hud⟩ := hC1 (res ν x) _ hpV
  have e1 : ‖res ν p - f (blk A ν ν) (res ν x)‖ ≤ ‖p - f A x‖ := by
    rw [f_res A ν x fun i h => (hxP i h).le]
    exact norm_res_le ν (p - f A x)
  have e2 := hC2 u (res ν x) p (f A x)
  rw [f_off A ν x hxP] at e2
  have e3 : ‖lift A ν u p - x‖ ≤ D * ‖p - f A x‖ := by
    refine e2.trans ?_
    rw [hD, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h2
    have := mul_le_mul_of_nonneg_left e1 h1
    linarith
  have e4 : lift A ν u p ∈ Pos ν := by
    refine (hb ?_).2
    rw [Metric.mem_ball, dist_eq_norm]
    have : lift A ν u p - x0 = (lift A ν u p - x) + (x - x0) := by abel
    rw [this]; exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨_, f_lift A ν u p hu e4, e3⟩

omit [Fintype ι] in
lemma flip_sub (γ : Finset ι) (x y : ι → ℝ) : flip γ x - flip γ y = flip γ (x - y) := by
  ext i; by_cases h : i ∈ γ <;> simp [flip, h]; ring

lemma norm_flip (γ : Finset ι) (x : ι → ℝ) : ‖flip γ x‖ = ‖x‖ := by
  have : ∀ x : ι → ℝ, ‖flip γ x‖ ≤ ‖x‖ := fun x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      by_cases h : i ∈ γ
      · simpa [flip, h] using norm_le_pi_norm x i
      · simpa [flip, h] using norm_le_pi_norm x i
  exact le_antisymm (this x) (by simpa [flip_flip] using this (flip γ x))

lemma loc_flip {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (γ : Finset ι) {x0 : ι → ℝ}
    (h : ∃ U ∈ 𝓝 (flip γ x0), LocOn (ppt A γ) U) : ∃ U ∈ 𝓝 x0, LocOn A U := by
  obtain ⟨U, hU, C, hC, r, hr, H⟩ := h
  obtain ⟨B, hB, hB'⟩ := mulVec_bound (Cm γ A)⁻¹
  have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm hA γ)
  refine ⟨flip γ ⁻¹' U, (continuous_flip γ).continuousAt.preimage_mem_nhds hU, C * B,
    by positivity, r / (B + 1), by positivity, ?_⟩
  intro x hx p hp hpr
  rw [lt_div_iff₀ (by positivity)] at hpr
  set p' := (Cm γ A)⁻¹ *ᵥ p with hp'
  have hpp : Cm γ A *ᵥ p' = p := by rw [hp', mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hp'K : p' ∈ K (ppt A γ) := by rw [← K_ppt hA, hpp]; exact hp
  have e1 : p' - f (ppt A γ) (flip γ x) = (Cm γ A)⁻¹ *ᵥ (p - f A x) := by
    rw [mulVec_sub, ← f_flip A γ (hA γ) x, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have e2 : ‖p' - f (ppt A γ) (flip γ x)‖ ≤ B * ‖p - f A x‖ := by rw [e1]; exact hB' _
  obtain ⟨y, hy, hyd⟩ := H _ hx p' hp'K (by nlinarith [norm_nonneg (p - f A x)])
  refine ⟨flip γ y, ?_, ?_⟩
  · rw [← f_flip A γ (hA γ), flip_flip, hy, hpp]
  · have : flip γ y - x = flip γ (y - flip γ x) := by rw [← flip_sub, flip_flip]
    rw [this, norm_flip]
    refine hyd.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e2 hC

omit [DecidableEq ι] in
lemma locOn_sphere {A : Matrix ι ι ℝ} (h : ∀ x : ι → ℝ, x ≠ 0 → ∃ U ∈ 𝓝 x, LocOn A U) :
    LocOn A (Metric.sphere 0 1) := by
  refine (isCompact_sphere (0 : ι → ℝ) 1).induction_on (p := LocOn A) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, 1, one_pos, fun x hx => (Set.notMem_empty x hx).elim⟩
  · rintro s t hst ⟨C, hC, r, hr, H⟩
    exact ⟨C, hC, r, hr, fun x hx => H x (hst hx)⟩
  · rintro s t ⟨C, hC, r, hr, H⟩ ⟨C', hC', r', hr', H'⟩
    refine ⟨max C C', le_max_of_le_left hC, min r r', lt_min hr hr', ?_⟩
    rintro x (hx | hx) p hp hpr
    · obtain ⟨y, h1, h2⟩ := H x hx p hp (hpr.trans_le (min_le_left _ _))
      exact ⟨y, h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    · obtain ⟨y, h1, h2⟩ := H' x hx p hp (hpr.trans_le (min_le_right _ _))
      exact ⟨y, h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl; simp at hx
    obtain ⟨U, hU, H⟩ := h x hx0
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, H⟩

lemma lipF_of_loc {A : Matrix ι ι ℝ} (hA : Nondegenerate A)
    (h : ∀ x : ι → ℝ, x ≠ 0 → ∃ U ∈ 𝓝 x, LocOn A U) : LipF A := by
  obtain ⟨C, hC, r, hr, H⟩ := locOn_sphere h
  obtain ⟨L, hL, hL'⟩ := f_bound hA
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_bound_of_continuousOn
    (continuous_f A).continuousOn
  have hB : ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1, ‖f A x‖ ≤ |B| := fun x hx =>
    (hB x hx).trans (le_abs_self _)
  have hB0 := abs_nonneg B
  set D := (1 + L * |B|) / r with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C + L + D, by positivity, ?_⟩
  -- unit vectors
  have unit : ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1, ∀ p ∈ K A, ∃ x', f A x' = p ∧
      ‖x' - x‖ ≤ (C + L + D) * ‖p - f A x‖ := by
    intro x hx p hp
    have n0 := norm_nonneg (p - f A x)
    rcases lt_or_ge ‖p - f A x‖ r with hlt | hge
    · obtain ⟨y, h1, h2⟩ := H x hx p hp hlt
      refine ⟨y, h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith) n0)⟩
    · have hp' := hp
      rw [K_eq] at hp'
      obtain ⟨y, rfl⟩ := hp'
      refine ⟨y, rfl, ?_⟩
      have h1 := hL' y
      have h2 : ‖f A y‖ ≤ ‖f A y - f A x‖ + |B| := by
        have : f A y = (f A y - f A x) + f A x := by abel
        calc ‖f A y‖ = ‖(f A y - f A x) + f A x‖ := by rw [← this]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith [hB x hx])
      have h3 : ‖x‖ = 1 := by simpa using hx
      have h4 : 1 + L * |B| ≤ D * ‖f A y - f A x‖ := by
        rw [hD, div_mul_eq_mul_div, le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
      have h5 := norm_sub_le y x
      have h6 := mul_le_mul_of_nonneg_left h2 hL
      have h7 := mul_nonneg hC n0
      nlinarith
  intro x p hp
  rcases eq_or_ne x 0 with rfl | hx
  · have hp' := hp
    rw [K_eq] at hp'
    obtain ⟨y, rfl⟩ := hp'
    refine ⟨y, rfl, ?_⟩
    rw [f_zero, sub_zero, sub_zero]
    exact (hL' y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨y, h1, h2⟩ := unit (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne']) (‖x‖⁻¹ • p)
      (K_cone hp (inv_nonneg.2 hn.le))
    refine ⟨‖x‖ • y, ?_, ?_⟩
    · rw [f_smul A _ hn.le, h1, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    · rw [f_smul A _ (inv_nonneg.2 hn.le), ← smul_sub, norm_smul, norm_inv, norm_norm] at h2
      have : ‖x‖ • y - x = ‖x‖ • (y - ‖x‖⁻¹ • x) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [this, norm_smul, norm_norm]
      calc _ ≤ ‖x‖ * ((C + L + D) * (‖x‖⁻¹ * ‖p - f A x‖)) := mul_le_mul_of_nonneg_left h2 hn.le
        _ = _ := by field_simp
end

/-- The Theorem, for `f⁻¹` in the maximum norm. -/
theorem lipF_of_B0 : ∀ (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ A : Matrix ι ι ℝ, B0 A → LipF A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ hn A hA
  refine lipF_of_loc hA.1 fun x hx => ?_
  apply loc_flip hA.1 (neg x)
  have hb := flip_base x
  refine loc_base (hA.ppt _) hb (ih (zeros x).card ?_ (zeros x) (by simp) _ ((hA.ppt _).blk _))
  rw [← hn]
  apply Finset.card_lt_univ_of_notMem (x := (Function.ne_iff.1 hx).choose)
  rw [mem_zeros]; exact (Function.ne_iff.1 hx).choose_spec

section
variable {ι : Type*} [Fintype ι]

lemma len_le (v : ι → ℝ) : len v ≤ (Fintype.card ι + 1) * ‖v‖ := by
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : ∑ i, v i ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  refine this.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma le_len (v : ι → ℝ) : ‖v‖ ≤ len v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma norm_ng (x y : ι → ℝ) : ‖ng x - ng y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  simp only [ng, Pi.sub_apply, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← abs_neg]; apply le_of_eq; congr 1; ring

variable [DecidableEq ι]
/-- The Theorem over any finite index type. -/
theorem lipschitzian_of_B0 (A : Matrix ι ι ℝ) (hA : B0 A) : Lipschitzian A := by
  obtain ⟨C, hC, H⟩ := lipF_of_B0 _ ι rfl A hA
  refine ⟨(Fintype.card ι + 1) * C, fun p hp q _ z hz => ?_⟩
  obtain ⟨h1, h2⟩ := f_of_sol A q z hz
  obtain ⟨x', h3, h4⟩ := H _ p hp
  refine ⟨ng x', h3 ▸ sol_of_f A x', ?_⟩
  rw [h1] at h4
  refine (len_le _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 := norm_ng x' (A *ᵥ z + q - z)
  rw [h2, norm_sub_rev] at h5
  exact h5.trans (h4.trans (mul_le_mul_of_nonneg_left (le_len _) hC))
end

theorem mainTheorem : MainTheorem := fun _ A hA => lipschitzian_of_B0 A hA
#print axioms mainTheorem
end BLOCK
