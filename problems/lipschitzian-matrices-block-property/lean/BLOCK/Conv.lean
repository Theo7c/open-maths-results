import BLOCK.Lip
/-! Lipschitzian implies (B0): no published theorem is used. -/
namespace BLOCK
open Matrix Topology Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lipF_of_lipschitzian {A : Matrix ι ι ℝ} (h : Lipschitzian A) : LipF A := by
  obtain ⟨lam, H⟩ := h
  obtain ⟨B, hB, hB'⟩ := mulVec_bound A
  set N : ℝ := Fintype.card ι + 1 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨(B + 1) * (|lam| * N) + 1, by positivity, fun x p hp => ?_⟩
  obtain ⟨z', h1, h2⟩ := H p hp (f A x) (by rw [K_eq]; exact ⟨x, rfl⟩) _ (sol_of_f A x)
  obtain ⟨h3, h4⟩ := f_of_sol A p z' h1
  refine ⟨_, h3, ?_⟩
  have e0 : ‖z' - ng x‖ ≤ |lam| * N * ‖p - f A x‖ := by
    rw [norm_sub_rev]
    refine (le_len _).trans (h2.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (len_le _) (Real.sqrt_nonneg _) (abs_nonneg _)
  have e1 : A *ᵥ z' + p - z' - x = A *ᵥ (z' - ng x) - (z' - ng x) + (p - f A x) := by
    have := ps_sub_ng x
    rw [mulVec_sub, f]
    nth_rewrite 1 [← this]
    abel
  rw [e1]
  have e2 := hB' (z' - ng x)
  have e3 := norm_add_le (A *ᵥ (z' - ng x) - (z' - ng x)) (p - f A x)
  have e4 := norm_sub_le (A *ᵥ (z' - ng x)) (z' - ng x)
  have e5 := mul_le_mul_of_nonneg_left e0 (by positivity : 0 ≤ B + 1)
  nlinarith

lemma norm_e (m : ι) : ‖(Pi.single m 1 : ι → ℝ)‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = m
    · subst h; simp
    · simp [h]
  · have := norm_le_pi_norm (Pi.single m 1 : ι → ℝ) m
    simpa using this

lemma Fm_col (γ : Finset ι) (A : Matrix ι ι ℝ) (i j : ι) :
    Fm γ A i j = if j ∈ γ then A i j else (1 : Matrix ι ι ℝ) i j := by
  by_cases h : j ∈ γ <;> simp [Fm, Dr, h, Matrix.one_apply, eq_comm]

theorem nondeg_of_lipF {A : Matrix ι ι ℝ} (hA : LipF A) : Nondegenerate A := by
  by_contra hc
  simp only [Nondegenerate, not_forall, not_not] at hc
  obtain ⟨γ, hγ, hmin⟩ := (Finset.univ.filter fun γ => pminor A γ = 0).exists_min_image
    Finset.card (by obtain ⟨γ, h⟩ := hc; exact ⟨γ, by simp [h]⟩)
  have hγ0 : pminor A γ = 0 := by simpa using hγ
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Fm γ A)).2 (by rw [det_Fm, hγ0])
  -- some coordinate in `γ` is nonzero
  have hex : ∃ i ∈ γ, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv0
    ext i
    have h1 := congrFun hv i
    rw [mulVec, dotProduct] at h1
    have h2 : ∑ j, Fm γ A i j * v j = ∑ j, (1 : Matrix ι ι ℝ) i j * v j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ γ
      · rw [hcon j hj]; simp
      · rw [Fm_col]; simp [hj]
    rw [h2] at h1
    simpa [Matrix.one_apply] using h1
  have hpos : ∃ v : ι → ℝ, Fm γ A *ᵥ v = 0 ∧ ∃ i ∈ γ, 0 < v i := by
    obtain ⟨i, hi, hne⟩ := hex
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-v, by rw [mulVec_neg, hv, neg_zero], i, hi, by simpa using h⟩
    · exact ⟨v, hv, i, hi, h⟩
  clear hv hv0 hex v
  obtain ⟨v, hv, i0, hi0, hvi0⟩ := hpos
  obtain ⟨m, hm, hmm⟩ := (γ.filter fun i => 0 < v i).exists_max_image v
    ⟨i0, Finset.mem_filter.2 ⟨hi0, hvi0⟩⟩
  rw [Finset.mem_filter] at hm
  obtain ⟨hmγ, hvm⟩ := hm
  set t := (v m)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hvm
  set x1 : ι → ℝ := fun i => if i ∈ γ then -1 + t * v i else 1 + |t * v i| with hx1
  set x0 : ι → ℝ := x1 - t • v with hx0
  have x1m : x1 m = 0 := by simp [hx1, hmγ, ht, hvm.ne']
  have x0neg : ∀ i ∈ γ, x0 i < 0 := fun i hi => by simp [hx0, hx1, hi]
  have x0pos : ∀ i ∉ γ, 0 < x0 i := fun i hi => by
    simp only [hx0, hx1, hi, ite_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [le_abs_self (t * v i)]
  have x1δ : x1 ∈ Orth (γ.erase m) := by
    intro i
    constructor
    · intro hi
      have hiγ := Finset.mem_of_mem_erase hi
      simp only [hx1, hiγ, ite_true]
      by_cases hvi : 0 < v i
      · have := hmm i (Finset.mem_filter.2 ⟨hiγ, hvi⟩)
        have h2 := mul_le_mul_of_nonneg_left this ht0.le
        rw [ht, inv_mul_cancel₀ hvm.ne'] at h2
        linarith
      · push Not at hvi
        linarith [mul_nonpos_of_nonneg_of_nonpos ht0.le hvi]
    · intro hi
      by_cases him : i = m
      · rw [him, x1m]
      · have : i ∉ γ := fun h => hi (Finset.mem_erase.2 ⟨him, h⟩)
        simp only [hx1, this, ite_false]; positivity
  set δ := γ.erase m with hδ
  have hδ0 : pminor A δ ≠ 0 := by
    intro h
    have := hmin δ (by simp [h])
    exact absurd (Finset.card_erase_lt_of_mem hmγ) (not_lt.2 this)
  have hmδ : m ∉ δ := by simp [hδ]
  have agree : ∀ s : ι → ℝ, s m = 0 → Fm δ A *ᵥ s = Fm γ A *ᵥ s := by
    intro s hs
    ext i
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m
    · rw [hj, hs, mul_zero, mul_zero]
    · have : j ∈ δ ↔ j ∈ γ := by simp [hδ, hj]
      simp only [Fm_col, this]
  -- `e_m` is not in the range of `Fm γ A`
  have hrange : ∀ g, Fm γ A *ᵥ g ≠ Pi.single m 1 := by
    intro g hg
    have hs : Function.Surjective (Fm γ A).mulVec := by
      intro y
      have hu : IsUnit (Fm δ A).det := isUnit_iff_ne_zero.2 (by rwa [det_Fm])
      set s := (Fm δ A)⁻¹ *ᵥ y with hs
      have hsy : Fm δ A *ᵥ s = y := by rw [hs, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      have hem : Fm δ A *ᵥ (Pi.single m 1 : ι → ℝ) = Pi.single m 1 := by
        rw [mulVec_single_one]; ext i
        simp [Matrix.col, Fm_col, hmδ, Matrix.one_apply, Pi.single_apply]
      refine ⟨s - s m • Pi.single m 1 + s m • g, ?_⟩
      change Fm γ A *ᵥ _ = y
      rw [mulVec_add, mulVec_smul, hg, ← agree _ (by simp), mulVec_sub, mulVec_smul, hem, hsy]
      abel
    have := (Matrix.mulVec_surjective_iff_isUnit).1 hs
    rw [Matrix.isUnit_iff_isUnit_det, det_Fm, hγ0] at this
    exact not_isUnit_zero this
  have hx0o : x0 ∈ Orth γ := fun i => ⟨fun h => (x0neg i h).le, fun h => (x0pos i h).le⟩
  have hfx : f A x0 = f A x1 := by
    rw [f_orth A γ x0 hx0o, f_orth A δ x1 x1δ, agree _ x1m, hx0, mulVec_sub, mulVec_smul, hv,
      smul_zero, sub_zero]
  obtain ⟨C, hC, H⟩ := hA
  have hU : {y : ι → ℝ | y ∈ Orth γ} ∈ 𝓝 x0 := by
    have : ∀ i, ∀ᶠ y : ι → ℝ in 𝓝 x0, (i ∈ γ → y i ≤ 0) ∧ (i ∉ γ → 0 ≤ y i) := by
      intro i
      by_cases h : i ∈ γ
      · filter_upwards [(continuous_apply i).continuousAt.eventually_lt continuousAt_const (x0neg i h)]
          with y hy using ⟨fun _ => hy.le, fun h' => (h' h).elim⟩
      · filter_upwards [continuousAt_const.eventually_lt (continuous_apply i).continuousAt (x0pos i h)]
          with y hy using ⟨fun h' => (h h').elim, fun _ => hy.le⟩
    exact eventually_all.2 this
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hU
  set ε := r / (C + 1) with hε
  have hε0 : 0 < ε := by positivity
  have x2 : x1 + ε • Pi.single m 1 ∈ Orth δ := by
    intro i
    by_cases him : i = m
    · subst him; simp [hmδ, x1m, hε0.le]
    · simpa [him] using x1δ i
  have hem : Fm δ A *ᵥ (Pi.single m 1 : ι → ℝ) = Pi.single m 1 := by
    rw [mulVec_single_one]; ext i
    simp [Matrix.col, Fm_col, hmδ, Matrix.one_apply, Pi.single_apply]
  have hf2 : f A (x1 + ε • Pi.single m 1) = f A x0 + ε • Pi.single m 1 := by
    rw [f_orth A δ _ x2, mulVec_add, mulVec_smul, hem, ← f_orth A δ x1 x1δ, hfx]
  obtain ⟨y, hy, hyd⟩ := H x0 (f A (x1 + ε • Pi.single m 1)) (by rw [K_eq]; exact ⟨_, rfl⟩)
  rw [hf2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le] at hyd
  have hn1 : ‖(Pi.single m 1 : ι → ℝ)‖ = 1 := norm_e m
  rw [hn1, mul_one] at hyd
  have hyO : y ∈ Orth γ := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    refine hyd.trans_lt ?_
    rw [hε, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [hf2, f_orth A γ y hyO, f_orth A γ x0 hx0o] at hy
  apply hrange (ε⁻¹ • (y - x0))
  rw [mulVec_smul, mulVec_sub, hy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]

lemma LipF.ppt {A : Matrix ι ι ℝ} (h : LipF A) (hA : Nondegenerate A) (γ : Finset ι) :
    LipF (ppt A γ) := by
  obtain ⟨C, hC, H⟩ := h
  obtain ⟨B, hB, hB'⟩ := mulVec_bound (Cm γ A)
  refine ⟨C * B, by positivity, fun x p hp => ?_⟩
  obtain ⟨y, h1, h2⟩ := H (flip γ x) _ ((K_ppt hA γ p).2 hp)
  have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm hA γ)
  refine ⟨flip γ y, ?_, ?_⟩
  · rw [← f_flip A γ (hA γ)] at h1
    have := congrArg ((Cm γ A)⁻¹ *ᵥ ·) h1
    simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
  · have e : flip γ y - x = flip γ (y - flip γ x) := by rw [← flip_sub, flip_flip]
    rw [e, norm_flip]
    refine h2.trans ?_
    rw [← f_flip A γ (hA γ), flip_flip, ← mulVec_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB' _) hC

/-- The two special points used for a fold `M_ii < 0` and a pivot `M_jj < 0` with `M_ij > 0`:
`q ≥ 0` vanishes only at `i`, and `q` is also the value at a point `x2` of an open orthant. -/
lemma two_points {M : Matrix ι ι ℝ} {i j : ι} (hij : i ≠ j) (hj : M j j < 0) (h : 0 < M i j) :
    ∃ q x2 : ι → ℝ, Base q {i} ∧ (∀ k, x2 k ≠ 0) ∧ 0 < x2 i ∧ f M x2 = q := by
  set x2 : ι → ℝ := fun k => if k = j then -1 else if k = i then M i j else |M k j| + 1 with hx2
  have hng : ng x2 = Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [ng, hx2]
    · have : 0 ≤ x2 k := by
        by_cases hki : k = i
        · subst hki; simp [hx2, hij, h.le]
        · simp only [hx2, hk, hki, ite_false]; positivity
      simp only [ng, Pi.single_apply, hk, ite_false]
      exact max_eq_right (by linarith)
  have hf : ∀ k, f M x2 k = max (x2 k) 0 - M k j := by
    intro k; simp [f, hng, ps, Matrix.col]
  refine ⟨f M x2, x2, ⟨?_, ?_⟩, ?_, by simp [hx2, hij, h], rfl⟩
  · intro k hk
    rw [Finset.mem_singleton] at hk; subst hk
    rw [hf]; simp [hx2, hij, h.le]
  · intro k hk
    rw [Finset.mem_singleton] at hk
    rw [hf]
    by_cases hkj : k = j
    · subst hkj; simp [hx2, hj]
    · simp only [hx2, hk, hkj, ite_false]
      rw [max_eq_left (by positivity)]
      linarith [le_abs_self (M k j)]
  · intro k
    by_cases hkj : k = j
    · simp [hx2, hkj]
    · by_cases hki : k = i
      · subst hki; simp [hx2, hij, h.ne']
      · simp only [hx2, hkj, hki, ite_false]; positivity

omit [DecidableEq ι] in
lemma fold_nonneg {M : Matrix ι ι ℝ} {i : ι} {y : ι → ℝ}
    (hy : y ∈ Pos {i}) : f M y i = max (y i) 0 - M i i * max (-y i) 0 := by
  simp only [f, Pi.sub_apply, ps]
  congr 1
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · rfl
  · intro k _ hk
    have := hy k (by simpa using hk)
    simp only [ng]; rw [max_eq_right (by linarith), mul_zero]
  · simp

lemma sign_of_lipF {M : Matrix ι ι ℝ} (hL : LipF M) {i j : ι} (hi : M i i < 0) (hj : M j j < 0) :
    M i j ≤ 0 := by
  by_contra h
  push Not at h
  have hij : i ≠ j := by rintro rfl; linarith
  obtain ⟨q, x2, hq, hx2, hx2i, hf⟩ := two_points hij hj h
  obtain ⟨C, hC, H⟩ := hL
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 ((isOpen_Pos {i}).mem_nhds hq.off)
  set ε := min (x2 i) (r / (C + 1)) with hε
  have hε0 : 0 < ε := lt_min hx2i (by positivity)
  set x3 : ι → ℝ := x2 - ε • Pi.single i 1 with hx3
  have hf3 : f M x3 = q - ε • Pi.single i 1 := by
    have h1 : ng x3 = ng x2 := by
      ext k; by_cases hk : k = i
      · subst hk
        have : 0 ≤ x3 k := by simp [hx3, hε]
        simp only [ng]; rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      · simp [ng, hx3, hk]
    have h2 : ps x3 = ps x2 - ε • Pi.single i 1 := by
      ext k; by_cases hk : k = i
      · subst hk
        have : 0 ≤ x3 k := by simp [hx3, hε]
        simp only [ps, Pi.sub_apply]; rw [max_eq_left this, max_eq_left hx2i.le]; simp [hx3]
      · simp [ps, hx3, hk]
    rw [f, h1, h2, ← hf, f]; abel
  obtain ⟨y, h1, h2⟩ := H q (f M x3) (by rw [K_eq]; exact ⟨_, rfl⟩)
  rw [f_nonneg M q hq.nonneg, hf3, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hε0.le] at h2
  have hn1 : ‖(Pi.single i 1 : ι → ℝ)‖ = 1 := norm_e i
  rw [hn1, mul_one] at h2
  have hy : y ∈ Pos {i} := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    refine h2.trans_lt ?_
    have : ε ≤ r / (C + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have h3 := congrFun (h1.trans hf3) i
  rw [fold_nonneg hy] at h3
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    hq.on i (by simp)] at h3
  have h4 := le_max_right (y i) 0
  have h5 := mul_nonpos_of_nonpos_of_nonneg hi.le (le_max_right (-y i) 0)
  linarith

theorem B0_of_lipschitzian (A : Matrix ι ι ℝ) (h : Lipschitzian A) : B0 A := by
  have h1 := lipF_of_lipschitzian h
  have h2 := nondeg_of_lipF h1
  exact ⟨h2, fun γ i j => sign_of_lipF (h1.ppt h2 γ)⟩
#print axioms B0_of_lipschitzian
end BLOCK
