import RitzThree.Allowed

/-!
Module S2: the certificate for three changes with alternating signs, in dimension three, by strict
separation from the `k = 3` theorem. The latter is a hypothesis `RegistryK3` here.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. A real functional on matrices is a trace -/

theorem single_split {d : ℕ} (i j : Fin d) (z : ℂ) :
    (Matrix.single i j z : Mat d d) =
      z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
  rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
  congr 1
  rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

theorem functional_rep {d : ℕ} (F : Mat d d →ₗ[ℝ] ℝ) :
    ∃ A : Mat d d, A.IsHermitian ∧ ∀ D : Mat d d, D.IsHermitian → F D = (A * D).trace.re := by
  obtain ⟨B, hB⟩ : ∃ B : Mat d d, ∀ j i, B j i =
      (⟨F (Matrix.single i j 1), -F (Matrix.single i j Complex.I)⟩ : ℂ) :=
    ⟨Matrix.of fun j i => ⟨F (Matrix.single i j 1), -F (Matrix.single i j Complex.I)⟩,
      fun _ _ => rfl⟩
  have h1 : ∀ D : Mat d d, F D = (B * D).trace.re := by
    intro D
    conv_lhs => rw [Matrix.matrix_eq_sum_single D]
    rw [map_sum]
    have h2 : (B * D).trace.re = ∑ j, ∑ i, (B j i * D i j).re := by
      show (∑ j, ∑ i, B j i * D i j).re = _
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.re_sum _ _
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [single_split, map_add, map_smul, map_smul, hB, Complex.mul_re, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨((1 / 2 : ℝ) : ℂ) • (B + Bᴴ), ?_, fun D hD => ?_⟩
  · show (((1 / 2 : ℝ) : ℂ) • (B + Bᴴ))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal, add_comm Bᴴ]
  · have h3 : (Bᴴ * D).trace.re = (B * D).trace.re := by
      have h4 : Bᴴ * D = (D * B)ᴴ := by rw [conjTranspose_mul, hD.eq]
      rw [h4, trace_conjTranspose, Matrix.trace_mul_comm D B, Complex.star_def, Complex.conj_re]
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.add_mul, trace_add,
      Complex.add_re, h3, h1 D]
    ring

/-! ## 2. The compact convex sets -/

/-- Hermitian contractions of trace one fixing `x`. The contraction property is written in a form
that is linear in `M`. -/
structure Good (M : Mat 3 3) (x : Fin 3 → ℂ) : Prop where
  herm : M.IsHermitian
  tr : M.trace = 1
  fix : M *ᵥ x = x
  bd : ∀ v w : Fin 3 → ℂ,
    (star w ⬝ᵥ (M *ᵥ v)).re ≤ ((star v ⬝ᵥ v).re + (star w ⬝ᵥ w).re) / 2

theorem Good.form_le {M : Mat 3 3} {x : Fin 3 → ℂ} (h : Good M x) (v : Fin 3 → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  have h1 := h.bd v v
  linarith

theorem Good.form_ge {M : Mat 3 3} {x : Fin 3 → ℂ} (h : Good M x) (v : Fin 3 → ℂ) :
    -(star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have h1 := h.bd v (-v)
  rw [star_neg, neg_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg, Complex.neg_re] at h1
  linarith

theorem good_convex (x : Fin 3 → ℂ) : Convex ℝ {M | Good M x} := by
  intro P hP Q hQ a b ha hb hab
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine ⟨?_, ?_, ?_, fun v w => ?_⟩
  · show (a • P + b • Q)ᴴ = a • P + b • Q
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hP.herm.eq, hQ.herm.eq,
      star_trivial, star_trivial]
  · rw [trace_add, trace_smul, trace_smul, hP.tr, hQ.tr, Complex.real_smul, Complex.real_smul,
      mul_one, mul_one, hab']
  · rw [add_mulVec, smul_mulVec, smul_mulVec, hP.fix, hQ.fix, ← add_smul, hab, one_smul]
  · have h1 := mul_le_mul_of_nonneg_left (hP.bd v w) ha
    have h2 := mul_le_mul_of_nonneg_left (hQ.bd v w) hb
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    obtain ⟨t, ht⟩ : ∃ t, t = ((star v ⬝ᵥ v).re + (star w ⬝ᵥ w).re) / 2 := ⟨_, rfl⟩
    rw [← ht] at h1 h2 ⊢
    have h3 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    linarith

theorem good_closed (x : Fin 3 → ℂ) : IsClosed {M | Good M x} := by
  have h : {M | Good M x} = ({M : Mat 3 3 | Mᴴ = M} ∩ {M : Mat 3 3 | M.trace = 1}) ∩
      ({M : Mat 3 3 | M *ᵥ x = x} ∩ ⋂ (v : Fin 3 → ℂ), ⋂ (w : Fin 3 → ℂ),
        {M : Mat 3 3 | (star w ⬝ᵥ (M *ᵥ v)).re ≤ ((star v ⬝ᵥ v).re + (star w ⬝ᵥ w).re) / 2}) := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨⟨h.herm, h.tr⟩, h.fix, h.bd⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  rw [h]
  refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_eq continuous_id.matrix_trace continuous_const)).inter
    ((isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const).inter ?_)
  refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_le ?_ continuous_const
  exact Complex.continuous_re.comp
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

theorem good_entry {M : Mat 3 3} {x : Fin 3 → ℂ} (h : Good M x) (i j : Fin 3) : ‖M i j‖ ≤ 2 := by
  have key : ∀ a : ℂ, ‖a‖ = 1 → (star a * M i j).re ≤ 1 := by
    intro a ha
    have h1 := h.bd (Pi.single j 1) (a • Pi.single i 1)
    have h2 : star (a • (Pi.single i (1 : ℂ) : Fin 3 → ℂ)) ⬝ᵥ (M *ᵥ Pi.single j 1) =
        star a * M i j := by
      rw [star_smul, smul_dotProduct, ip_e, mulVec_e, smul_eq_mul]
    have h3 := form_e (1 : Mat 3 3) a i
    rw [one_mulVec, Matrix.one_apply_eq, ha, Complex.one_re] at h3
    rw [h2, h3, ip_e, Pi.single_eq_same, Complex.one_re] at h1
    linarith
  have h1 := key 1 norm_one
  have h2 := key (-1) (by rw [norm_neg, norm_one])
  have h3 := key Complex.I Complex.norm_I
  have h4 := key (-Complex.I) (by rw [norm_neg, Complex.norm_I])
  simp only [Complex.star_def, map_one, map_neg, Complex.conj_I, one_mul, neg_mul, neg_neg,
    Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul] at h1 h2 h3 h4
  have h5 := Complex.norm_le_abs_re_add_abs_im (M i j)
  have h6 : |(M i j).re| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : |(M i j).im| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem good_compact (x : Fin 3 → ℂ) : IsCompact {M | Good M x} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 =>
      Metric.closedBall (0 : ℂ) 2) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (X := Fin 3 → Fin 3 → ℂ) h1 (good_closed x) ?_
  intro M hM i _ j _
  exact mem_closedBall_zero_iff.2 (good_entry hM i j)

/-! ## 3. The reflections used for the test -/

theorem col_gram {k : ℕ} (u : Fin k → ℂ) (hu : ip u u = 1) :
    (colsOf ![u])ᴴ * colsOf ![u] = 1 := by
  refine colsOf_iso _ fun p q => ?_
  fin_cases p
  fin_cases q
  exact hu

theorem refl_good (u x : Fin 3 → ℂ) (hu : ip u u = 1) (hx : ip u x = 0) :
    Good (reflP (colsOf ![u])) x := by
  obtain ⟨J, hJ⟩ : ∃ J : Mat 3 1, J = colsOf ![u] := ⟨_, rfl⟩
  have hJJ : Jᴴ * J = 1 := by
    rw [hJ]
    exact col_gram u hu
  rw [← hJ]
  have hP : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    have h : (J * Jᴴ) * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
    rw [h, hJJ, Matrix.mul_one]
  have hsq : (reflP J)ᴴ * reflP J = 1 := by
    rw [(reflP_herm J).eq]
    unfold reflP
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hP, smul_smul]
    module
  refine ⟨reflP_herm J, ?_, ?_, fun v w => ?_⟩
  · unfold reflP
    rw [trace_sub, trace_smul, Matrix.trace_mul_comm, hJJ, Matrix.trace_one, Matrix.trace_one,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    norm_num
  · have h : Jᴴ *ᵥ x = 0 := by
      funext p
      fin_cases p
      rw [hJ]
      exact hx
    unfold reflP
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero]
  · have h1 := lkN_nonneg (w - reflP J *ᵥ v)
    rw [lkN_sub, lk_iso _ hsq] at h1
    have h2 : lkN v = (star v ⬝ᵥ v).re := rfl
    have h3 : lkN w = (star w ⬝ᵥ w).re := rfl
    have h4 : lkR w (reflP J *ᵥ v) = (star w ⬝ᵥ (reflP J *ᵥ v)).re := rfl
    rw [h2, h3, h4] at h1
    linarith

theorem refl_trace (H : Mat 3 3) (u : Fin 3 → ℂ) :
    (H * reflP (colsOf ![u])).trace.re = H.trace.re - 2 * (star u ⬝ᵥ (H *ᵥ u)).re := by
  have h1 : (H * (colsOf ![u] * (colsOf ![u])ᴴ)).trace = star u ⬝ᵥ (H *ᵥ u) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    unfold Matrix.trace
    rw [Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_assoc]
    rfl
  unfold reflP
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, trace_sub, trace_smul, h1, Complex.sub_re,
    smul_eq_mul]
  congr 1
  rw [Complex.mul_re]
  norm_num

/-- A unit vector orthogonal to `x` with Rayleigh quotient at least the middle eigenvalue. -/
theorem mid_ge (H : Mat 3 3) (hH : H.IsHermitian) (x : Fin 3 → ℂ) :
    ∃ u, ip u u = 1 ∧ ip u x = 0 ∧ (eigs H hH).getD 1 0 ≤ (star u ⬝ᵥ (H *ᵥ u)).re := by
  obtain ⟨U, lam, hlam, hg, -, hU, hd⟩ := sp_diag H hH
  obtain ⟨v, hv, hz⟩ := sp_exists_ne_zero (E := Fin 3 → ℂ) ![spCoord U 2, ipL x] (by
    rw [Fintype.card_fin, Module.finrank_fin_fun]
    norm_num)
  have h0 : spCoord U 2 v = 0 := hz 0
  have h1 : ip x v = 0 := hz 1
  have h2 := sp_window_lower (spCoord U) lam hlam v 1 (by
    intro j hj
    have hj' : j = 2 := by
      have := Finset.mem_Ioi.1 hj
      revert this
      revert j
      decide
    rw [hj', h0])
  rw [sp_coord_norm U hU, sp_coord_form H U lam hd] at h2
  obtain ⟨r, -, hr⟩ := normalize v hv
  refine ⟨(r : ℂ) • v, hr, ?_, ?_⟩
  · refine ip_symm_zero ?_
    rw [ip_smul_right, h1, mul_zero]
  · have h3 := form_smul H (r : ℂ) v
    have h4 := form_smul (1 : Mat 3 3) (r : ℂ) v
    rw [one_mulVec, one_mulVec] at h4
    have h5 : (star ((r : ℂ) • v) ⬝ᵥ ((r : ℂ) • v)).re = 1 := by
      rw [show star ((r : ℂ) • v) ⬝ᵥ ((r : ℂ) • v) = 1 from hr, Complex.one_re]
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖(r : ℂ)‖)
    have h7 : (eigs H hH).getD 1 0 = lam 1 := hg 1
    rw [h3, h7]
    calc lam 1 = lam 1 * (‖(r : ℂ)‖ ^ 2 * (star v ⬝ᵥ v).re) := by rw [← h4, mul_one]
      _ = ‖(r : ℂ)‖ ^ 2 * (lam 1 * (star v ⬝ᵥ v).re) := by ring
      _ ≤ _ := h6

theorem mid_le (H : Mat 3 3) (hH : H.IsHermitian) (x : Fin 3 → ℂ) :
    ∃ u, ip u u = 1 ∧ ip u x = 0 ∧ (star u ⬝ᵥ (H *ᵥ u)).re ≤ (eigs H hH).getD 1 0 := by
  obtain ⟨u, h1, h2, h3⟩ := mid_ge (-H) hH.neg x
  refine ⟨u, h1, h2, ?_⟩
  rw [lk_eigs_neg H hH hH.neg 1 (by norm_num), neg_mulVec, dotProduct_neg, Complex.neg_re] at h3
  linarith

/-! ## 4. The case `k = 3` -/

theorem k3_alt (h3 : RegistryK3) {d : ℕ} (A : Mat d d) (X Y : Mat d 3) (γ : Fin 3 → ℝ)
    (hP : Principal X Y γ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) :
    change hX hY 0 - change hX hY 1 + change hX hY 2 ≤ Rc A hA γ := by
  have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  have h := h3 d A X Y hA hX hY hM hP.1 hP.2.1 3 le_rfl
  have h1 : topSum ((List.finRange 3).map fun i : Fin 3 => |change hX hY i|) 3 =
      ∑ i : Fin 3, |change hX hY i| := by
    obtain ⟨L, hL⟩ : ∃ L : List ℝ, L = (List.finRange 3).map fun i : Fin 3 => |change hX hY i| :=
      ⟨_, rfl⟩
    have hp : ((L : Multiset ℝ).sort (· ≤ ·)).reverse.Perm L :=
      (List.reverse_perm _).trans (Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _))
    have hlen : ((L : Multiset ℝ).sort (· ≤ ·)).reverse.length ≤ 3 := by
      rw [hp.length_eq, hL, List.length_map, List.length_finRange]
    rw [Fin.sum_univ_def, ← hL]
    unfold topSum
    rw [List.take_of_length_le hlen, hp.sum_eq]
  have h2 : ∑ j ∈ Finset.range 3, spread A hA (j + 1) * (sines X Y hM).getD j 0 = Rc A hA γ :=
    rhs_eq_Rm A X Y γ hA hP hM 3 le_rfl
  rw [h2] at h
  have h4 : ∑ i : Fin 3, |change hX hY i| ≤ Rc A hA γ := by
    rw [← h1]
    exact h
  rw [Fin.sum_univ_three] at h4
  linarith [le_abs_self (change hX hY 0), neg_abs_le (change hX hY 1), le_abs_self (change hX hY 2)]

/-! ## 5. Separation -/

theorem diff_trace {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (M N : Mat k k) :
    (A * diff X Y M N).trace.re =
      ((Xᴴ * A * X) * M).trace.re - ((Yᴴ * A * Y) * N).trace.re := by
  unfold diff
  rw [Matrix.mul_sub, trace_sub, lk_tr_move, lk_tr_move, Matrix.trace_mul_comm M,
    Matrix.trace_mul_comm N, Complex.sub_re]

/-- **Certificate.** `M` and `N` fix the prescribed vectors `x` and `y`. -/
theorem three_cert (h3 : RegistryK3) {d : ℕ} (hd : 6 ≤ d) (X Y : Mat d 3) (γ : Fin 3 → ℝ)
    (hP : Principal X Y γ) (x y : Fin 3 → ℂ) :
    ∃ M N : Mat 3 3, Good M x ∧ Good N y ∧ diff X Y M N ∈ Allowed d γ := by
  by_contra hno
  obtain ⟨L, hL⟩ : ∃ L : Mat 3 3 × Mat 3 3 →ₗ[ℝ] Mat d d, ∀ p, L p = diff X Y p.1 p.2 := by
    refine ⟨{ toFun := fun p => diff X Y p.1 p.2, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
    · intro p q
      show X * (p.1 + q.1) * Xᴴ - Y * (p.2 + q.2) * Yᴴ =
        (X * p.1 * Xᴴ - Y * p.2 * Yᴴ) + (X * q.1 * Xᴴ - Y * q.2 * Yᴴ)
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      abel
    · intro a p
      show X * (a • p.1) * Xᴴ - Y * (a • p.2) * Yᴴ = a • (X * p.1 * Xᴴ - Y * p.2 * Yᴴ)
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_sub]
  have hLc : Continuous L := by
    have h : (L : Mat 3 3 × Mat 3 3 → Mat d d) = fun p => X * p.1 * Xᴴ - Y * p.2 * Yᴴ := funext hL
    rw [h]
    exact ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).sub
      ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const)
  have : LocallyConvexSpace ℝ (Mat d d) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin d → Fin d → ℂ))
  have hdisj : Disjoint (L '' ({M | Good M x} ×ˢ {N | Good N y})) (Allowed d γ) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨M, N⟩, ⟨hM, hN⟩, rfl⟩ hD
    rw [hL] at hD
    exact hno ⟨M, N, hM, hN, hD⟩
  obtain ⟨F, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed
    (((good_convex x).prod (good_convex y)).linear_image L)
    (((good_compact x).prod (good_compact y)).image hLc) (allowed_convex γ) (allowed_closed γ) hdisj
  obtain ⟨A₁, hA₁, hF⟩ := functional_rep (F : Mat d d →ₗ[ℝ] ℝ)
  have hF' : ∀ D : Mat d d, D.IsHermitian → F D = (A₁ * D).trace.re := hF
  have hA : (-A₁).IsHermitian := hA₁.neg
  have hneg : ∀ D : Mat d d, D.IsHermitian → ((-A₁) * D).trace.re = -F D := by
    intro D hD
    rw [hF' D hD, Matrix.neg_mul, trace_neg, Complex.neg_re]
  obtain ⟨D, hD, hDe⟩ := allowed_attained hd γ hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2 _ hA
  have hX := isHermitian_conjTranspose_mul_mul X hA
  have hY := isHermitian_conjTranspose_mul_mul Y hA
  obtain ⟨u, hu1, hu2, hu3⟩ := mid_ge _ hX x
  obtain ⟨w, hw1, hw2, hw3⟩ := mid_le _ hY y
  have hg1 := refl_good u x hu1 hu2
  have hg2 := refl_good w y hw1 hw2
  have h1 := hs _ ⟨(reflP (colsOf ![u]), reflP (colsOf ![w])), ⟨hg1, hg2⟩, rfl⟩
  rw [hL] at h1
  have h2 := ht D hD
  have h4 := hneg D hD.1
  have h5 := hneg _ (diff_herm X Y _ _ hg1.herm hg2.herm)
  rw [diff_trace, refl_trace, refl_trace, sp_trace_eq_eigs _ hX, sp_trace_eq_eigs _ hY] at h5
  have h6 := k3_alt h3 (-A₁) X Y γ hP hA hX hY
  unfold Endpoint.change at h6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h5
  change (eigs _ hX).getD 0 0 - (eigs _ hY).getD 0 0 - ((eigs _ hX).getD 1 0 - (eigs _ hY).getD 1 0) +
    ((eigs _ hX).getD 2 0 - (eigs _ hY).getD 2 0) ≤ _ at h6
  linarith

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.functional_rep
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.good_compact
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.three_cert
