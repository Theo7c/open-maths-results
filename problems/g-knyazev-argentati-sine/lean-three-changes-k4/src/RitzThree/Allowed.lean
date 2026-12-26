import RitzThree.Mirror

/-!
Module S1: the closed convex set of Hermitian matrices whose trace against every Hermitian `A` is at
most `∑ s_r(A) σ_r`; attainment of the bound; the norm bound.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-- All Hermitian `D` with `tr A D ≤ s₁(A) σ₁ + … + s_n(A) σ_n` for every Hermitian `A`. -/
def Allowed (d : ℕ) {n : ℕ} (c : Fin n → ℝ) : Set (Mat d d) :=
  {D | D.IsHermitian ∧ ∀ (A : Mat d d) (hA : A.IsHermitian), (A * D).trace.re ≤ Rc A hA c}

theorem allowed_attained {d n : ℕ} (hd : 2 * n ≤ d) (c : Fin n → ℝ) (hm : Monotone c)
    (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (A : Mat d d) (hA : A.IsHermitian) :
    ∃ D ∈ Allowed d c, (A * D).trace.re = Rc A hA c := by
  obtain ⟨U, lam, -, hlam, hU1, hU2, hdA⟩ := sp_diag A hA
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  have hdot : ∀ (A' : Mat d d) (hA' : A'.IsHermitian),
      ∑ i ∈ Finset.range d, (eigs A' hA').getD i 0 * vfun d c i = Rc A' hA' c := fun A' hA' =>
    dot_vfun A' hA' c h1 hr hrk (by omega)
  obtain ⟨D, hDdef⟩ : ∃ D : Mat d d, D = U * lkD (fun i : Fin d => vfun d c i) * Uᴴ := ⟨_, rfl⟩
  have hD : D.IsHermitian := by
    rw [hDdef]
    exact isHermitian_mul_mul_conjTranspose U (lkD_herm _)
  have heig : ∀ i : Fin d, (eigs D hD).getD i.val 0 = vfun d c i := fun i =>
    lk_eigs_of_diag D U hD _ (vfun_anti d c hm h0) hU2 hDdef i
  refine ⟨D, ⟨hD, fun A' hA' => ?_⟩, ?_⟩
  · refine (sp_trace_le_eigs A' D hA' hD).trans (le_of_eq ?_)
    rw [← hdot A' hA']
    exact Finset.sum_congr rfl fun i hi => by
      rw [show (eigs D hD).getD i 0 = vfun d c i from heig ⟨i, Finset.mem_range.1 hi⟩]
  · have h2 : A * D = U * lkD (fun i : Fin d => lam i * vfun d c i) * Uᴴ := by
      have h3 : (U * lkD lam * Uᴴ) * (U * lkD (fun i : Fin d => vfun d c i) * Uᴴ) =
          U * (lkD lam * (Uᴴ * U) * lkD (fun i : Fin d => vfun d c i)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [hDdef]
      conv_lhs => rw [hdA]
      rw [h3, hU1, Matrix.mul_one, lkD_mul]
    rw [h2, tr_conj U hU1, ← hdot A hA,
      ← Fin.sum_univ_eq_sum_range (fun i => (eigs A hA).getD i 0 * vfun d c i) d]
    exact Finset.sum_congr rfl fun i _ => by rw [hlam i]

theorem allowed_convex {d n : ℕ} (c : Fin n → ℝ) : Convex ℝ (Allowed d c) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨?_, fun A hA => ?_⟩
  · show (a • P + b • Q)ᴴ = a • P + b • Q
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hP.1.eq, hQ.1.eq, star_trivial,
      star_trivial]
  · have h1 := mul_le_mul_of_nonneg_left (hP.2 A hA) ha
    have h2 := mul_le_mul_of_nonneg_left (hQ.2 A hA) hb
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have h3 : a * Rc A hA c + b * Rc A hA c = Rc A hA c := by rw [← add_mul, hab, one_mul]
    linarith

theorem allowed_closed {d n : ℕ} (c : Fin n → ℝ) : IsClosed (Allowed d c) := by
  have h : Allowed d c = {D : Mat d d | Dᴴ = D} ∩
      ⋂ (A : Mat d d), ⋂ (hA : A.IsHermitian), {D : Mat d d | (A * D).trace.re ≤ Rc A hA c} := by
    ext D
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [h]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter ?_
  refine isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  exact Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace

/-! ## The norm bound, by testing with `z z*` -/

/-- `z z*` -/
def outer {d : ℕ} (z : Fin d → ℂ) : Mat d d := Matrix.of fun s t => z s * star (z t)

theorem outer_herm {d : ℕ} (z : Fin d → ℂ) : (outer z).IsHermitian := by
  ext s t
  show star (z t * star (z s)) = z s * star (z t)
  rw [star_mul, star_star]

theorem outer_mulVec {d : ℕ} (z x : Fin d → ℂ) : outer z *ᵥ x = ip z x • z := by
  funext s
  show ∑ t, z s * star (z t) * x t = (∑ t, star (z t) * x t) * z s
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem outer_form {d : ℕ} (z x : Fin d → ℂ) :
    (star x ⬝ᵥ (outer z *ᵥ x)).re = ‖ip z x‖ ^ 2 := by
  have h : ip x (ip z x • z) = star (ip z x) * ip z x := by
    rw [ip_smul_right, ip_swap z x, mul_comm]
  have h2 : star x ⬝ᵥ (outer z *ᵥ x) = star (ip z x) * ip z x := by
    rw [outer_mulVec]
    exact h
  rw [h2, sp_star_mul, Complex.ofReal_re]

theorem outer_trace {d : ℕ} (z : Fin d → ℂ) (D : Mat d d) :
    (outer z * D).trace = star z ⬝ᵥ (D *ᵥ z) := by
  show ∑ s, ∑ t, z s * star (z t) * D t s = ∑ t, star (z t) * ∑ s, D t s * z s
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem outer_Rc {d n : ℕ} (z : Fin d → ℂ) (c : Fin n → ℝ) :
    Rc (outer z) (outer_herm z) c ≤ (star z ⬝ᵥ z).re * sn c 0 := by
  have hz : 0 ≤ (star z ⬝ᵥ z).re := by
    rw [sp_norm_dot]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hge : ∀ i : ℕ, i < d → 0 ≤ (eigs _ (outer_herm z)).getD i 0 := fun i hi =>
    eig_top_ge _ (outer_herm z) 0 (fun x => by
      rw [zero_mul, outer_form]
      exact sq_nonneg _) ⟨i, hi⟩
  have htop : 0 < d → (eigs _ (outer_herm z)).getD 0 0 ≤ (star z ⬝ᵥ z).re := by
    intro hd
    have h1 := sp_trace_eq_eigs _ (outer_herm z)
    have h2 : (outer z).trace = star z ⬝ᵥ z := by
      have h3 := outer_trace z 1
      rwa [Matrix.mul_one, one_mulVec] at h3
    rw [← h2, h1]
    exact Finset.single_le_sum (f := fun i => (eigs _ (outer_herm z)).getD i 0)
      (fun i hi => hge i (Finset.mem_range.1 hi)) (Finset.mem_range.2 hd)
  have hsmall : ∀ i : ℕ, 1 ≤ i → i < d → (eigs _ (outer_herm z)).getD i 0 ≤ 0 := by
    intro i h1 hi
    refine lk_top_le _ (outer_herm z) (fun _ : Fin 1 => ipL z) 0 i hi
      (by rw [Fintype.card_fin]; exact h1) fun v hv => ?_
    have h2 : ip z v = 0 := hv 0
    show (star v ⬝ᵥ (outer z *ᵥ v)).re ≤ _
    rw [outer_form, h2, norm_zero, zero_mul]
    norm_num
  have hterm : ∀ j : ℕ, spread _ (outer_herm z) (j + 1) * sn c j ≤
      if j = 0 then (star z ⬝ᵥ z).re * sn c 0 else 0 := by
    intro j
    by_cases hj : 1 ≤ j + 1 ∧ 2 * (j + 1) ≤ d
    · have hs : spread _ (outer_herm z) (j + 1) = (eigs _ (outer_herm z)).getD j 0 -
          (eigs _ (outer_herm z)).getD (d - (j + 1)) 0 := if_pos hj
      have h3 := hge (d - (j + 1)) (by omega)
      rw [hs]
      split_ifs with h0
      · subst h0
        exact mul_le_mul_of_nonneg_right (by linarith [htop (by omega)]) (sn_nonneg c 0)
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hsmall j (by omega) (by omega)])
          (sn_nonneg c j)
    · rw [sp_spread_of_not _ _ _ hj, zero_mul]
      split_ifs
      · exact mul_nonneg hz (sn_nonneg c 0)
      · exact le_rfl
  unfold Rc
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hz (sn_nonneg c 0)

theorem Rc_neg {d n : ℕ} (A : Mat d d) (hA : A.IsHermitian) (hA' : (-A).IsHermitian)
    (c : Fin n → ℝ) : Rc (-A) hA' c = Rc A hA c := by
  unfold Rc
  exact Finset.sum_congr rfl fun j _ => by rw [spread_neg A hA hA']

/-- Elements of `Allowed` have norm at most `σ₁`. -/
theorem allowed_norm {d n : ℕ} (c : Fin n → ℝ) (D : Mat d d) (hD : D ∈ Allowed d c)
    (z : Fin d → ℂ) : |(star z ⬝ᵥ (D *ᵥ z)).re| ≤ sn c 0 * (star z ⬝ᵥ z).re := by
  have h1 := hD.2 _ (outer_herm z)
  have h2 := hD.2 _ (outer_herm z).neg
  rw [Rc_neg _ (outer_herm z), Matrix.neg_mul, trace_neg, Complex.neg_re] at h2
  rw [outer_trace] at h1 h2
  have h3 := outer_Rc z c
  rw [mul_comm] at h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.allowed_attained
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.allowed_closed
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.allowed_norm
