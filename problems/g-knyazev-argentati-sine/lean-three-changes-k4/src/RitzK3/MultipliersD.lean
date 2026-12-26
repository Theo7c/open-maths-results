/-
LINK 3, part D. First-order tools: derivatives along sequences, Cayley curves, and difference
quotients of ordered eigenvalues along a subsequence. No spectral gap is used.
-/
import RitzK3.LinksA

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix Filter Topology
open scoped ComplexOrder

/-! ## 1. First-order expansions along a sequence -/

/-- `f m = f0 + t m • D m` with `D m → f1`. -/
def MlD (t : ℕ → ℝ) {a b : ℕ} (f : ℕ → LkM a b) (f0 f1 : LkM a b) : Prop :=
  ∃ D : ℕ → LkM a b, (∀ m, f m = f0 + (t m : ℂ) • D m) ∧ Tendsto D atTop (𝓝 f1)

variable {t : ℕ → ℝ}

theorem MlD.const {a b : ℕ} (P : LkM a b) : MlD t (fun _ => P) P 0 :=
  ⟨fun _ => 0, fun _ => by rw [smul_zero, add_zero], tendsto_const_nhds⟩

theorem ml_ofReal_lim (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun m => (t m : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp ht0
  rw [Complex.ofReal_zero] at h
  exact h

theorem ml_ent {a b : ℕ} {f : ℕ → LkM a b} {F : LkM a b} (hf : Tendsto f atTop (𝓝 F))
    (i : Fin a) (j : Fin b) : Tendsto (fun m => f m i j) atTop (𝓝 (F i j)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf i) j

theorem ml_tmul {a b c : ℕ} {f : ℕ → LkM a b} {g : ℕ → LkM b c} {F : LkM a b} {G : LkM b c}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun m => f m * g m) atTop (𝓝 (F * G)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun l _ => (ml_ent hf i l).mul (ml_ent hg l j)

theorem MlD.mul (ht0 : Tendsto t atTop (𝓝 0)) {a b c : ℕ} {f : ℕ → LkM a b} {g : ℕ → LkM b c}
    {f0 f1 : LkM a b} {g0 g1 : LkM b c} (hf : MlD t f f0 f1) (hg : MlD t g g0 g1) :
    MlD t (fun m => f m * g m) (f0 * g0) (f1 * g0 + f0 * g1) := by
  obtain ⟨D, hD, hDl⟩ := hf
  obtain ⟨E, hE, hEl⟩ := hg
  refine ⟨fun m => D m * g0 + f0 * E m + (t m : ℂ) • (D m * E m), fun m => ?_, ?_⟩
  · show f m * g m = _
    rw [hD, hE, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_add]
    abel
  · have h1 := ml_tmul hDl (tendsto_const_nhds (x := g0))
    have h2 := ml_tmul (tendsto_const_nhds (x := f0)) hEl
    have h3 := ml_tmul hDl hEl
    have h4 := (h1.add h2).add ((ml_ofReal_lim ht0).smul h3)
    rw [zero_smul, add_zero] at h4
    exact h4

theorem MlD.star {a b : ℕ} {f : ℕ → LkM a b} {f0 f1 : LkM a b} (hf : MlD t f f0 f1) :
    MlD t (fun m => (f m)ᴴ) f0ᴴ f1ᴴ := by
  obtain ⟨D, hD, hDl⟩ := hf
  refine ⟨fun m => (D m)ᴴ, fun m => ?_, ((continuous_id.matrix_conjTranspose).tendsto f1).comp hDl⟩
  have h : Star.star (t m : ℂ) = (t m : ℂ) := Complex.conj_ofReal _
  show (f m)ᴴ = _
  rw [hD, conjTranspose_add, conjTranspose_smul, h]

theorem MlD.comp {a b : ℕ} {f : ℕ → LkM a b} {f0 f1 : LkM a b} (hf : MlD t f f0 f1) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : MlD (fun m => t (φ m)) (fun m => f (φ m)) f0 f1 := by
  obtain ⟨D, hD, hDl⟩ := hf
  exact ⟨fun m => D (φ m), fun m => hD (φ m), hDl.comp hφ.tendsto_atTop⟩

theorem MlD.lim (ht0 : Tendsto t atTop (𝓝 0)) {a b : ℕ} {f : ℕ → LkM a b} {f0 f1 : LkM a b}
    (hf : MlD t f f0 f1) : Tendsto f atTop (𝓝 f0) := by
  obtain ⟨D, hD, hDl⟩ := hf
  have h := (tendsto_const_nhds (x := f0)).add ((ml_ofReal_lim ht0).smul hDl)
  rw [zero_smul, add_zero] at h
  exact h.congr fun m => (hD m).symm

/-! ## 2. Cayley curves -/

theorem ml_skew_form {n : ℕ} (W : LkM n n) (hW : Wᴴ = -W) (v : Fin n → ℂ) :
    lkR v (W *ᵥ v) = 0 := by
  have h := lkR_mulVec W v v
  rw [hW, neg_mulVec, lkR_comm (-(W *ᵥ v)), lkR_neg] at h
  linarith

theorem ml_skew_unit {n : ℕ} (W : LkM n n) (hW : Wᴴ = -W) : IsUnit (1 - W).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  rw [sub_mulVec, one_mulVec] at h1
  have h2 : lkN v = 0 := by
    have h3 := ml_skew_form W hW v
    rw [← sub_eq_zero.1 h1] at h3
    exact h3
  exact hv (lkN_eq_zero v h2.le)

/-- A unitary curve with given skew-Hermitian velocity. -/
theorem ml_cayley {n : ℕ} (S : LkM n n) (hS : Sᴴ = -S) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ Q : ℕ → LkM n n, (∀ m, (Q m)ᴴ * Q m = 1) ∧ MlD t Q 1 S := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → LkM n n, ∀ m, W m = ((t m / 2 : ℝ) : ℂ) • S := ⟨_, fun m => rfl⟩
  have hWs : ∀ m, (W m)ᴴ = -W m := by
    intro m
    have h : Star.star ((t m / 2 : ℝ) : ℂ) = ((t m / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hW, conjTranspose_smul, h, hS, smul_neg]
  have hu : ∀ m, IsUnit (1 - W m).det := fun m => ml_skew_unit _ (hWs m)
  have hu' : ∀ m, IsUnit (1 + W m).det := fun m => by
    have h := ml_skew_unit (-W m) (by rw [conjTranspose_neg, hWs])
    rwa [sub_neg_eq_add] at h
  refine ⟨fun m => (1 - W m)⁻¹ * (1 + W m), fun m => ?_, fun m => (1 - W m)⁻¹ * S, fun m => ?_, ?_⟩
  · have h1 : ((1 - W m)⁻¹ * (1 + W m))ᴴ = (1 - W m) * (1 + W m)⁻¹ := by
      rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_sub,
        conjTranspose_one, hWs, sub_neg_eq_add, ← sub_eq_add_neg]
    have h2 : (1 + W m) * (1 - W m) = (1 - W m) * (1 + W m) := by noncomm_ring
    have h3 : (1 + W m)⁻¹ * (1 - W m)⁻¹ = (1 - W m)⁻¹ * (1 + W m)⁻¹ := by
      rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, h2]
    show ((1 - W m)⁻¹ * (1 + W m))ᴴ * ((1 - W m)⁻¹ * (1 + W m)) = 1
    rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + W m)⁻¹, h3, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (hu' m), Matrix.mul_one, Matrix.mul_nonsing_inv _ (hu m)]
  · have h1 : (1 + W m) = (1 - W m) + (t m : ℂ) • S := by
      have h2 : (t m : ℂ) • S = W m + W m := by
        rw [hW, ← add_smul, ← Complex.ofReal_add, add_halves]
      rw [h2]
      abel
    show (1 - W m)⁻¹ * (1 + W m) = 1 + (t m : ℂ) • ((1 - W m)⁻¹ * S)
    rw [h1, Matrix.mul_add, Matrix.nonsing_inv_mul _ (hu m), Matrix.mul_smul]
  · have h1 : Tendsto (fun m => 1 - W m) atTop (𝓝 (1 : LkM n n)) := by
      have h2 := ml_ofReal_lim (t := fun m => t m / 2) (by simpa using ht0.div_const 2)
      have h3 := (tendsto_const_nhds (x := (1 : LkM n n))).sub (h2.smul_const S)
      rw [zero_smul, sub_zero] at h3
      exact h3.congr fun m => by rw [hW]
    have h2 : Tendsto (fun m => (1 - W m)⁻¹) atTop (𝓝 (1 : LkM n n)) := by
      have h3 := ((continuous_id.matrix_det).tendsto (1 : LkM n n)).comp h1
      have h4 := ((continuous_id.matrix_adjugate).tendsto (1 : LkM n n)).comp h1
      have h5 : (id (1 : LkM n n)).det ≠ 0 := by
        rw [id, Matrix.det_one]
        exact one_ne_zero
      have h6 := (h3.inv₀ h5).smul h4
      simp only [id, Matrix.det_one, Matrix.adjugate_one, inv_one, one_smul] at h6
      refine h6.congr fun m => ?_
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    have h3 := ((continuous_id.matrix_mul (continuous_const (y := S))).tendsto (1 : LkM n n)).comp h2
    rw [id, Matrix.one_mul] at h3
    exact h3

/-! ## 3. Compactness of frames and eigenvalue quotients -/

theorem ml_norm_le {n : ℕ} (U : LkM n n) (h : ∀ v, lkN (U *ᵥ v) ≤ lkN v) (i j : Fin n) :
    ‖U i j‖ ≤ 1 := by
  have h1 := h (Pi.single j 1)
  have h2 : lkN (Pi.single j (1 : ℂ)) = 1 := by
    rw [lkN_sum, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · exact fun h => absurd (Finset.mem_univ j) h
  have h3 : lkN (U *ᵥ Pi.single j 1) = ∑ l, ‖U l j‖ ^ 2 := by
    rw [mulVec_single_one]
    exact sp_norm_dot _
  rw [h2, h3] at h1
  have h4 := Finset.single_le_sum (f := fun l => ‖U l j‖ ^ 2) (fun l _ => sq_nonneg _)
    (Finset.mem_univ i)
  have h5 : ‖U i j‖ ^ 2 ≤ 1 := h4.trans h1
  nlinarith [norm_nonneg (U i j)]

theorem ml_compact {n : ℕ} (s : Set (LkM n n)) (hs : IsClosed s)
    (hb : ∀ U ∈ s, ∀ i j, ‖U i j‖ ≤ 1) : IsCompact s := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact IsCompact.of_isClosed_subset (X := LkM n n) h1 hs fun U hU i _ j _ =>
    mem_closedBall_zero_iff.2 (hb U hU i j)

/-- **Difference quotients of ordered eigenvalues.** -/
theorem ml_quot {n : ℕ} (B0 B1 : LkM n n) (hB0 : B0.IsHermitian) (B : ℕ → LkM n n)
    (hB : ∀ m, (B m).IsHermitian) (htp : ∀ m, 0 < t m) (ht0 : Tendsto t atTop (𝓝 0))
    (hD : MlD t B B0 B1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : LkM n n, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      B0 = U * lkD (fun i : Fin n => (eigs B0 hB0).getD (i : ℕ) 0) * Uᴴ ∧
      ∀ i : Fin n, Tendsto (fun m => ((eigs _ (hB (φ m))).getD (i : ℕ) 0 -
        (eigs B0 hB0).getD (i : ℕ) 0) / t (φ m)) atTop (𝓝 ((Uᴴ * B1 * U) i i).re) := by
  obtain ⟨l0, hl0⟩ : ∃ l0 : Fin n → ℝ, l0 = fun i : Fin n => (eigs B0 hB0).getD (i : ℕ) 0 :=
    ⟨_, rfl⟩
  choose W lam _ hlam hW1 hW2 hWd using fun m => sp_diag (B m) (hB m)
  have hcomp : IsCompact {U : LkM n n | Uᴴ * U = 1} := by
    refine ml_compact _ (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const) fun U hU => ml_norm_le U fun v => (lk_iso U hU v).le
  haveI : FirstCountableTopology (LkM n n) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  obtain ⟨U, hU, φ, hφ, hUl⟩ := hcomp.tendsto_subseq hW1
  have hU1 : Uᴴ * U = 1 := hU
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.1 hU1
  have hD' := hD.comp hφ
  have ht0' : Tendsto (fun m => t (φ m)) atTop (𝓝 0) := ht0.comp hφ.tendsto_atTop
  have hBl : Tendsto (fun m => B (φ m)) atTop (𝓝 B0) := hD'.lim ht0'
  -- ordered eigenvalues converge
  have hll : ∀ i, Tendsto (fun m => lam (φ m) i) atTop (𝓝 (l0 i)) := by
    intro i
    have hg : Continuous fun Z : LkM n n => ∑ a, ∑ b, ‖(Z - B0) a b‖ :=
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        ((continuous_id.sub continuous_const).matrix_elem a b).norm
    have hlim := (hg.tendsto B0).comp hBl
    have hz : ∑ a, ∑ b, ‖(B0 - B0) a b‖ = 0 := by
      simp only [sub_self, Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
    rw [hz] at hlim
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun y => dist_nonneg) (fun m => ?_) hlim)
    rw [Real.dist_eq, ← hlam, hl0]
    exact weyl_proved _ _ (hB (φ m)) hB0 _ (fun v => lk_entry_bound _ v) i i.2
  have hdl : Tendsto (fun m => lkD (lam (φ m))) atTop (𝓝 (lkD l0)) := by
    have h1 : Continuous fun x : Fin n → ℝ => lkD x :=
      Continuous.matrix_diagonal (continuous_pi fun i =>
        Complex.continuous_ofReal.comp (continuous_apply i))
    exact (h1.tendsto l0).comp (tendsto_pi_nhds.2 hll)
  have hrel : ∀ m, B m * W m = W m * lkD (lam m) := by
    intro m
    have h1 : W m * lkD (lam m) * (W m)ᴴ * W m = W m * lkD (lam m) := by
      rw [Matrix.mul_assoc, hW1, Matrix.mul_one]
    rw [← hWd m] at h1
    exact h1
  have h0U : B0 * U = U * lkD l0 := by
    have h1 := ml_tmul hBl hUl
    have h2 := ml_tmul hUl hdl
    exact tendsto_nhds_unique h1 (h2.congr fun m => (hrel (φ m)).symm)
  have hd0 : B0 = U * lkD l0 * Uᴴ := by
    rw [← h0U, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have hUs : Uᴴ * B0 = lkD l0 * Uᴴ := by
    conv_lhs => rw [hd0]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  refine ⟨φ, hφ, U, hU1, hU2, by rw [← hl0]; exact hd0, fun i => ?_⟩
  obtain ⟨D, hDe0, hDl⟩ := hD'
  have hDe : ∀ m, B (φ m) = B0 + (t (φ m) : ℂ) • D m := hDe0
  -- the exact identity
  have hid : ∀ m, (Uᴴ * W (φ m)) i i * ((lam (φ m) i : ℂ) - (l0 i : ℂ)) =
      (t (φ m) : ℂ) * (Uᴴ * D m * W (φ m)) i i := by
    intro m
    have h1 : Uᴴ * (B (φ m) * W (φ m)) = Uᴴ * W (φ m) * lkD (lam (φ m)) := by
      rw [hrel, ← Matrix.mul_assoc]
    have h2 : Uᴴ * (B (φ m) * W (φ m)) =
        lkD l0 * (Uᴴ * W (φ m)) + (t (φ m) : ℂ) • (Uᴴ * D m * W (φ m)) := by
      rw [hDe m, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hUs, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc (lkD l0)]
    have h3 := congrFun (congrFun (h1.symm.trans h2) i) i
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul] at h3
    linear_combination h3
  have l1 : Tendsto (fun m => (Uᴴ * W (φ m)) i i) atTop (𝓝 1) := by
    have h1 := ml_ent (ml_tmul (tendsto_const_nhds (x := Uᴴ)) hUl) i i
    rw [hU1, Matrix.one_apply_eq] at h1
    exact h1
  have l2 : Tendsto (fun m => (Uᴴ * D m * W (φ m)) i i) atTop (𝓝 ((Uᴴ * B1 * U) i i)) :=
    ml_ent (ml_tmul (ml_tmul (tendsto_const_nhds (x := Uᴴ)) hDl) hUl) i i
  have l3 := (Complex.continuous_re.tendsto _).comp (l2.div l1 one_ne_zero)
  rw [div_one] at l3
  refine l3.congr' ?_
  filter_upwards [l1.eventually_ne one_ne_zero] with m hm
  have h1 := hid m
  have h2 : ((t (φ m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (htp _).ne'
  have h3 : (Uᴴ * D m * W (φ m)) i i / (Uᴴ * W (φ m)) i i =
      (((lam (φ m) i - l0 i) / t (φ m) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, div_eq_div_iff hm h2]
    linear_combination -h1
  show ((Uᴴ * D m * W (φ m)) i i / (Uᴴ * W (φ m)) i i).re = _
  rw [h3, Complex.ofReal_re, hlam, hl0]

/-- Quotients of square roots. -/
theorem ml_sqrt_quot {a : ℕ → ℝ} {a0 q : ℝ} (h0 : 0 < a0) (htp : ∀ m, 0 < t m)
    (ht0 : Tendsto t atTop (𝓝 0)) (h : Tendsto (fun m => (a m - a0) / t m) atTop (𝓝 q)) :
    Tendsto (fun m => (Real.sqrt (a m) - Real.sqrt a0) / t m) atTop
      (𝓝 (q / (2 * Real.sqrt a0))) := by
  have ha : Tendsto a atTop (𝓝 a0) := by
    have h1 := (ht0.mul h).add_const a0
    rw [zero_mul, zero_add] at h1
    refine h1.congr fun m => ?_
    rw [mul_div_cancel₀ _ (htp m).ne', sub_add_cancel]
  have hs := (Real.continuous_sqrt.tendsto a0).comp ha
  have hp := Real.sqrt_pos.2 h0
  have h2 := h.div (hs.add_const (Real.sqrt a0)) (by positivity)
  rw [← two_mul] at h2
  refine h2.congr' ?_
  filter_upwards [ha.eventually (lt_mem_nhds h0)] with m hm
  have e1 := Real.sq_sqrt hm.le
  have e2 := Real.sq_sqrt h0.le
  have hp1 := Real.sqrt_pos.2 hm
  have h3 := (htp m).ne'
  show (a m - a0) / t m / (Real.sqrt (a m) + Real.sqrt a0) = _
  have h4 : Real.sqrt (a m) + Real.sqrt a0 ≠ 0 := by positivity
  rw [div_div, div_eq_div_iff (mul_ne_zero h3 h4) h3]
  linear_combination (-(t m)) * e1 + t m * e2

end OMA.S_g_knyazev_argentati_sine.K3
