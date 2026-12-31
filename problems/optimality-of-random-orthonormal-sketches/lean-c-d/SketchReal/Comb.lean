import SketchReal.Weights
import SketchReal.TrueC
import SketchReal.Main

/-! From a gain near equal tail eigenvalues to a strict improvement for every input of rank `r`. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {n q m p l : ℕ}

/-- A sorted nonnegative sequence with exactly `r` nonzero entries has them in front. -/
theorem sorted_pos {f : Fin n → ℝ} (hf : ∀ i j, i ≤ j → f j ≤ f i) (h0 : ∀ i, 0 ≤ f i) {r : ℕ}
    (hr : Fintype.card {i // f i ≠ 0} = r) (i : Fin n) : (i.1 < r → 0 < f i) ∧ (r ≤ i.1 → f i = 0) := by
  classical
  rw [Fintype.card_subtype] at hr
  constructor
  · intro hi
    refine (h0 i).lt_of_ne' fun h => ?_
    have h1 : (Finset.univ.filter fun j => f j ≠ 0) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hj.2 (le_antisymm (by rw [← h]; exact hf _ _ (not_lt.1 hji)) (h0 j))
    have := Finset.card_le_card h1
    rw [hr, Fin.card_Iio] at this
    omega
  · intro hi
    by_contra h
    have h1 : Finset.Iic i ⊆ Finset.univ.filter fun j => f j ≠ 0 := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (((h0 i).lt_of_ne' h).trans_le (hf _ _ hj)).ne'⟩
    have := Finset.card_le_card h1
    rw [hr, Fin.card_Iic] at this
    omega

/-- A positive semidefinite `H` of rank `q + m`, in an orthonormal frame of its range. -/
theorem exists_diag_low (hm : 0 < m) (hn : q + m ≤ n) (H : Matrix (Fin n) (Fin n) 𝕜)
    (hH : H.PosSemidef) (hr : H.rank = q + m) :
    ∃ (J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) (w : Fin q ⊕ Fin m → ℝ), Jᴴ * J = 1 ∧
      H = J * dg 𝕜 w * Jᴴ ∧ Spec w (⟨0, hm⟩ : Fin m) ⟨m - 1, by omega⟩ := by
  let e := hH.isHermitian.eigenvalues
  let σ := Tuple.sort fun i => -e i
  have hσ : Monotone ((fun i => -e i) ∘ σ) := Tuple.monotone_sort _
  have hmono : ∀ i j : Fin n, i ≤ j → e (σ j) ≤ e (σ i) := fun i j h => by
    have := hσ h
    simpa using this
  have hcard : Fintype.card {i // e (σ i) ≠ 0} = q + m := by
    rw [← hr, hH.isHermitian.rank_eq_card_non_zero_eigs]
    exact Fintype.card_congr (σ.subtypeEquiv fun i => Iff.rfl)
  have hs := sorted_pos hmono (fun i => hH.eigenvalues_nonneg _) hcard
  let τ : Fin q ⊕ Fin m → Fin n := fun i => σ (Fin.castLE hn (finSumFinEquiv i))
  have hτ : Function.Injective τ :=
    σ.injective.comp ((Fin.castLE_injective hn).comp finSumFinEquiv.injective)
  let V : Matrix (Fin n) (Fin n) 𝕜 := hH.isHermitian.eigenvectorUnitary.1
  have hV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hH.isHermitian.eigenvectorUnitary.2
  have hsp : H = V * diagonal (fun i => (e i : 𝕜)) * Vᴴ := hH.isHermitian.spectral_theorem
  refine ⟨V.submatrix id τ, fun i => e (τ i), ?_, ?_, fun i => ?_, fun i => ?_, fun j => ?_,
    fun j => ?_⟩
  · ext a b
    have h : (Vᴴ * V) (τ a) (τ b) = (1 : Matrix (Fin n) (Fin n) 𝕜) (τ a) (τ b) := by rw [hV]
    simp only [mul_apply, one_apply, hτ.eq_iff] at h ⊢
    exact h
  · conv_lhs => rw [hsp]
    ext i j
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, submatrix_apply, conjTranspose_apply, id]
    refine (Finset.sum_of_injOn τ hτ.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun k _ hk => ?_) (fun _ _ => rfl)).symm
    have : e k = 0 := by
      obtain ⟨k', rfl⟩ := σ.surjective k
      refine (hs k').2 ?_
      by_contra hlt; push Not at hlt
      apply hk
      refine ⟨finSumFinEquiv.symm ⟨k'.1, hlt⟩, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      simp only [τ, Equiv.apply_symm_apply]
      congr 1
    rw [this]; simp
  · exact (hs _).1 (by simp)
  · refine hmono _ _ ?_
    rw [Fin.le_def]; simp
  · refine hmono _ _ ?_
    rw [Fin.le_def]; simp
  · refine hmono _ _ ?_
    rw [Fin.le_def]; simp; omega

/-- Best rank-`q` error of a matrix of rank `q + m ≤ n`. -/
theorem tail_ge_low (hn : q + m ≤ n) {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1)
    {w : Fin q ⊕ Fin m → ℝ} {a b : Fin m} (hw : Spec w a b) :
    ∑ j, w (.inr j) ≤ tailNuc q (J * dg 𝕜 w * Jᴴ) := by
  have : Nonempty {B : Matrix (Fin n) (Fin n) 𝕜 // B.rank ≤ q} := ⟨⟨0, by simp⟩⟩
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  obtain ⟨Q, hQ, hQ2, hQB, hQt⟩ := exists_kill (q := q) (m := n - q) (by omega) B hB
  refine le_trans ?_ (compress_le _ Q hQ hQ2)
  let r : Fin q ⊕ Fin m → ℝ := fun i => ∑ k, ‖(Q * J) k i‖ ^ 2
  have r0 : ∀ i, 0 ≤ r i := fun i => by positivity
  -- `Q` and `1 - Q` split the columns of `J`
  have hsplit : (Q * J)ᴴ * (Q * J) + ((1 - Q) * J)ᴴ * ((1 - Q) * J) = 1 := by
    have h1 : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQ]
    have h2 : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ2]; simp
    rw [conjTranspose_mul, conjTranspose_mul, hQ, h1, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q), h2, ← Matrix.mul_add, ← Matrix.add_mul,
      add_sub_cancel, Matrix.one_mul, hJ]
  have hdiag : ∀ (M : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) i,
      (Mᴴ * M) i i = ((∑ k, ‖M k i‖ ^ 2 : ℝ) : 𝕜) := by
    intro M i
    rw [mul_apply]
    simp only [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
    push_cast; rfl
  have r1 : ∀ i, r i ≤ 1 := by
    intro i
    have h := congrFun (congrFun hsplit i) i
    rw [Matrix.add_apply, hdiag, hdiag, one_apply_eq] at h
    have h' : r i + ∑ k, ‖((1 - Q) * J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) k i‖ ^ 2 = 1 := by
      exact_mod_cast h
    have : 0 ≤ ∑ k, ‖((1 - Q) * J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) k i‖ ^ 2 := by positivity
    linarith
  have hrs : (m : ℝ) ≤ ∑ i, r i := by
    have h1 : ∑ i, r i = frobSq (Q * J) := by unfold frobSq; rw [Finset.sum_comm]
    have h2 : ((frobSq (Q * J) : ℝ) : 𝕜) = (Q * (J * Jᴴ)).trace := by
      rw [frobSq_eq, conjTranspose_mul, hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ2,
        trace_mul_comm, Matrix.mul_assoc]
    -- `tr(Q (1 - J J*)) ≤ tr(1 - J J*) = n - (q + m)`
    have hE : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
    set E := 1 - J * Jᴴ with hEd
    have hEs : Eᴴ = E := by rw [hEd]; simp
    have hEE : E * E = E := by
      rw [hEd, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hE]; simp
    have h3 : RCLike.re (Q * E).trace ≤ RCLike.re E.trace := by
      have e1 : E.trace - (Q * E).trace = ((frobSq ((1 - Q) * E) : ℝ) : 𝕜) := by
        have h1 : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQ]
        have h2 : (1 - Q) * (1 - Q) = 1 - Q := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ2]; simp
        have h3 : (((1 - Q) * E)ᴴ * ((1 - Q) * E)).trace = ((1 - Q) * E).trace := by
          rw [conjTranspose_mul, h1, hEs, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q) (1 - Q), h2,
            trace_mul_comm, Matrix.mul_assoc, hEE]
        rw [frobSq_eq, h3, Matrix.sub_mul, Matrix.one_mul]
        exact (trace_sub _ _).symm
      have := congrArg RCLike.re e1
      rw [map_sub, RCLike.ofReal_re] at this
      linarith [frobSq_nonneg ((1 - Q) * E)]
    have h4 : RCLike.re E.trace = n - (q + m) := by
      rw [hEd, trace_sub, trace_mul_comm J, hJ, trace_one, trace_one]; simp
    have h5 : RCLike.re (Q * E).trace = (n - q : ℕ) - frobSq (Q * J) := by
      rw [hEd, Matrix.mul_sub, Matrix.mul_one, trace_sub, map_sub, hQt, ← h2]; simp
    rw [h1]
    rw [h4, h5, Nat.cast_sub (by omega)] at h3
    linarith
  have key : RCLike.re (Q * (J * dg 𝕜 w * Jᴴ - B)).trace = ∑ i, w i * r i := by
    have e : (Q * (J * dg 𝕜 w * Jᴴ - B)).trace = ((Q * J)ᴴ * (Q * J) * dg 𝕜 w).trace := by
      have e0 : (Q * J)ᴴ * (Q * J) = Jᴴ * (Q * J) := by
        rw [conjTranspose_mul, hQ, Matrix.mul_assoc Jᴴ Q, ← Matrix.mul_assoc Q Q, hQ2]
      rw [Matrix.mul_sub, hQB, sub_zero, e0, ← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag, mul_diagonal, hdiag, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]
  rw [key, Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type] at hrs
  have h1 : w (.inr a) * ∑ i : Fin q, r (.inl i) ≤ ∑ i : Fin q, w (.inl i) * r (.inl i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw.top i) (r0 _)
  have h2 : ∑ j : Fin m, w (.inr j) * (1 - r (.inr j)) ≤
      w (.inr a) * ∑ j : Fin m, (1 - r (.inr j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw.le j) (by linarith [r1 (.inr j)])
  have h3 : ∑ j : Fin m, (1 - r (.inr j)) ≤ ∑ i : Fin q, r (.inl i) := by
    rw [Finset.sum_sub_distrib]; simp; linarith
  have h4 : ∑ j : Fin m, w (.inr j) * (1 - r (.inr j)) =
      ∑ j, w (.inr j) - ∑ j : Fin m, w (.inr j) * r (.inr j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have h5 := mul_le_mul_of_nonneg_left h3 (hw.pos (.inr a)).le
  rw [h4] at h2
  linarith

/-! Reduction from `H = J D J*` to `D`. -/

section reduce
variable {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1) {w : Fin q ⊕ Fin m → ℝ}
include hJ

theorem low_K (Ω : Matrix (Fin n) (Fin l) 𝕜) :
    Ωᴴ * (J * dg 𝕜 w * Jᴴ * Ω) = (Jᴴ * Ω)ᴴ * (dg 𝕜 w * (Jᴴ * Ω)) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]

theorem low_res (Ω : Matrix (Fin n) (Fin l) 𝕜) :
    res (J * dg 𝕜 w * Jᴴ) Ω = J * res (dg 𝕜 w) (Jᴴ * Ω) * Jᴴ := by
  have e : J * dg 𝕜 w * Jᴴ * Ω = J * (dg 𝕜 w * (Jᴴ * Ω)) := by simp only [Matrix.mul_assoc]
  rw [res, res, nys, nys, low_K hJ, e, conjTranspose_mul J]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem low_trace (Ω : Matrix (Fin n) (Fin l) 𝕜) :
    (res (J * dg 𝕜 w * Jᴴ) Ω).trace = (res (dg 𝕜 w) (Jᴴ * Ω)).trace := by
  rw [low_res hJ, trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

theorem low_ae (hl : l ≤ q + m) : ∀ᵐ g ∂(gam 𝕜 (Fin n) l),
    IsUnit ((Jᴴ * col g)ᴴ * (Jᴴ * col g)).det :=
  gam_ae (p := l) (s := fun M => IsUnit (Mᴴ * M).det) Jᴴ (by rwa [conjTranspose_conjTranspose])
    (ae_indep (by simpa using hl))

theorem low_mean : ∫⁻ g, ENNReal.ofReal (RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace)
    ∂(gam 𝕜 (Fin n) l) = mS 𝕜 l w := by
  simp_rw [low_trace hJ]
  exact gam_int Jᴴ (by rwa [conjTranspose_conjTranspose])
    (fun A => ENNReal.ofReal (RCLike.re (res (dg 𝕜 w) A).trace))
    (ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp (meas_trace (res_meas _))))

omit hJ in
theorem low_psd (hw : ∀ i, 0 < w i) : (J * dg 𝕜 w * Jᴴ).PosSemidef :=
  (dg_psd' hw).mul_mul_conjTranspose_same J

theorem app_star_le (x : EuclideanSpace 𝕜 (Fin n)) : ‖app Jᴴ x‖ ≤ ‖x‖ := by
  have h1 : ‖app Jᴴ x‖ ^ 2 = ⟪app J (app Jᴴ x), x⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_app J]
  have h2 : ‖app J (app Jᴴ x)‖ ^ 2 = ‖app Jᴴ x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_app J, app_app, app_app, hJ,
      Matrix.one_mul, real_inner_self_eq_norm_sq]
  have h3 := real_inner_le_norm (app J (app Jᴴ x)) x
  have h4 : ‖app J (app Jᴴ x)‖ = ‖app Jᴴ x‖ := by
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h2
  rw [h4, ← h1] at h3
  rcases (norm_nonneg (app Jᴴ x)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

theorem low_quad (x : EuclideanSpace 𝕜 (Fin n)) :
    ⟪x, app (J * dg 𝕜 w * Jᴴ) x⟫ = ∑ i, w i * ‖(app Jᴴ x) i‖ ^ 2 := by
  have h1 : ⟪x, app (J * dg 𝕜 w * Jᴴ) x⟫ = ⟪app Jᴴ x, app (dg 𝕜 w) (app Jᴴ x)⟫ := by
    rw [real_inner_comm, ← app_app, ← app_app, inner_app, real_inner_comm]
  rw [h1, real_inner_eq, app_apply, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec_diagonal, Pi.star_apply]
  rw [show ((w i : 𝕜) * (app Jᴴ x) i) * star ((app Jᴴ x) i) =
      ((w i * ‖(app Jᴴ x) i‖ ^ 2 : ℝ) : 𝕜) by
    rw [mul_assoc, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl, RCLike.ofReal_re]

/-- The scale `ν` is at most the tail. -/
theorem nu_le_tail (hql : q < l) (hw : ∀ i, 0 < w i) {Ω : Matrix (Fin n) (Fin l) 𝕜}
    (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det) :
    nu Ω (J * dg 𝕜 w * Jᴴ * Ω) ≤ ∑ j, w (.inr j) := by
  -- a vector whose image has no component on the leading block
  let F := ((Jᴴ * Ω).submatrix (Sum.inl : Fin q → Fin q ⊕ Fin m) id).mulVecLin
  have hF : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hql)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  have hv1 : ∀ i : Fin q, ((Jᴴ * Ω) *ᵥ v) (.inl i) = 0 := fun i => congrFun hv i
  have hK : IsUnit (Ωᴴ * (J * dg 𝕜 w * Jᴴ * Ω)).det := by
    rw [low_K hJ]; exact dg_gram hw hA
  have hx : app Ω (toLp 2 v) ≠ 0 := by
    intro h
    have h1 : app (Jᴴ * Ω) (toLp 2 v) = 0 := by rw [← app_app, h, map_zero]
    rw [app_apply] at h1
    exact hv0 ((gram_unit_iff _).1 hA v (congrArg ofLp h1))
  refine nu_le (low_psd hw) hK (toLp 2 v) hx ?_
  rw [low_quad hJ, app_app]
  have h1 : ∀ i : Fin q, (app (Jᴴ * Ω) (toLp 2 v)) (.inl i) = 0 := hv1
  have h2 : ‖app (Jᴴ * Ω) (toLp 2 v)‖ ^ 2 ≤ ‖app Ω (toLp 2 v)‖ ^ 2 := by
    rw [← app_app]; exact pow_le_pow_left₀ (norm_nonneg _) (app_star_le hJ _) 2
  have hT : 0 ≤ ∑ j, w (.inr j) := Finset.sum_nonneg fun j _ => (hw _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hT)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => w (.inr j)) (fun j _ => (hw _).le) (Finset.mem_univ j))
    (sq_nonneg _)
end reduce

/-- Nyström plus a small multiple of a correction, scaled by `ν`. -/
noncomputable def algG (G : Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 →
    Matrix (Fin n) (Fin n) 𝕜) (c : ℝ) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  nys Ω Y + ((c * nu Ω Y : ℝ) : 𝕜) • G Ω Y

/-- A bounded correction that gains a fixed amount when the tail eigenvalues are nearly equal and
the leading ones are large. -/
def NearGain (𝕜 : Type) [RCLike 𝕜] (n l p q m : ℕ) : Prop :=
  ∃ G : Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin n) 𝕜,
    Measurable (fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 => G x.1 x.2) ∧
    (∀ Ω Y, nuclearNorm (G Ω Y) ≤ n) ∧
    ∃ ε L γ c₀ : ℝ, 0 < ε ∧ 0 < L ∧ 0 < γ ∧ 0 < c₀ ∧
      ∀ J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜, Jᴴ * J = 1 → ∀ w : Fin q ⊕ Fin m → ℝ, (∀ i, 0 < w i) →
        (∀ j, |m * w (.inr j) - ∑ k, w (.inr k)| ≤ ε * ∑ k, w (.inr k)) →
        (∀ i, L * ∑ k, w (.inr k) ≤ m * w (.inl i)) → ∀ c, 0 < c → c ≤ c₀ →
        ∫⁻ g, ENNReal.ofReal (nuclearNorm (J * dg 𝕜 w * Jᴴ -
          algG G c (col g) (J * dg 𝕜 w * Jᴴ * col g))) ∂(gam 𝕜 (Fin n) l) ≤
          ENNReal.ofReal ((bet 𝕜 q m p - c * γ) * ∑ k, w (.inr k))

theorem algG_meas {G : Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hG : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 => G x.1 x.2)
    (c : ℝ) : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      algG G c x.1 x.2 := by
  have h0 := meas_inv (meas_mul (meas_star (measurable_fst (α := Matrix (Fin n) (Fin l) 𝕜)
    (β := Matrix (Fin n) (Fin l) 𝕜))) measurable_snd)
  have h1 : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      nys x.1 x.2 := meas_mul (meas_mul measurable_snd h0) (meas_star measurable_snd)
  have h2 : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      nu x.1 x.2 := (RCLike.measurable_re.comp (meas_trace
        (meas_mul (meas_mul measurable_fst h0) (meas_star measurable_fst)))).inv
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [algG, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact h1.eval_matrix.add ((RCLike.measurable_ofReal.comp (h2.const_mul c)).mul hG.eval_matrix)

theorem bet_pos (hp0 : 0 < p) (hpm : p + alpha 𝕜 < m) : 0 < bet 𝕜 q m p := by
  have hp' : (p : ℝ) + alpha 𝕜 < m := by exact_mod_cast hpm
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp0
  have : 0 ≤ (q : ℝ) * p / (m - p - alpha 𝕜) := div_nonneg (by positivity) (by linarith)
  unfold bet; positivity

theorem gram_rank {Ω : Matrix (Fin n) (Fin l) 𝕜} (h : IsUnit (Ωᴴ * Ω).det) : Ω.rank = l := by
  have hi : Function.Injective Ω.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => (gram_unit_iff _).1 h v hv
  have := LinearMap.finrank_range_of_inj hi
  simpa [rank] using this

theorem bet_eq (hc : p + l = q + m) (hpm : p + alpha 𝕜 < m) :
    (((q + m : ℕ) - l : ℝ) / ((q + m : ℕ) - q)) * (1 + q / (l - q - alpha 𝕜)) = bet 𝕜 q m p := by
  have hp' : (p : ℝ) + alpha 𝕜 < m := by exact_mod_cast hpm
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hc' : (l : ℝ) = q + m - p := by
    have : ((p + l : ℕ) : ℝ) = (q + m : ℕ) := by rw [hc]
    push_cast at this; linarith
  have h1 : (m : ℝ) - p - alpha 𝕜 ≠ 0 := by linarith
  rw [hc']; unfold bet; push_cast
  rw [show (q + m - p - q - alpha 𝕜 : ℝ) = m - p - alpha 𝕜 by ring,
    show (q + m - q : ℝ) = m by ring, show (q + m - (q + m - p) : ℝ) = p by ring]
  field_simp

/-- Away from the near region there is a fixed gain already for Nyström itself. -/
theorem far_all (hp0 : 0 < p) (hpm : p + alpha 𝕜 < m) (hc : p + l = q + m) {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) : ∃ b < bet 𝕜 q m p, 0 ≤ b ∧ ∀ w : Fin q ⊕ Fin m → ℝ, (∀ i, 0 < w i) →
      ¬ ((∀ j, |m * w (.inr j) - ∑ k, w (.inr k)| ≤ ε * ∑ k, w (.inr k)) ∧
        ∀ i, L * ∑ k, w (.inr k) ≤ m * w (.inl i)) →
      mS 𝕜 l w ≤ ENNReal.ofReal (b * ∑ j, w (.inr j)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  -- threshold for the largest tail share
  set δ := min (ε / m) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ * m ≤ ε := by
    have : δ ≤ ε / m := min_le_left _ _
    rwa [le_div_iff₀ hm] at this
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have mono : ∀ (w : Fin q ⊕ Fin m → ℝ), (∀ i, 0 < w i) → ∀ b b' : ℝ, b ≤ b' →
      ENNReal.ofReal (b * ∑ j, w (.inr j)) ≤ ENNReal.ofReal (b' * ∑ j, w (.inr j)) :=
    fun w hw b b' h => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun j _ => (hw _).le))
  obtain ⟨b₁, hb₁, h₁⟩ := fin_max (α := Fin m) (β := bet 𝕜 q m p)
    (fun a b => ∀ w : Fin q ⊕ Fin m → ℝ, (∀ i, 0 < w i) →
      (1 + δ) / m * ∑ j, w (.inr j) ≤ w (.inr a) →
      mS 𝕜 l w ≤ ENNReal.ofReal (b * ∑ j, w (.inr j)))
    (fun a b b' h hP w hw hx => (hP w hw hx).trans (mono w hw b b' h))
    (far_tail hp0 hpm hc (by rw [mul_div_cancel₀ _ hm.ne']; linarith)
      (by rw [div_lt_one hm]; linarith))
  obtain ⟨b₂, hb₂, h₂⟩ := fin_max (α := Fin q) (β := bet 𝕜 q m p)
    (fun a b => ∀ w : Fin q ⊕ Fin m → ℝ, (∀ i, 0 < w i) →
      m * w (.inl a) ≤ L * ∑ j, w (.inr j) →
      mS 𝕜 l w ≤ ENNReal.ofReal (b * ∑ j, w (.inr j)))
    (fun a b b' h hP w hw hx => (hP w hw hx).trans (mono w hw b b' h))
    (far_top hp0 hpm hc hL)
  refine ⟨max (max b₁ b₂) 0, max_lt (max_lt hb₁ hb₂) (bet_pos hp0 hpm), le_max_right _ _,
    fun w hw hn => ?_⟩
  set T := ∑ k, w (.inr k) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => (hw _).le
  by_cases hA : ∃ a, (1 + δ) / m * T ≤ w (.inr a)
  · obtain ⟨a, ha⟩ := hA
    exact (h₁ a w hw ha).trans (mono w hw _ _ ((le_max_left _ _).trans (le_max_left _ _)))
  · push Not at hA
    have hub : ∀ j, m * w (.inr j) ≤ (1 + δ) * T := fun j => by
      have := (hA j).le
      rw [div_mul_eq_mul_div, le_div_iff₀ hm] at this
      linarith
    have hnear : ∀ j, |m * w (.inr j) - T| ≤ ε * T := by
      intro j
      rw [abs_le]
      constructor
      · -- the others are at most `(1 + δ) T / m` each
        have h1 : T = w (.inr j) + ∑ k ∈ Finset.univ.erase j, w (.inr k) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have h2 : m * ∑ k ∈ Finset.univ.erase j, w (.inr k) ≤ (m - 1) * ((1 + δ) * T) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun k _ => hub k).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
          push_cast; ring
        have h3 := mul_le_mul_of_nonneg_right hδ1 hT0
        have h4 : 0 ≤ δ * T := by positivity
        nlinarith
      · have h3 := mul_le_mul_of_nonneg_right hδ1 hT0
        have h4 : 0 ≤ δ * T := by positivity
        nlinarith [hub j]
    have : ∃ i, m * w (.inl i) < L * T := by
      by_contra h; push Not at h; exact hn ⟨hnear, h⟩
    obtain ⟨i, hi⟩ := this
    exact (h₂ i w hw hi.le).trans (mono w hw _ _ ((le_max_right _ _).trans (le_max_left _ _)))

/-- A gain near equal tail eigenvalues refutes the conjecture for these sizes. -/
theorem false_of_gain (hp0 : 0 < p) (hpm : p + alpha 𝕜 < m) (hc : p + l = q + m) (hn : q + m ≤ n)
    (hG : NearGain 𝕜 n l p q m) : ¬ NystromOptimalAt.{0} 𝕜 n l (q + m) q := by
  obtain ⟨G, hGm, hGb, ε, L, γ, c₀, hε, hL, hγ, hc₀, hnear⟩ := hG
  obtain ⟨b, hb, hb0, hfar⟩ := far_all (𝕜 := 𝕜) hp0 hpm hc hε hL
  have hm : 0 < m := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hβ := bet_pos (𝕜 := 𝕜) (q := q) hp0 hpm
  set β := bet 𝕜 q m p with hβd
  set c := min c₀ ((β - b) / (2 * n)) with hcd
  have hc0 : 0 < c := lt_min hc₀ (div_pos (by linarith) (by positivity))
  have hcn : b + c * n ≤ (b + β) / 2 := by
    have h1 : c ≤ (β - b) / (2 * n) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set b' := max (max (β - c * γ) ((b + β) / 2)) 0 with hb'
  have hb'β : b' < β := max_lt (max_lt (by nlinarith [mul_pos hc0 hγ]) (by linarith)) hβ
  have main : ∀ H : Matrix (Fin n) (Fin n) 𝕜, H.PosSemidef → H.rank = q + m →
      ∫⁻ g, ENNReal.ofReal (nuclearNorm (H - algG G c (col g) (H * col g))) ∂(gam 𝕜 (Fin n) l) ≤
        ENNReal.ofReal b' * ENNReal.ofReal (tailNuc q H) := by
    intro H hH hr
    obtain ⟨J, w, hJ, rfl, hw⟩ := exists_diag_low hm hn H hH hr
    have hT := tail_ge_low hn hJ hw
    set T := ∑ j, w (.inr j) with hTd
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => (hw.pos _).le
    rw [← ENNReal.ofReal_mul (le_max_right _ _)]
    have hb'0 : 0 ≤ b' := le_max_right _ _
    have fin : ∀ x, x ≤ b' → ENNReal.ofReal (x * T) ≤
        ENNReal.ofReal (b' * tailNuc q (J * dg 𝕜 w * Jᴴ)) := fun x hx =>
      ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx hT0).trans
        (mul_le_mul_of_nonneg_left hT hb'0))
    by_cases hN : (∀ j, |m * w (.inr j) - T| ≤ ε * T) ∧ ∀ i, L * T ≤ m * w (.inl i)
    · exact (hnear J hJ w hw.pos hN.1 hN.2 c hc0 (min_le_left _ _)).trans
        (fin _ ((le_max_left _ _).trans (le_max_left _ _)))
    · have h1 := hfar w hw.pos hN
      have h2 : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), ENNReal.ofReal (nuclearNorm (J * dg 𝕜 w * Jᴴ -
          algG G c (col g) (J * dg 𝕜 w * Jᴴ * col g))) ≤
          ENNReal.ofReal (RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace) +
            ENNReal.ofReal (c * n * T) := by
        filter_upwards [low_ae hJ (l := l) (by omega)] with g hg
        have hK : IsUnit ((col g)ᴴ * (J * dg 𝕜 w * Jᴴ * col g)).det := by
          rw [low_K hJ]; exact dg_gram hw.pos hg
        have hS := res_psd (low_psd (J := J) hw.pos) hK
        rw [← ENNReal.ofReal_add (trace_psd hS) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hν := nu_le_tail hJ (by omega) hw.pos hg
        have hν0 := nu_nonneg (low_psd (J := J) hw.pos) (Ω := col g)
        rw [algG, ← sub_sub]
        refine (nuc_sub_le _ _).trans (add_le_add (nuc_psd_le hS) ?_)
        refine (nuc_smul_le _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg hc0.le hν0)]
        calc _ ≤ c * T * n := mul_le_mul (mul_le_mul_of_nonneg_left hν hc0.le) (hGb _ _)
              (nuc_nonneg _) (by positivity)
          _ = _ := by ring
      refine (lintegral_mono_ae h2).trans ?_
      rw [lintegral_add_right _ measurable_const, low_mean hJ, lintegral_const, measure_univ, mul_one]
      refine (add_le_add_left h1 _).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      exact fin _ (hcn.trans ((le_max_right _ _).trans (le_max_left _ _)))
  intro hN
  have h1 := hN (Fin l → EuclideanSpace 𝕜 (Fin n)) (gam 𝕜 (Fin n) l) col col_meas (by
      filter_upwards [ae_indep (𝕜 := 𝕜) (ι := Fin n) (p := l) (by simp; omega)] with g hg
      exact gram_rank hg) (algG G c) (algG_meas hGm c)
  have hle := h1.trans (iSup_le fun H => iSup_le fun hH => iSup_le fun hr =>
    ENNReal.div_le_of_le_mul (main H hH hr))
  rw [bet_eq hc hpm] at hle
  exact absurd hle (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hβ).2 hb'β))

end SketchReal
