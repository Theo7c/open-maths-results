import SKETCH.Gauss3

/-! The denominators in the statements of (a) and (b) are strictly positive, so the ratios there
are genuine quotients and not Lean's `x / 0 = ∞`. -/

open Module Matrix Filter
open scoped Topology

namespace SKETCH

variable {𝕜 : Type} [RCLike 𝕜]

/-- A matrix outside a closed set has positive squared distance from it. -/
theorem dist_pos {n d : ℕ} {S : Set (Matrix (Fin n) (Fin d) 𝕜)} (hS : IsClosed S)
    {A : Matrix (Fin n) (Fin d) 𝕜} (hA : A ∉ S) : ∃ ε > 0, ∀ B ∈ S, ε ≤ frobSq (A - B) := by
  by_contra! h
  choose B hB hlt using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  refine hA (hS.mem_of_tendsto (f := B) (b := atTop) ?_ (Eventually.of_forall hB))
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 : Tendsto (fun k => ‖A i j - B k i j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_trans ?_ (hlt k).le
    exact (Finset.single_le_sum (f := fun j => ‖(A - B k) i j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, ‖(A - B k) i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have h2 : Tendsto (fun k => ‖B k i j - A i j‖) atTop (𝓝 0) := by
    have := h1.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _), norm_sub_rev] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 h2

/-- In (a) the least-squares error of an inconsistent system is positive. -/
theorem lsq_pos {n d p : ℕ} (A : Matrix (Fin n) (Fin d) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
    (h : ∀ X : Matrix (Fin d) (Fin p) 𝕜, A * X ≠ B) : 0 < lsq A B := by
  let f : Matrix (Fin d) (Fin p) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin p) 𝕜 :=
    { toFun := fun X => A * X
      map_add' := fun X Y => Matrix.mul_add A X Y
      map_smul' := fun c X => Matrix.mul_smul A c X }
  have hc : IsClosed (LinearMap.range f : Set (Matrix (Fin n) (Fin p) 𝕜)) :=
    Submodule.closed_of_finiteDimensional _
  obtain ⟨ε, hε, h1⟩ := dist_pos hc (A := B) (by rintro ⟨X, hX⟩; exact h X hX)
  exact hε.trans_le (le_ciInf fun X => h1 (A * X) ⟨X, rfl⟩)

theorem exists_minor {n d q : ℕ} (A : Matrix (Fin n) (Fin d) 𝕜) (h : q < A.rank) :
    ∃ (P : Matrix (Fin (q + 1)) (Fin n) 𝕜) (Q : Matrix (Fin d) (Fin (q + 1)) 𝕜),
      IsUnit (P * A * Q).det := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := 𝕜)
    (M := LinearMap.range A.mulVecLin) (n := q + 1) h
  choose w hw using fun i => (f i).2
  let Q : Matrix (Fin d) (Fin (q + 1)) 𝕜 := Matrix.of fun a i => w i a
  refine ⟨(A * Q)ᴴ, Q, ?_⟩
  rw [Matrix.mul_assoc, gram_unit_iff]
  intro v hv
  have h1 : ∑ i, v i • f i = 0 := by
    apply Subtype.ext
    change _ = (0 : Fin n → 𝕜)
    rw [← hv, ← mulVec_mulVec]
    have : Q *ᵥ v = ∑ i, v i • w i := by
      ext a; simp [Q, mulVec, dotProduct, mul_comm]
    rw [this, ← mulVecLin_apply, map_sum]
    simp only [map_smul, hw]
    simp
  exact funext (Fintype.linearIndependent_iff.1 hf v h1)

theorem isClosed_rank_le (n d q : ℕ) : IsClosed {B : Matrix (Fin n) (Fin d) 𝕜 | B.rank ≤ q} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro A hA
  obtain ⟨P, Q, hPQ⟩ := exists_minor A (not_le.1 hA)
  have hc : Continuous fun B : Matrix (Fin n) (Fin d) 𝕜 => (P * B * Q).det :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_det
  filter_upwards [hc.continuousAt.eventually_ne hPQ.ne_zero] with B hB hr
  have h1 : (P * B * Q).rank = q + 1 := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hB)), Fintype.card_fin]
  have h2 := (rank_mul_le_left (P * B) Q).trans (rank_mul_le_right P B)
  have h3 : B.rank ≤ q := hr
  omega

/-- In (b) the best rank-`q` error of a matrix of larger rank is positive. -/
theorem tailSq_pos {n d q : ℕ} (A : Matrix (Fin n) (Fin d) 𝕜) (h : q < A.rank) :
    0 < tailSq q A := by
  obtain ⟨ε, hε, h1⟩ := dist_pos (isClosed_rank_le n d q) (A := A) (not_le.2 h)
  have : Nonempty {B : Matrix (Fin n) (Fin d) 𝕜 // B.rank ≤ q} := ⟨⟨0, by simp⟩⟩
  exact hε.trans_le (le_ciInf fun B => h1 B.1 B.2)

end SKETCH
