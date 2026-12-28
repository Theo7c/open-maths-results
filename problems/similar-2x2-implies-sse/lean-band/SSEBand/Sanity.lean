import SSEBand.Main

/-!
Small checks that the definitions say what they should. Nothing else depends on this file.

* `paper_form`: the theorem as the note words it, with trace and determinant asked of both matrices.
* `SSE.trace_eq`, `not_sse`: `SSE` is not trivially true, since it preserves the trace.
* `not_similar`: `SimilarZ` is not trivially true.
* `example_similar`, `example_sse`: the hypotheses can be met by two different matrices.
-/

namespace SSEBand
open Matrix

theorem paper_form (t : ℕ) (ht : 1 ≤ t) (A B : Matrix (Fin 2) (Fin 2) ℕ)
    (hA : A.trace = t) (_hB : B.trace = t)
    (hA1 : 3 * (t : ℤ) < -(A.map (fun n : ℕ => (n : ℤ))).det)
    (hA2 : -(A.map (fun n : ℕ => (n : ℤ))).det ≤ 4 * (t : ℤ))
    (_hB1 : 3 * (t : ℤ) < -(B.map (fun n : ℕ => (n : ℤ))).det)
    (_hB2 : -(B.map (fun n : ℕ => (n : ℤ))).det ≤ 4 * (t : ℤ))
    (h : ∃ C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ) * A.map (fun n : ℕ => (n : ℤ)) *
      ((C⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = B.map (fun n : ℕ => (n : ℤ))) :
    Relation.EqvGen Elementary ⟨1, A⟩ ⟨1, B⟩ :=
  band_statement t A B ht hA hA1 hA2 h

theorem SSE.trace_eq {A B : SqMat} (h : SSE A B) : A.2.trace = B.2.trace := by
  induction h with
  | rel _ _ h =>
    obtain ⟨R, S, h1, h2⟩ := h
    rw [h1, h2, Matrix.trace_mul_comm]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem not_sse : ¬ SSE ⟨1, !![1, 0; 0, 1]⟩ ⟨1, !![1, 0; 0, 0]⟩ := fun h =>
  absurd h.trace_eq (by decide)

theorem not_similar : ¬ SimilarZ !![1, 0; 0, 1] !![1, 0; 0, 0] := by
  rintro ⟨C, h⟩
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
    mul_inv_cancel] at h1
  revert h1
  decide

/-- Trace 1, determinant -4. -/
theorem example_similar : SimilarZ !![0, 2; 2, 1] !![1, 2; 2, 0] :=
  ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩, by decide⟩

theorem example_sse : SSE ⟨1, !![0, 2; 2, 1]⟩ ⟨1, !![1, 2; 2, 0]⟩ :=
  band_statement 1 _ _ le_rfl (by decide) (by decide) (by decide) example_similar

end SSEBand
