import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Bezout

/-- Some integral domain has every singular 2 × 2 matrix a product of idempotents and is not Bezout. Proof.lean proves it. -/
def SalceZanardoFalse : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
    (∀ M : Matrix (Fin 2) (Fin 2) R, M.det = 0 →
      ∃ L : List (Matrix (Fin 2) (Fin 2) R), (∀ P ∈ L, IsIdempotentElem P) ∧ L.prod = M) ∧
    ¬ IsBezout R
