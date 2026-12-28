import Mathlib

/-! # WIT32: definitions, final statement, and the lemmas shared between workers (as `Prop`s; nothing assumed). -/
namespace WIT32
open Finset

/-- Every member has `k` elements. -/
def Uniform {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop := ∀ A ∈ F, A.card = k

/-- `s`-witness family: each `A ∈ F` has an `s`-subset `B` with `A ∩ A' ≠ B` for all `A' ∈ F`. -/
def Witnessed {n : ℕ} (s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ B ⊆ A, B.card = s ∧ ∀ A' ∈ F, A ∩ A' ≠ B

/-- Upper bound: the Theorem of the paper (`d = 2s-1`, so members have `2s` elements). -/
def UpperBound : Prop := ∀ s : ℕ, 2 ≤ s → ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
  Uniform (2 * s) F → Witnessed s F → F.card ≤ (n - 1).choose (2 * s - 1)

/-- `W_{2s-1,s}(n) = binom(n-1, 2s-1)` for all large `n`. -/
def Exact : Prop := ∀ s : ℕ, 2 ≤ s → ∃ N : ℕ, ∀ n ≥ N,
  IsGreatest {k | ∃ F : Finset (Finset (Fin n)), Uniform (2 * s) F ∧ Witnessed s F ∧ F.card = k}
    ((n - 1).choose (2 * s - 1))

/-- `B` is a star set of `F` and `x` is a possible centre. -/
def IsCentre {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (x : Fin n) : Prop :=
  (∃ A ∈ F, B ⊆ A) ∧ x ∉ B ∧ ∀ A ∈ F, B ⊆ A → x ∈ A

/-- Lemma 1: few transversals when `L(B)` is nonempty and `B` is not a star set. -/
def Lemma1 : Prop := ∀ (s n : ℕ), 2 ≤ s → ∀ (F : Finset (Finset (Fin n))) (B : Finset (Fin n)),
  Uniform (2 * s) F → B.card = s → (∃ A ∈ F, B ⊆ A) → (¬ ∃ x, IsCentre F B x) → ∀ 𝒮 : Finset (Finset (Fin n)),
  (∀ S ∈ 𝒮, S.card = s ∧ ∀ A ∈ F, B ⊆ A → (S ∩ (A \ B)).Nonempty) → 𝒮.card ≤ s ^ 2 * n ^ (s - 2)

/-- Lemma 4: a centre `o` with linearly many vertices, each in many star sets centred at `o`. -/
def Lemma4 : Prop := ∀ s : ℕ, 2 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
  Uniform (2 * s) F → Witnessed s F → (n - 1).choose (2 * s - 1) ≤ F.card →
  ∃ (o : Fin n) (W : Finset (Fin n)), o ∉ W ∧ c * n ≤ W.card ∧ ∀ z ∈ W, ∃ 𝒯 : Finset (Finset (Fin n)),
    c * (n : ℝ) ^ (s - 1) ≤ 𝒯.card ∧ ∀ T ∈ 𝒯, T.card = s ∧ z ∈ T ∧ IsCentre F T o

end WIT32
