import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-! Definitions and targets. Source: Burcroff-Luntzlara, arXiv:2006.12481v2, Sections 1 and 6.
See `SOURCE-MAP.md`. -/

open scoped Pointwise

namespace MINCOMP

/-- `C` is an additive complement to `W` in the integers: `C + W = ℤ`. -/
def IsComplement (C W : Set ℤ) : Prop := C + W = Set.univ

/-- `C` is a minimal additive complement to `W`: a complement, and no proper subset is one. -/
def IsMinimalComplement (C W : Set ℤ) : Prop :=
  IsComplement C W ∧ ∀ C' : Set ℤ, C' ⊂ C → ¬ IsComplement C' W

/-- `W` has a minimal additive complement. -/
def HasMinimalComplement (W : Set ℤ) : Prop := ∃ C : Set ℤ, IsMinimalComplement C W

/-- `C` arises as a minimal additive complement. -/
def ArisesAsMinimalComplement (C : Set ℤ) : Prop := ∃ W : Set ℤ, IsMinimalComplement C W

/-- Each set is a minimal additive complement to the other. -/
def IsCoMinimalPair (A B : Set ℤ) : Prop :=
  IsMinimalComplement A B ∧ IsMinimalComplement B A

/-- `S` is part of a co-minimal pair. -/
def InCoMinimalPair (S : Set ℤ) : Prop := ∃ W : Set ℤ, IsCoMinimalPair S W

/-- `C = {0, 2, 4, ...} ∪ {-1, -5, -9, ...}`. -/
def C : Set ℤ := {z | ∃ n : ℕ, z = 2 * (n : ℤ)} ∪ {z | ∃ n : ℕ, z = -1 - 4 * (n : ℤ)}

/-- `W0 = {0, 1} ∪ {-2, -6, -10, ...}`. -/
def W0 : Set ℤ := {0, 1} ∪ {z | ∃ n : ℕ, z = -2 - 4 * (n : ℤ)}

/-- Part 1: `{0, 1, 2, 3}` is a minimal complement to `C`. -/
def Part1 : Prop := IsMinimalComplement {0, 1, 2, 3} C

/-- Part 2: `C` is a minimal complement to `W0`. -/
def Part2 : Prop := IsMinimalComplement C W0

/-- Part 3: `C` belongs to no co-minimal pair. -/
def Part3 : Prop := ¬ InCoMinimalPair C

/-- The Theorem of the paper proof. -/
def Statement : Prop := Part1 ∧ Part2 ∧ Part3

/-- The source's question: does there exist a set of integers that both arises as and has a
minimal additive complement but is not part of a co-minimal pair? -/
def SourceQuestion : Prop :=
  ∃ S : Set ℤ, ArisesAsMinimalComplement S ∧ HasMinimalComplement S ∧ ¬ InCoMinimalPair S

/-! ### Small tests of the definitions -/

/-- The order of a co-minimal pair does not matter. -/
example (A B : Set ℤ) (h : IsCoMinimalPair A B) : IsCoMinimalPair B A := ⟨h.2, h.1⟩

/-- The empty set is never a complement, and nothing is a complement to it. -/
example (W : Set ℤ) : ¬ IsComplement ∅ W ∧ ¬ IsComplement W ∅ := by
  simp [IsComplement, Set.empty_ne_univ]

/-- `({0}, ℤ)` is a co-minimal pair, so the notion is not empty. -/
example : IsCoMinimalPair {0} Set.univ := by
  refine ⟨⟨by simp [IsComplement], fun C' h => ?_⟩, ⟨by simp [IsComplement], fun C' h => ?_⟩⟩
  · rw [Set.ssubset_singleton_iff] at h
    simp [h, IsComplement, Set.empty_ne_univ]
  · simpa [IsComplement] using h.ne

/-- `ℤ` is a complement to itself but not a minimal one. -/
example : IsComplement Set.univ Set.univ ∧ ¬ IsMinimalComplement Set.univ Set.univ := by
  refine ⟨by simp [IsComplement], fun h => h.2 {0} ?_ (by simp [IsComplement])⟩
  refine (Set.ssubset_univ_iff).2 fun h0 => ?_
  have : (1 : ℤ) ∈ ({0} : Set ℤ) := h0 ▸ Set.mem_univ _
  simp at this

/-- Elements and non-elements of `C`. -/
example : (0 : ℤ) ∈ C ∧ (2 : ℤ) ∈ C ∧ (-1 : ℤ) ∈ C ∧ (-5 : ℤ) ∈ C ∧ (1 : ℤ) ∉ C ∧ (-2 : ℤ) ∉ C ∧
    (-3 : ℤ) ∉ C := by
  refine ⟨.inl ⟨0, by simp⟩, .inl ⟨1, by simp⟩, .inr ⟨0, by simp⟩, .inr ⟨1, by norm_num⟩, ?_, ?_, ?_⟩ <;>
  · rintro (⟨n, h⟩ | ⟨n, h⟩) <;> omega

end MINCOMP
