import Mathlib

/-!
# UTC: definitions and final statement

Source: M. Y. Lim, "On asymptotics of unitriangular groups", arXiv:2612.35750v1, Conjecture 2.16.
Notation follows Section 2 of the source. `[n]` is `Fin n` (so the numbering starts at 0).
-/

open scoped BigOperators
open Matrix

namespace UTC

/-! ## Set partitions: arcs, crossings, chains -/

/-- `Λ ⊢ [n]`: a set partition of `[n]`. -/
abbrev SetPartition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

section Combinatorics
variable {n : ℕ}

/-- `(i, j)` is an arc: `i < j` are consecutive elements of the same part. -/
def IsArc (Λ : SetPartition n) (i j : Fin n) : Prop :=
  i < j ∧ ∃ P ∈ Λ.parts, i ∈ P ∧ j ∈ P ∧ ∀ k ∈ P, ¬ (i < k ∧ k < j)

instance (Λ : SetPartition n) (i j : Fin n) : Decidable (IsArc Λ i j) := by
  unfold IsArc; infer_instance

/-- `Arc(Λ)`. -/
def arcs (Λ : SetPartition n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => IsArc Λ p.1 p.2

/-- `Cr(Λ)`: the pairs `(i, j)` such that `((i,k),(j,l))` is a crossing for some `k, l`,
that is, both are arcs and `i < j < k < l`. -/
def Cr (Λ : SetPartition n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    ∃ k l, IsArc Λ p.1 k ∧ IsArc Λ p.2 l ∧ p.1 < p.2 ∧ p.2 < k ∧ k < l

/-- `d(Λ) = ∑ (j - i - 1)` over the arcs `(i, j)`; each term is a natural number as `i < j`. -/
def d (Λ : SetPartition n) : ℕ := ∑ p ∈ arcs Λ, ((p.2 : ℕ) - (p.1 : ℕ) - 1)

/-- `c = [i₀, …, i_{k+2}]` is a `k`-chain, `k ≥ 1`: `i₀ < ⋯ < i_{k+2}` and
`(i_j, i_{j+2})` is an arc for `0 ≤ j ≤ k`. -/
def IsKChain (Λ : SetPartition n) (k : ℕ) (c : List (Fin n)) : Prop :=
  1 ≤ k ∧ c.length = k + 3 ∧ c.Pairwise (· < ·) ∧
    ∀ (j : ℕ) (h : j + 2 < c.length), IsArc Λ (c.get ⟨j, by omega⟩) (c.get ⟨j + 2, h⟩)

/-- A maximal chain: a `k`-chain that is not a contiguous part of any `(k+1)`-chain. -/
def IsMaxChain (Λ : SetPartition n) (c : List (Fin n)) : Prop :=
  ∃ k, IsKChain Λ k c ∧ ∀ c', IsKChain Λ (k + 1) c' → ¬ c <:+: c'

/-- `m(Λ)`: the number of maximal chains. -/
noncomputable def m (Λ : SetPartition n) : ℕ := {c | IsMaxChain Λ c}.ncard

/-- `𝒩 = Φ⁺ \ ⋃_{(i,j) arc} {(i,k) : i < k < j}`. -/
def cN (Λ : SetPartition n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ ∃ j, IsArc Λ p.1 j ∧ p.2 < j

end Combinatorics

/-! ## The group, the linear character `λ` and the supercharacter `ξ_Λ` -/

/-- Upper unitriangular matrices: `1` on the diagonal, `0` below it. -/
def IsUnitri {n : ℕ} {F : Type*} [Field F] (g : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i, g i i = 1) ∧ ∀ i j, j < i → g i j = 0

/-- `UT_n(q)`, as a subgroup of the invertible matrices over `F = 𝔽_q`. -/
def UT (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {g | IsUnitri (g : Matrix (Fin n) (Fin n) F)}
  one_mem' := ⟨fun i => by simp, fun i j h => by simp [h.ne']⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ha, hb, one_mul]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [ha' _ _ h, zero_mul]
        · rw [hb' _ _ h, mul_zero]
      · simp
    · rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k i with h1 | h1
      · rw [ha' _ _ h1, zero_mul]
      · rw [hb' _ _ (h.trans_le h1), mul_zero]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have ht : (a : Matrix (Fin n) (Fin n) F).BlockTriangular id := fun i j h => ha' i j h
    have : Invertible (a : Matrix (Fin n) (Fin n) F) := a.isUnit.invertible
    have hi := Matrix.blockTriangular_inv_of_blockTriangular ht
    have hmul : (a : Matrix (Fin n) (Fin n) F) * ((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hlow : ∀ i j, j < i → ((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0 := by
      intro i j h
      rw [Matrix.coe_units_inv]; exact hi h
    refine ⟨fun i => ?_, hlow⟩
    have h1 := congrFun (congrFun hmul i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · simpa [ha] using h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ha' _ _ h, zero_mul]
      · rw [hlow _ _ h, mul_zero]
    · simp

section Characters
variable {n : ℕ} {F : Type*} [Field F]

/-- The matrix of an element of `UT_n(q)`. -/
def mat (g : UT n F) : Matrix (Fin n) (Fin n) F := ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)

/-- The pattern group `1 + 𝔠` of a set `C` of positions, as a subset of `UT_n(q)`. -/
def patternSet (C : Finset (Fin n × Fin n)) : Set (UT n F) :=
  {g | ∀ i j, i < j → (i, j) ∉ C → mat g i j = 0}

/-- A labelling of the arcs of `Λ` by elements of `𝔽_q^×`. -/
abbrev Labelling (Λ : SetPartition n) (F : Type*) [Field F] :=
  {p : Fin n × Fin n // IsArc Λ p.1 p.2} → Fˣ

/-- `e* = ∑_{(i,j) arc} a_{ij} e*_{ij}`, where `e*_{ij}(x) = x_{ij}`. -/
def eStar {Λ : SetPartition n} (a : Labelling Λ F) (x : Matrix (Fin n) (Fin n) F) : F :=
  ∑ p : {p : Fin n × Fin n // IsArc Λ p.1 p.2}, (a p : F) * x p.1.1 p.1.2

/-- `λ(1 + x) = ψ(e*(x))`. -/
def lam (ψ : AddChar F ℂ) {Λ : SetPartition n} (a : Labelling Λ F) (g : UT n F) : ℂ :=
  ψ (eStar a (mat g - 1))

open Classical in
/-- The supercharacter `ξ_Λ = λ^{UT_n(q)}`, by the usual formula for an induced character:
`ξ(g) = |N|⁻¹ ∑_u λ°(u⁻¹ g u)`, with `λ° = λ` on `N` and `0` off `N`. -/
noncomputable def xi [Fintype F] (ψ : AddChar F ℂ) {Λ : SetPartition n} (a : Labelling Λ F)
    (g : UT n F) : ℂ :=
  (Nat.card (patternSet (F := F) (cN Λ)) : ℂ)⁻¹ *
    ∑ u : UT n F, if u⁻¹ * g * u ∈ patternSet (F := F) (cN Λ) then lam ψ a (u⁻¹ * g * u) else 0

end Characters

/-- `χ` is an irreducible complex character of `G`: the character of an irreducible
representation on some `ℂ^r`. -/
def IsIrrChar {G : Type*} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (r : ℕ) (ρ : Representation ℂ G (Fin r → ℂ)), ρ.IsIrreducible ∧ ρ.character = χ

/-- `⟨χ, ξ⟩ = |G|⁻¹ ∑_g χ(g) conj(ξ(g))`. -/
noncomputable def charInner {G : Type*} [Fintype G] (χ ξ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, χ g * star (ξ g)

section Statement
variable {n : ℕ} {F : Type*} [Field F] [Fintype F]

open Classical in
/-- The irreducible constituents of `ξ_Λ`. -/
def constituents (ψ : AddChar F ℂ) {Λ : SetPartition n} (a : Labelling Λ F) : Set (UT n F → ℂ) :=
  {χ | IsIrrChar χ ∧ charInner χ (xi ψ a) ≠ 0}

/-- `N_{Λ,e}(q)`: the number of irreducible constituents of `ξ_Λ` of degree `q^e`.
Counted in `ℕ∞`, so that `0` can only mean "none". -/
noncomputable def numConst (ψ : AddChar F ℂ) {Λ : SetPartition n} (a : Labelling Λ F) (e : ℕ) : ℕ∞ :=
  {χ ∈ constituents ψ a | χ 1 = (Fintype.card F : ℂ) ^ e}.encard

end Statement

/-- **Conjecture 2.16**, for every finite field, every labelling and every nontrivial `ψ`:
if `e < d(Λ) - (|Cr(Λ)| + m(Λ))/2` then `N_{Λ,e}(q) = 0`. -/
def Conjecture216 : Prop :=
  ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (Λ : SetPartition n) (a : Labelling Λ F) (e : ℕ),
      (e : ℚ) < (d Λ : ℚ) - (((Cr Λ).card : ℚ) + (m Λ : ℚ)) / 2 → numConst ψ a e = 0

/-- The Corollary (the source's Theorem 2.15 without `p ≥ n`): `ξ_Λ` has at most `q^{m(Λ)}`
irreducible constituents. -/
def ConstituentBound : Prop :=
  ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (Λ : SetPartition n) (a : Labelling Λ F),
      (constituents ψ a).encard ≤ ((Fintype.card F ^ m Λ : ℕ) : ℕ∞)

end UTC
