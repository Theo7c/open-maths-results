import TwoCapJoin

/-! Written for this package. It restates `TwoCap.Join.excluded` with every definition unfolded to Mathlib terms, and
prints the axioms. It adds no mathematics and no native evaluation. See `../STATEMENT.md` for what is NOT claimed. -/

open MeasureTheory
open scoped RealInnerProductSpace

/-- `sSup ((fun y => ⟪y, u⟫) '' K)` is the support function of `K` at `u`. The hypothesis `caps` is an ASSUMPTION
(for a body homothetic to its floating body it is a cited result of Meyer and Reisner, not proved here). -/
theorem Verify.two_cap_exclusion {K : Set (EuclideanSpace ℝ (Fin 3))} {lam D v : ℝ} {u0 u1 : EuclideanSpace ℝ (Fin 3)}
    (region : (39/100 ≤ lam ∧ lam ≤ 103/250 ∧ 23/20 ≤ D) ∨
      (103/250 ≤ lam ∧ lam ≤ 11/25 ∧ 6/5 ≤ D) ∨
      (361/500 ≤ lam ∧ lam ≤ 371/500 ∧ 6/5 ≤ D) ∨
      (371/500 ≤ lam ∧ lam ≤ 94/125 ∧ 23/20 ≤ D) ∨
      (94/125 ≤ lam ∧ lam ≤ 19/25 ∧ 9/8 ≤ D))
    (ceiling : D ≤ 913/500)
    (convex : Convex ℝ K) (compact : IsCompact K) (nonempty : K.Nonempty) (symm : ∀ y ∈ K, -y ∈ K)
    (inertia : ∀ q : Fin 3 → Fin 3 → ℝ, ∑ i, q i i = 0 → ∫ y in K, ∑ i, ∑ j, q i j * (y i * y j) = 0)
    (caps : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      volume.real {y | y ∈ K ∧ lam * sSup ((fun y => ⟪y, u⟫) '' K) ≤ ⟪y, u⟫} = v)
    (norm_u0 : ‖u0‖ = 1) (norm_u1 : ‖u1‖ = 1)
    (supp_min : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 1 ≤ sSup ((fun y => ⟪y, u⟫) '' K))
    (supp_max : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → sSup ((fun y => ⟪y, u⟫) '' K) ≤ D)
    (supp_u0 : sSup ((fun y => ⟪y, u0⟫) '' K) = 1) (supp_u1 : sSup ((fun y => ⟪y, u1⟫) '' K) = D) : False :=
  TwoCap.Join.excluded region ceiling
    ⟨convex, compact, nonempty, symm, inertia, caps, norm_u0, norm_u1, supp_min, supp_max, supp_u0, supp_u1⟩

#print axioms TwoCap.Join.excluded
#print axioms Verify.two_cap_exclusion
