import SYMB47X.DescentZero
import SYMB47X.DescentP

/-! Question 4.7: the answer is yes over every perfect field, with a constant that depends on `I` only. -/

open MvPolynomial

namespace SYMB47X
universe u

/-- Characteristic 0: `A = 1` works for every `n ≥ 1`. -/
theorem lt_charZero {k : Type u} [Field k] [CharZero k] {N : ℕ} {I : Ideal (MvPolynomial (Fin (N + 1)) k)}
    (hI : IsGraded I) (h : I ≠ ⊥) (h' : I ≠ ⊤) {n : ℕ} (hn : 0 < n) :
    alpha (symbolicPower I (n - 1)) < alpha (symbolicPower I n) :=
  alpha_lt hI h h' hn descent_zero

/-- Characteristic `p`: `A = μ + 1` works for every `n ≥ 1` when `μ` elements generate `I`. -/
theorem lt_charP {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {N μ : ℕ}
    (g : Fin μ → MvPolynomial (Fin (N + 1)) k) (hI : IsGraded (Ideal.span (Set.range g)))
    (h : Ideal.span (Set.range g) ≠ ⊥) (h' : Ideal.span (Set.range g) ≠ ⊤) {n : ℕ} (hn : 0 < n) :
    alpha (symbolicPower (Ideal.span (Set.range g)) (n - (μ + 1))) <
      alpha (symbolicPower (Ideal.span (Set.range g)) n) :=
  alpha_lt hI h h' hn (descent_p p g)

/-- **Question 4.7 of arXiv:2612.31989v1, answered yes.** -/
theorem question47 : Question47.{u} := by
  intro k _ _ N I hI h h'
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨μ, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    exact ⟨μ + 1, Nat.succ_pos μ, 1, fun n hn => lt_charP p g hI h h' hn⟩
  · have : CharZero k := CharP.charP_to_charZero k
    exact ⟨1, one_pos, 1, fun n hn => lt_charZero hI h h' hn⟩

end SYMB47X

#print axioms SYMB47X.question47
