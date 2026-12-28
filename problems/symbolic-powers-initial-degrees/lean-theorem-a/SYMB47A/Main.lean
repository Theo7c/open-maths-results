import SYMB47A.DescentZero
import SYMB47A.DescentP

/-! Theorem A of the written proof: `α(I^(n-A)) < α(I^(n))` with `A = max(1, N-1)`. -/

open MvPolynomial

namespace SYMB47A
universe u

theorem alphaAttained : AlphaAttained.{u} := fun _ _ _ _ hI h0 n => alpha_spec hI h0 n

theorem symbolicPower_anti {S : Type*} [CommRing S] (I : Ideal S) {m n : ℕ} (h : m ≤ n) :
    symbolicPower I n ≤ symbolicPower I m := fun g hg => mem_symbolicPower.2 fun P hP => by
  obtain ⟨s, hs, hsg⟩ := mem_symbolicPower.1 hg P hP
  exact ⟨s, hs, Ideal.pow_le_pow_right h hsg⟩

theorem theoremA : TheoremA.{u} := by
  intro k _ _ N I hI h0 h1 n hn
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    by_cases hirr : irr (Fin (N + 1)) k ∈ associatedPrimes _ (MvPolynomial (Fin (N + 1)) k ⧸ I)
    · exact lt_of_irr hI h0 h1 hirr hn (by omega)
    · exact alpha_lt hI h0 h1 hn (descent_p p hI h0 hirr)
  · have : CharZero k := CharP.charP_to_charZero k
    refine alpha_lt hI h0 h1 hn fun F d hF hF0 hd hpos => ?_
    obtain ⟨L, hL, h⟩ := descent_zero F d hF hF0 hd hpos
    exact ⟨L, symbolicPower_anti I (by omega) hL, h⟩

/-- **Theorem A**, the minimum in `α`, and Question 4.6 for `N ≤ 2`. -/
theorem fullStatement : FullStatement.{u} := ⟨theoremA, alphaAttained, question46Small_of theoremA⟩

end SYMB47A

#print axioms SYMB47A.theoremA
#print axioms SYMB47A.alphaAttained
#print axioms SYMB47A.fullStatement
