import PINKUS.Cert
import PINKUS.Pad

namespace PINKUS

theorem explicit_counterexample : ExplicitStatement :=
  ⟨condition₀.indep_left, condition₀.indep_right, condition₀, no_interpolant₀⟩

theorem fails_add (a b : ℕ) : SufficiencyFails (4 + a + b) (3 + a) := by
  induction b with
  | zero =>
    induction a with
    | zero => exact ⟨X₀, Y₀, explicit_counterexample⟩
    | succ a ih => exact fails_diag ih
  | succ b ih => exact fails_row ih

theorem sufficiency_fails_range : RangeStatement := by
  intro n k hk hn
  have h := fails_add (k - 3) (n - k - 1)
  rwa [show 4 + (k - 3) + (n - k - 1) = n by omega, show 3 + (k - 3) = k by omega] at h

theorem conjecture_fails_for {n k : ℕ} (hk : 3 ≤ k) (hn : k < n) : ¬ PinkusConjectureFor n k := by
  intro h
  obtain ⟨x, y, hx, _, hc, hno⟩ := sufficiency_fails_range n k hk hn
  exact hno ((h x y hx).mpr hc)

theorem pinkus_conjecture_false : NegationStatement :=
  fun h => conjecture_fails_for (n := 4) (k := 3) le_rfl (by norm_num) (h 4 3)

end PINKUS

#print axioms PINKUS.explicit_counterexample
#print axioms PINKUS.sufficiency_fails_range
#print axioms PINKUS.conjecture_fails_for
#print axioms PINKUS.pinkus_conjecture_false
