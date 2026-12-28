import KRULLGP.Defs
import KRULLGP.Peri
import KRULLGP.ClassGroup
import KRULLGP.Limit
import KRULLGP.Base

/-! Theorem A. -/

universe u

namespace KRULLGP
open MvPolynomial

/-- The starting stage. -/
noncomputable def X0 (k : Type u) [Field k] : Stg k where
  T := T0 k
  G := G0 k

theorem X0_good (k : Type u) [Field k] (i : Bool × Bool) : (X0 k).Good (X i : T0 k) :=
  ⟨⟨MvPolynomial.X_prime, _, G0_hm k i⟩, G0_good k i⟩

/-- The graded ring of the counterexample. -/
noncomputable def theCox (k : Type u) [Field k] : Cox k (X0 k).L :=
  (X0 k).cox (X0_good k (true, true)) (X0_good k (true, false)) (X0_good k (false, true))
    (X0_good k (false, false)) (G0_hm k (true, true)) (G0_hm k (true, false)) (G0_hm k (false, true))
    (G0_hm k (false, false)) (X_not_dvd k (by simp)) (X_not_dvd k (by simp))

/-- Over any field `k` there is a globally perinormal Krull domain with divisor class group `ℤ`. -/
theorem theoremA : Statement.{u} := fun k _ =>
  ⟨(theCox k).R, inferInstance, inferInstance, inferInstance, inferInstance,
    (theCox k).globallyPerinormal, (theCox k).classGroup⟩

/-- The converse of Epstein-Shapiro's theorem `thm:class` (1) is false. -/
theorem converse_false : ¬ ConverseOfClassTheorem.{0} := by
  intro h
  obtain ⟨R, _, _, _, _, hR, ⟨e⟩⟩ := theoremA.{0} ℚ
  have h1 := h R hR (e.symm 1)
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h1
  obtain ⟨n, hn, h2⟩ := h1
  have h3 := congrArg e h2
  rw [map_nsmul, e.apply_symm_apply, map_zero, nsmul_eq_mul, mul_one] at h3
  omega

end KRULLGP

#print axioms KRULLGP.theoremA
#print axioms KRULLGP.converse_false
