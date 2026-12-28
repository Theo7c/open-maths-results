import SYMB47A.Defs

/-! Two coefficient identities for one-variable polynomials (copied from the reviewed package `SYMB47X`, module `Shift`):
the coefficient of `t^m` in `g^m g'` is the coefficient of `t^(m+1)` in `g^(m+1)`; in characteristic `p` the
coefficient of `t^Q` in `g^Q` is the `Q`-th power of the coefficient of `t` in `g`. -/

namespace SYMB47A

section
open Polynomial

theorem coeff_pow_mul_derivative_int {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (g : A[X]) (m : ℕ) :
    (g ^ m * derivative g).coeff m = (g ^ (m + 1)).coeff (m + 1) := by
  have h := coeff_derivative (g ^ (m + 1)) m
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, coeff_C_mul] at h
  have h0 : ((m + 1 : ℕ) : A) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  apply mul_left_cancel₀ h0
  rw [h]; push_cast; ring

theorem coeff_pow_mul_derivative {R : Type*} [CommRing R] (g : R[X]) (m : ℕ) :
    (g ^ m * derivative g).coeff m = (g ^ (m + 1)).coeff (m + 1) := by
  let φ : MvPolynomial R ℤ →+* R := (MvPolynomial.aeval (fun r : R => r)).toRingHom
  have hφ : Function.Surjective φ := fun r => ⟨MvPolynomial.X r, by simp [φ]⟩
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective φ hφ g
  have h := congrArg φ (coeff_pow_mul_derivative_int G m)
  rw [← coeff_map, ← coeff_map] at h
  simpa [derivative_map] using h

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem pow_eq (g : R[X]) (a : ℕ) :
    g ^ p ^ a = C (g.coeff 0 ^ p ^ a) + X ^ p ^ a * g.divX ^ p ^ a := by
  conv_lhs => rw [← divX_mul_X_add g]
  rw [add_pow_char_pow, mul_pow, C_pow, add_comm, mul_comm (X ^ p ^ a)]

theorem coeff_pow_char (g : R[X]) (a : ℕ) : (g ^ p ^ a).coeff (p ^ a) = g.coeff 1 ^ p ^ a := by
  have hp : p ^ a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [pow_eq p, coeff_add, coeff_C, ite_eq_right hp, zero_add, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, coeff_divX]

end

end SYMB47A
