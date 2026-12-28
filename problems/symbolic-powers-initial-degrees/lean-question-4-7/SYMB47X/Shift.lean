import SYMB47X.Defs

/-! The key formula. For `g ∈ R[t]` and `Q ≥ 1`, the coefficient of `t^(Q-1)` in `g^(Q-1) g'` is the coefficient
of `t^Q` in `g^Q`; in characteristic `p` with `Q = p^a` that is the `Q`-th power of the coefficient of `t` in `g`.
Applied to `g = h(x_i + t)` this gives `hasse (h^(Q-1) ∂h) = (∂h)^Q`, where `hasse` is the Hasse derivative of order
`Q-1` in `x_i`, which is linear over `Q`-th powers. -/

namespace SYMB47X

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

theorem coeff_pow_mul_char (c g : R[X]) (a : ℕ) :
    (c ^ p ^ a * g).coeff (p ^ a - 1) = c.coeff 0 ^ p ^ a * g.coeff (p ^ a - 1) := by
  have hp : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos _
  rw [pow_eq p, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

end

open MvPolynomial

variable {σ k : Type*} [DecidableEq σ] [Field k]

/-- `h(x) ↦ h(x_i + t)`. -/
noncomputable def shift (i : σ) : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial σ k) :=
  aeval fun j => Polynomial.C (X j) + if j = i then Polynomial.X else 0

theorem shift_X (i j : σ) :
    shift (k := k) i (X j) = Polynomial.C (X j) + if j = i then Polynomial.X else 0 := by
  simp [shift]

theorem shift_C (i : σ) (r : k) : shift i (C r) = Polynomial.C (C r) := by
  rw [shift, aeval_C]; rfl

theorem shift_coeff_zero (i : σ) (h : MvPolynomial σ k) : (shift i h).coeff 0 = h := by
  induction h using MvPolynomial.induction_on with
  | C r => rw [shift_C, Polynomial.coeff_C_zero]
  | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, Polynomial.mul_coeff_zero, hf, shift_X]
    split_ifs <;> simp

theorem derivative_shift (i : σ) (h : MvPolynomial σ k) :
    Polynomial.derivative (shift i h) = shift i (pderiv i h) := by
  induction h using MvPolynomial.induction_on with
  | C r => rw [shift_C, pderiv_C, map_zero, Polynomial.derivative_C]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    have hX : Polynomial.derivative (shift (k := k) i (X j)) = shift i (pderiv i (X j)) := by
      rw [shift_X, pderiv_X]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [map_mul, Polynomial.derivative_mul, hf, hX, pderiv_mul, map_add, map_mul, map_mul]

theorem shift_coeff_one (i : σ) (h : MvPolynomial σ k) : (shift i h).coeff 1 = pderiv i h := by
  have h1 := Polynomial.coeff_derivative (shift i h) 0
  rw [derivative_shift, shift_coeff_zero] at h1
  simpa using h1.symm

/-- The Hasse derivative of order `m` in the variable `x_i`. -/
noncomputable def hasse (i : σ) (m : ℕ) : MvPolynomial σ k →+ MvPolynomial σ k where
  toFun g := (shift i g).coeff m
  map_zero' := by simp
  map_add' := by simp

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem hasse_pow_mul (i : σ) (a : ℕ) (c g : MvPolynomial σ k) :
    hasse i (p ^ a - 1) (c ^ p ^ a * g) = c ^ p ^ a * hasse i (p ^ a - 1) g := by
  change (shift i _).coeff _ = _ * (shift i g).coeff _
  rw [map_mul, map_pow, coeff_pow_mul_char p, shift_coeff_zero]

/-- The formula replacing (b) of the written proof. -/
theorem hasse_formula (i : σ) (a : ℕ) (h : MvPolynomial σ k) :
    hasse i (p ^ a - 1) (h ^ (p ^ a - 1) * pderiv i h) = pderiv i h ^ p ^ a := by
  have hp : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos _
  change (shift i _).coeff _ = _
  rw [map_mul, map_pow, ← derivative_shift, coeff_pow_mul_derivative, Nat.sub_add_cancel hp, coeff_pow_char p,
    shift_coeff_one]

end SYMB47X
