import SYMB47A.Coeff

/-! Iterates of a derivation in characteristic `p`, and the trace-like operator of the written proof. -/

namespace SYMB47A

open Finset

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem iterate_leibniz (D : Derivation k R R) (n : ℕ) (a b : R) :
    D^[n] (a * b) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add, smul_eq_mul,
      sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [mul_comm, n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

theorem iterate_const_mul (D : Derivation k R R) {a : R} (ha : D a = 0) (n : ℕ) (x : R) :
    D^[n] (a * x) = a * D^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, D.leibniz, ha, smul_zero, add_zero, smul_eq_mul,
      ← Function.iterate_succ_apply' (f := D)]

theorem iterate_pow_self (D : Derivation k R R) {z : R} (hz : D z = 1) (n : ℕ) : D^[n] (z ^ n) = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, D.leibniz_pow, hz, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul,
      iterate_const_mul D (D.map_natCast _), ih, Nat.factorial_succ, Nat.cast_mul]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] [CharP k p] in
theorem deriv_pow_char [CharP R p] (D : Derivation k R R) (c : R) : D (c ^ p) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- The truncated exponential `∑_{i<p} D^i f t^i / i!`. -/
noncomputable def tau (D : Derivation k R R) (f : R) : Polynomial R :=
  ∑ i ∈ range p, Polynomial.monomial i (((i.factorial : k)⁻¹) • D^[i] f)

omit [Fact p.Prime] [CharP k p] in
theorem coeff_tau (D : Derivation k R R) (f : R) (m : ℕ) :
    (tau p D f).coeff m = if m < p then ((m.factorial : k)⁻¹) • D^[m] f else 0 := by
  simp only [tau, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_range]

theorem fact_ne {m : ℕ} (hm : m < p) : (m.factorial : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p, (Fact.out : p.Prime).dvd_factorial]
  omega

theorem coeff_tau_mul (D : Derivation k R R) (f g : R) {m : ℕ} (hm : m < p) :
    (tau p D (f * g)).coeff m = (tau p D f * tau p D g).coeff m := by
  rw [coeff_tau, ite_eq_left hm, iterate_leibniz, Polynomial.coeff_mul, smul_sum]
  refine sum_congr rfl fun ij hij => ?_
  have h := mem_antidiagonal.1 hij
  rw [coeff_tau, coeff_tau, ite_eq_left (by omega), ite_eq_left (by omega), smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul k,
    smul_smul]
  congr 1
  have h1 : ((m.choose ij.1 * ij.1.factorial * ij.2.factorial : ℕ) : k) = (m.factorial : ℕ) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show ij.1 ≤ m by omega), show m - ij.1 = ij.2 by omega]
  push_cast at h1
  have := fact_ne (k := k) p hm
  have := fact_ne (k := k) p (show ij.1 < p by omega)
  have := fact_ne (k := k) p (show ij.2 < p by omega)
  field_simp
  linear_combination h1

theorem coeff_mul_congr {a a' b : Polynomial R} {m : ℕ} (h : ∀ i ≤ m, a.coeff i = a'.coeff i) :
    (a * b).coeff m = (a' * b).coeff m := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [h _ (by have := mem_antidiagonal.1 hij; omega)]

theorem coeff_tau_pow (D : Derivation k R R) (h : R) (n : ℕ) : ∀ m < p,
    (tau p D (h ^ n)).coeff m = (tau p D h ^ n).coeff m := by
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero, pow_zero, coeff_tau, ite_eq_left hm, Polynomial.coeff_one]
    rcases m with _ | m
    · simp
    · have h0 : D^[m] (0 : R) = 0 := Function.iterate_fixed (map_zero D) m
      rw [Function.iterate_succ_apply, D.map_one_eq_zero, h0]; simp
  | succ n ih =>
    intro m hm
    rw [pow_succ, coeff_tau_mul p D _ _ hm, pow_succ]
    exact coeff_mul_congr fun i hi => ih i (by omega)

theorem tau_deriv (D : Derivation k R R) (h : R) (hp : D^[p] h = 0) :
    tau p D (D h) = Polynomial.derivative (tau p D h) := by
  ext m
  rw [Polynomial.coeff_derivative, coeff_tau, coeff_tau, ← Function.iterate_succ_apply]
  rcases lt_trichotomy (m + 1) p with hm | hm | hm
  · rw [ite_eq_left (by omega), ite_eq_left hm]
    have h1 := fact_ne (k := k) p hm
    have h2 := fact_ne (k := k) p (show m < p by omega)
    have h3 : ((m : R) + 1) = algebraMap k R ((m : k) + 1) := by simp
    rw [h3, mul_comm, ← Algebra.smul_def, smul_smul]
    congr 1
    rw [Nat.factorial_succ] at h1 ⊢
    push_cast at h1 ⊢
    have h4 : (m : k) + 1 ≠ 0 := left_ne_zero_of_mul h1
    field_simp
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.succ_eq_add_one, hm, hp, smul_zero, zero_mul]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

/-- `D^(p-1)(h^(p-1) D h) = (p-1)! (D h)^p` when `D^p h = 0`. -/
theorem iterate_formula [CharP R p] (D : Derivation k R R) (h : R) (hp : D^[p] h = 0) :
    D^[p - 1] (h ^ (p - 1) * D h) = ((p - 1).factorial : R) * D h ^ p := by
  have h2 := (Fact.out : p.Prime).two_le
  have h1 : (tau p D (h ^ (p - 1) * D h)).coeff (p - 1) = D h ^ p := by
    rw [coeff_tau_mul p D _ _ (by omega),
      coeff_mul_congr (fun i hi => coeff_tau_pow p D h (p - 1) i (by omega)), tau_deriv p D h hp,
      coeff_pow_mul_derivative, Nat.sub_add_cancel (by omega)]
    have h3 := coeff_pow_char p (tau p D h) 1
    rw [pow_one] at h3
    rw [h3, coeff_tau, ite_eq_left (by omega)]
    simp
  rw [coeff_tau, ite_eq_left (by omega)] at h1
  rw [← h1]
  have h4 : ((p - 1).factorial : R) = algebraMap k R ((p - 1).factorial : k) := by simp
  rw [h4, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ (fact_ne p (by omega)), one_smul]

/-- The operator `δ^(p-1) D^(p-1)`. -/
noncomputable def trop (D δ : Derivation k R R) : R →+ R :=
  AddMonoidHom.mk' (fun x => δ^[p - 1] (D^[p - 1] x)) fun x y => by
    have h : ∀ (E : Derivation k R R) (n : ℕ) (x y : R), E^[n] (x + y) = E^[n] x + E^[n] y := fun E n =>
      iterate_map_add E n
    rw [h, h]

omit [Fact p.Prime] [CharP k p] in
theorem trop_pow_mul [CharP R p] (D δ : Derivation k R R) (c x : R) : trop p D δ (c ^ p * x) = c ^ p * trop p D δ x := by
  change δ^[p - 1] (D^[p - 1] _) = _ * δ^[p - 1] (D^[p - 1] _)
  rw [iterate_const_mul D (deriv_pow_char p D c), iterate_const_mul δ (deriv_pow_char p δ c)]

theorem trop_formula [CharP R p] (D δ : Derivation k R R) {z : R} (h1 : D z = 0) (h2 : δ z = 1) (h : R)
    (hp : D^[p] h = 0) : trop p D δ (h ^ (p - 1) * D h * z ^ (p - 1)) = D h ^ p := by
  change δ^[p - 1] (D^[p - 1] _) = _
  have h3 : D (z ^ (p - 1)) = 0 := by rw [D.leibniz_pow, h1, smul_zero, smul_zero]
  have h4 : δ ((p - 1).factorial * D h ^ p) = 0 := by
    rw [δ.leibniz, deriv_pow_char p, δ.map_natCast, smul_zero, smul_zero, add_zero]
  have h5 : ((p - 1).factorial : R) = -1 := by
    have := congrArg (ZMod.castHom dvd_rfl R) (ZMod.wilsons_lemma p)
    rwa [map_natCast, map_neg, map_one] at this
  rw [mul_comm, iterate_const_mul D h3, iterate_formula p D h hp, mul_comm, iterate_const_mul δ h4,
    iterate_pow_self δ h2, h5]
  ring

/-- A `p`-th iterate of a derivation is a derivation. -/
noncomputable def iterDer [CharP R p] (D : Derivation k R R) : Derivation k R R :=
  Derivation.mk' ((D : R →ₗ[k] R) ^ p) fun a b => by
    have hD : ∀ x, ((D : R →ₗ[k] R) ^ p) x = D^[p] x := fun x => by rw [Module.End.pow_apply]; rfl
    have h0 := (Fact.out : p.Prime).pos
    rw [hD, hD, hD, iterate_leibniz, sum_eq_add_of_mem (0, p) (p, 0) (by simp) (by simp)
      (by simp only [ne_eq, Prod.mk.injEq, not_and]; omega)]
    · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id, smul_eq_mul]
      ring
    · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
      have h3 := mem_antidiagonal.1 hij
      simp only [ne_eq, Prod.mk.injEq] at h1 h2 h3 ⊢
      rw [← Nat.cast_smul_eq_nsmul R, (CharP.cast_eq_zero_iff R p _).2
        ((Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)), zero_smul]

omit [CharP k p] in
theorem iterDer_apply [CharP R p] (D : Derivation k R R) (x : R) : iterDer p D x = D^[p] x := by
  change ((D : R →ₗ[k] R) ^ p) x = _
  rw [Module.End.pow_apply]; rfl

end SYMB47A
