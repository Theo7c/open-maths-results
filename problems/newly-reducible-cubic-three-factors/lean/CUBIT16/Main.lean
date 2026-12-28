import Mathlib

/-! # CUBIT16: a cubic, irreducible over `ℚ`, whose second iterate is a product of three distinct
irreducible cubics (Question 1.9 of arXiv:2008.01222v1). Paper text: `paper-proof.md`. -/
namespace CUBIT16
open Polynomial

/-- `f(x) = -8/21 (9x³ - 126x² + 581x - 896)`. -/
noncomputable def f : ℚ[X] := C (-8/21) * (9 * X ^ 3 - 126 * X ^ 2 + 581 * X - 896)
noncomputable def q₁ : ℚ[X] := 12 * X ^ 3 - 182 * X ^ 2 + 903 * X - 1456
noncomputable def q₂ : ℚ[X] := 36 * X ^ 3 - 504 * X ^ 2 + 2345 * X - 3633
noncomputable def q₃ : ℚ[X] := 108 * X ^ 3 - 1386 * X ^ 2 + 5901 * X - 8351

/-- A cubic `a x³ + b x² + c x + d` over `ℤ` with no root modulo a prime `p ∤ a` is irreducible over `ℚ`. -/
theorem irr_of_mod (p : ℕ) [Fact p.Prime] (a b c d : ℤ) (ha : (a : ZMod p) ≠ 0)
    (h : ∀ x : ZMod p, (a : ZMod p) * x ^ 3 + b * x ^ 2 + c * x + d ≠ 0) :
    Irreducible (C (a : ℚ) * X ^ 3 + C (b : ℚ) * X ^ 2 + C (c : ℚ) * X + C (d : ℚ)) := by
  have ha' : (a : ℚ) ≠ 0 := by
    intro h0; apply ha; have : a = 0 := by exact_mod_cast h0
    simp [this]
  have hdeg := natDegree_cubic (b := (b : ℚ)) (c := c) (d := d) ha'
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have hr0 := (mem_roots'.1 hr).2
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr0
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  -- clear denominators
  have key : a * r.num ^ 3 + b * r.num ^ 2 * r.den + c * r.num * r.den ^ 2 + d * r.den ^ 3 = 0 := by
    have e : (r : ℚ) = r.num / r.den := (Rat.num_div_den r).symm
    rw [e] at hr0
    field_simp at hr0
    have : ((a * r.num ^ 3 + b * r.num ^ 2 * r.den + c * r.num * r.den ^ 2 + d * r.den ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast; linear_combination hr0
    exact_mod_cast this
  have key' := congrArg (Int.cast : ℤ → ZMod p) key
  push_cast at key'
  by_cases hq : (r.den : ZMod p) = 0
  · have hn : (r.num : ZMod p) = 0 := by
      rw [hq] at key'
      have : (a : ZMod p) * (r.num : ZMod p) ^ 3 = 0 := by linear_combination key'
      exact pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left ha)
    have h1 : p ∣ r.den := (ZMod.natCast_eq_zero_iff _ _).1 hq
    have h2 : p ∣ r.num.natAbs := Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn)
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.eq_one_of_dvd_coprimes r.reduced h2 h1)
  · apply h ((r.num : ZMod p) / r.den)
    field_simp
    linear_combination key'

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem irr₁ : Irreducible q₁ := by
  have h := irr_of_mod 5 12 (-182) 903 (-1456) (by decide) (by decide)
  convert h using 1; simp only [q₁]; push_cast; simp only [map_neg, map_ofNat]; ring
theorem irr₂ : Irreducible q₂ := by
  have h := irr_of_mod 5 36 (-504) 2345 (-3633) (by decide) (by decide)
  convert h using 1; simp only [q₂]; push_cast; simp only [map_neg, map_ofNat]; ring
theorem irr₃ : Irreducible q₃ := by
  have h := irr_of_mod 5 108 (-1386) 5901 (-8351) (by decide) (by decide)
  convert h using 1; simp only [q₃]; push_cast; simp only [map_neg, map_ofNat]; ring
theorem irr_f : Irreducible f := by
  have h := irr_of_mod 5 9 (-126) 581 (-896) (by decide) (by decide)
  have hu : IsUnit (C (-8/21 : ℚ)) := isUnit_C.2 (by norm_num)
  rw [f, irreducible_isUnit_mul hu]
  convert h using 1; push_cast; simp only [map_neg, map_ofNat]; ring

theorem deg₁ : q₁.natDegree = 3 := by unfold q₁; compute_degree!
theorem deg₂ : q₂.natDegree = 3 := by unfold q₂; compute_degree!
theorem deg₃ : q₃.natDegree = 3 := by unfold q₃; compute_degree!
theorem deg_f : f.natDegree = 3 := by
  rw [f, natDegree_C_mul (by norm_num)]; compute_degree!

theorem factorisation : f.comp f = C (64/21609) * (q₁ * q₂ * q₃) := by
  apply Polynomial.funext; intro x
  simp only [f, q₁, q₂, q₃, eval_comp, eval_mul, eval_add, eval_sub, eval_C, eval_pow, eval_X, eval_ofNat]
  ring

/-- Two associated rational polynomials have proportional values. -/
theorem not_assoc {p q : ℚ[X]} (h : p.eval 0 * q.eval 1 ≠ p.eval 1 * q.eval 0) : ¬ Associated p q := by
  rintro ⟨u, rfl⟩
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 u.isUnit
  apply h; rw [← hc]; simp only [eval_mul, eval_C]; ring

theorem na₁₂ : ¬ Associated q₁ q₂ := not_assoc (by simp [q₁, q₂]; norm_num)
theorem na₁₃ : ¬ Associated q₁ q₃ := not_assoc (by simp [q₁, q₃]; norm_num)
theorem na₂₃ : ¬ Associated q₂ q₃ := not_assoc (by simp [q₂, q₃]; norm_num)

/-- The theorem of the paper: `f` is an irreducible cubic and `f(f(x))` is the displayed product of three
irreducible cubics, pairwise distinct (even up to constant factors). -/
theorem main :
    f.natDegree = 3 ∧ Irreducible f ∧ f.comp f = C (64/21609) * (q₁ * q₂ * q₃) ∧
    (q₁.natDegree = 3 ∧ q₂.natDegree = 3 ∧ q₃.natDegree = 3) ∧
    (Irreducible q₁ ∧ Irreducible q₂ ∧ Irreducible q₃) ∧
    (¬ Associated q₁ q₂ ∧ ¬ Associated q₁ q₃ ∧ ¬ Associated q₂ q₃) :=
  ⟨deg_f, irr_f, factorisation, ⟨deg₁, deg₂, deg₃⟩, ⟨irr₁, irr₂, irr₃⟩, na₁₂, na₁₃, na₂₃⟩

/-- Question 1.9 of arXiv:2008.01222v1, answered yes. -/
theorem question_1_9 : ∃ f : ℚ[X], f.natDegree = 3 ∧ Irreducible f ∧
    ∃ g₁ g₂ g₃ : ℚ[X], f.comp f = g₁ * g₂ * g₃ ∧
      (g₁.natDegree = 3 ∧ g₂.natDegree = 3 ∧ g₃.natDegree = 3) ∧
      (Irreducible g₁ ∧ Irreducible g₂ ∧ Irreducible g₃) ∧
      (¬ Associated g₁ g₂ ∧ ¬ Associated g₁ g₃ ∧ ¬ Associated g₂ g₃) := by
  have hu : IsUnit (C (64/21609 : ℚ)) := isUnit_C.2 (by norm_num)
  have ha : Associated (C (64/21609) * q₁) q₁ := associated_unit_mul_left _ _ hu
  refine ⟨f, deg_f, irr_f, C (64/21609) * q₁, q₂, q₃, by rw [factorisation]; ring,
    ⟨?_, deg₂, deg₃⟩, ⟨(irreducible_isUnit_mul hu).2 irr₁, irr₂, irr₃⟩,
    fun h => na₁₂ (ha.symm.trans h), fun h => na₁₃ (ha.symm.trans h), na₂₃⟩
  rw [natDegree_C_mul (by norm_num), deg₁]

end CUBIT16

#print axioms CUBIT16.main
#print axioms CUBIT16.question_1_9
