import H2ALG.Defs

/-! # Facts on bilinear forms, and identities in `H_2(A,*)`, used for Lemma 3 -/

namespace H2ALG
universe u v w

section forms
variable {F : Type u} {V : Type w} [Field F] [AddCommGroup V] [Module F V]
  {f : LinearMap.BilinForm F V}

theorem exists_orth {k : ℕ} (s : Fin k → V) (hk : (k : Cardinal) < Module.rank F V) :
    ∃ x, x ≠ 0 ∧ ∀ i, f (s i) x = 0 := by
  by_contra hcon
  push Not at hcon
  let L : V →ₗ[F] (Fin k → F) := LinearMap.pi fun i => f (s i)
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨i, hi⟩ := hcon x hx0
    exact hi (congrFun hx i)
  have := LinearMap.lift_rank_le_of_injective L hL
  rw [rank_fin_fun, Cardinal.lift_natCast] at this
  have h2 : Cardinal.lift.{u} (Module.rank F V) ≤ Cardinal.lift.{u} (k : Cardinal.{w}) := by
    simpa using this
  exact absurd (Cardinal.lift_le.1 h2) (not_le.2 hk)

theorem exists_aniso [NeZero (2 : F)] (hs : ∀ x y, f x y = f y x)
    (nd : ∀ x, (∀ y, f x y = 0) → x = 0) {k : ℕ} (s : Fin k → V)
    (hk : (k : Cardinal) < Module.rank F V) (ho : ∀ i j, i ≠ j → f (s i) (s j) = 0)
    (ha : ∀ i, f (s i) (s i) ≠ 0) : ∃ n, (∀ i, f (s i) n = 0) ∧ f n n ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx0, hx⟩ := exists_orth (f := f) s hk
  refine hx0 (nd x fun y => ?_)
  set y' := y - ∑ i, (f (s i) y / f (s i) (s i)) • s i with hy'
  have h1 : ∀ i, f (s i) y' = 0 := by
    intro i
    rw [hy', map_sub, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ha i), sub_self]
    · intro j _ hj; rw [map_smul, ho i j hj.symm, smul_zero]
    · simp
  have h2 : f x y' = f x y := by
    rw [hy', map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i _; rw [map_smul, hs x (s i), hx, smul_zero]
  have h3 := hcon (x + y') fun i => by rw [map_add, hx, h1, add_zero]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcon x hx, hcon y' h1, hs y' x,
    zero_add, add_zero, ← two_mul] at h3
  rw [← h2]
  exact (mul_eq_zero.1 h3).resolve_left (NeZero.ne _)
end forms

namespace Herm
variable {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A] (σ : Involution F A)

/-- The hermitian matrix `[[p, b], [b^*, s]]`. -/
def mk (p s b : A) (hp : σ.toFun p = p) (hs : σ.toFun s = s) : Herm σ :=
  ⟨!![p, b; σ.toFun b, s], fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hp, hs, σ.invol]⟩

variable {σ}
theorem ext' {X Y : Herm σ} (h0 : X.val 0 0 = Y.val 0 0) (h1 : X.val 1 1 = Y.val 1 1)
    (h2 : X.val 0 1 = Y.val 0 1) : X = Y := val_injective (by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h2
  · change X.val 1 0 = Y.val 1 0
    rw [← X.herm, ← Y.herm, h2]
  · exact h1)

theorem mk_00 (p s b : A) (hp hs) : (mk σ p s b hp hs).val 0 0 = p := rfl
theorem mk_11 (p s b : A) (hp hs) : (mk σ p s b hp hs).val 1 1 = s := rfl
theorem mk_01 (p s b : A) (hp hs) : (mk σ p s b hp hs).val 0 1 = b := rfl
theorem mk_10 (p s b : A) (hp hs) : (mk σ p s b hp hs).val 1 0 = σ.toFun b := rfl
theorem mul_apply (X Y : Herm σ) (i j) : (X * Y).val i j =
    (2 : F)⁻¹ • (X.val i 0 * Y.val 0 j + X.val i 1 * Y.val 1 j
      + (Y.val i 0 * X.val 0 j + Y.val i 1 * X.val 1 j)) := by
  rw [val_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]

variable (σ)
theorem s1 : σ.toFun 1 = 1 := map_one' σ
/-- `1 ⊗ z` -/
def Z (z : A) (hz : σ.toFun z = z) : Herm σ := mk σ z z 0 hz hz
/-- `(e₂₂ - e₁₁) ⊗ z` -/
def U (z : A) (hz : σ.toFun z = z) : Herm σ := mk σ (-z) z 0 (by rw [map_neg, hz]) hz
/-- `h ⊗ z` -/
def H (z : A) (_ : σ.toFun z = z) : Herm σ := mk σ 0 0 z (map_zero _) (map_zero _)
/-- `k ⊗ n` -/
def K (n : A) (_ : σ.toFun n = -n) : Herm σ := mk σ 0 0 n (map_zero _) (map_zero _)
end Herm

/-- Reduce an identity in `Herm σ` to the entries. -/
macro "herm" : tactic => `(tactic|
  (apply Herm.ext' <;>
    simp only [Herm.mul_apply, Herm.val_one, Involution.map_mul, map_add, map_sub, map_smul, map_neg,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Herm.Z, Herm.U, Herm.H, Herm.K, Herm.mk_00, Herm.mk_01, Herm.mk_10, Herm.mk_11,
      Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
      map_zero, Herm.s1, *, zero_mul, mul_zero, add_zero, zero_add, smul_zero, neg_zero,
      mul_one, one_mul, sub_zero, zero_sub]))

section lemma3
variable {F : Type u} {A : Type v} {V : Type w} [Field F] [NeZero (2 : F)] [Ring A]
  [Algebra F A] {σ : Involution F A} [AddCommGroup V] [Module F V]
  {f : LinearMap.BilinForm F V}

open Herm

theorem half_two (a : A) : (2 : F)⁻¹ • (a + a) = a := by
  rw [← two_smul F a, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-! Identities in `H_2(A,*)`. -/
theorem U1_sq : U σ 1 (s1 σ) * U σ 1 (s1 σ) = 1 := by
  herm <;> simp only [neg_mul_neg, mul_one, half_two]
theorem H1_sq : H σ 1 (s1 σ) * H σ 1 (s1 σ) = 1 := by herm <;> simp only [half_two]
theorem U1_H1 : U σ 1 (s1 σ) * H σ 1 (s1 σ) = 0 := by
  herm <;> simp
theorem Z_U_U (z : A) (hz) : (Z σ z hz * U σ 1 (s1 σ)) * U σ 1 (s1 σ) = Z σ z hz := by
  herm <;> simp only [mul_neg, neg_mul, mul_one, one_mul, half_two, neg_neg, smul_neg,
    ← neg_add]
theorem Z_H_H (z : A) (hz) : (Z σ z hz * H σ 1 (s1 σ)) * H σ 1 (s1 σ) = Z σ z hz := by
  herm <;> simp only [half_two]
theorem U1_K (n : A) (hn) : U σ 1 (s1 σ) * K σ n hn = 0 := by
  herm <;> simp
theorem H1_K (n : A) (hn) : H σ 1 (s1 σ) * K σ n hn = 0 := by
  herm <;> simp

/-- `[n,m]` is skew for `n, m` skew. -/
theorem skew_comm {n m : A} (hn : σ.toFun n = -n) (hm : σ.toFun m = -m) :
    σ.toFun (n * m - m * n) = -(n * m - m * n) := by
  rw [map_sub, σ.map_mul, σ.map_mul, hn, hm]; noncomm_ring

theorem K_neg {n m : A} (hn : σ.toFun n = -n) (hm : σ.toFun m = -m) :
    K σ _ (skew_comm hn hm) = - K σ _ (skew_comm hm hn) := by
  herm <;> simp

/-- Equation (1) of the paper, inside `H_2(A,*)`. -/
theorem K_assoc {n m l : A} (hn : σ.toFun n = -n) (hm : σ.toFun m = -m)
    (hl : σ.toFun l = -l) :
    (4 : F) • ((K σ n hn * K σ m hm) * K σ l hl - K σ n hn * (K σ m hm * K σ l hl))
      = - K σ _ (skew_comm hm (skew_comm hn hl)) := by
  have h4 : (4 : F) * (2⁻¹ * 2⁻¹) = 1 := by
    have : (2 : F) ≠ 0 := NeZero.ne _
    field_simp; norm_num
  herm <;> simp only [smul_add, smul_sub, smul_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
    h4, mul_assoc, one_smul, mul_add, add_mul, mul_neg, neg_mul, mul_sub, sub_mul] <;> abel

/-- `[n,m].l + m.[n,l] = [n, m.l]`, inside `H_2(A,*)`. -/
theorem K_alt {n m l : A} (hn : σ.toFun n = -n) (hm : σ.toFun m = -m)
    (hl : σ.toFun l = -l) :
    K σ _ (skew_comm hn hm) * K σ l hl + K σ m hm * K σ _ (skew_comm hn hl)
      = (-2 : F) • (U σ 1 (s1 σ) *
          ((H σ 1 (s1 σ) * (K σ m hm * K σ l hl)) * K σ n hn)) := by
  herm <;> simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_assoc, mul_add, add_mul, mul_neg, neg_mul, mul_sub, sub_mul,
    neg_neg, one_mul, mul_one]
  all_goals
    have : (2 : F) ≠ 0 := NeZero.ne _
    match_scalars <;> field_simp <;> ring

/-- Every element of `H_2(A,*)` in terms of even and odd parts. -/
theorem decomp (X : Herm σ) : ∃ z₁ z₂ z₃ n h₁ h₂ h₃ hn,
    X = Z σ z₁ h₁ + U σ 1 (s1 σ) * Z σ z₂ h₂ + H σ 1 (s1 σ) * Z σ z₃ h₃ + K σ n hn := by
  have hp := X.herm 0 0
  have hs := X.herm 1 1
  have hb := X.herm 1 0
  refine ⟨(2⁻¹ : F) • (X.val 0 0 + X.val 1 1), (2⁻¹ : F) • (X.val 1 1 - X.val 0 0),
    (2⁻¹ : F) • (X.val 0 1 + X.val 1 0), (2⁻¹ : F) • (X.val 0 1 - X.val 1 0),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_add, hp, hs]
  · rw [map_smul, map_sub, hp, hs]
  · rw [map_smul, map_add, hb, X.herm, add_comm]
  · rw [map_smul, map_sub, hb, X.herm, ← smul_neg, neg_sub]
  · have h2 : (2⁻¹ : F) + 2⁻¹ = 1 := by
      have : (2 : F) ≠ 0 := NeZero.ne _
      field_simp; norm_num
    have h3 : ∀ a : A, a = (2⁻¹ + 2⁻¹ : F) • a := fun a => by rw [h2, one_smul]
    apply Herm.ext' <;>
    simp only [Herm.mul_apply, map_add, Matrix.add_apply, Z, U, H, K, mk_00, mk_01, mk_10,
      mk_11, map_zero, zero_mul, mul_zero, add_zero, zero_add, smul_zero, mul_one, one_mul,
      mul_neg, neg_mul, half_two, ← neg_add, smul_neg, s1]
    · conv_lhs => rw [h3 (X.val 0 0)]
      module
    · conv_lhs => rw [h3 (X.val 1 1)]
      module
    · conv_lhs => rw [h3 (X.val 0 1)]
      module

end lemma3
end H2ALG
