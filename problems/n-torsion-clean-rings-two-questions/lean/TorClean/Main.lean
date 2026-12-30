import TorClean.Exponent
import TorClean.Matrix

/-! # Question 3: an n-torsion clean ring whose unit group has infinite exponent -/

namespace TorClean

open Polynomial Module DirectSum

section

variable (F : Type*) [Field F] [Fintype F]

/-- Splitting passes through a linear equivalence. -/
theorem splits_conj {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {N : ℕ} (e : V ≃ₗ[F] W) {T : Module.End F V} {T' : Module.End F W}
    (h : ∀ x, T' (e x) = e (T x)) (hT : Splits N T) : Splits N T' := by
  have : e.conjRingEquiv T = T' := LinearMap.ext fun y => by
    rw [LinearEquiv.conjRingEquiv_apply_apply, ← h, e.apply_symm_apply]
  rw [← this]
  exact hT.map e.conjRingEquiv.toRingHom

/-- Multiplication by `X` on `F[X] ⧸ (g)`, `g ≠ 0`, splits. -/
theorem splits_quotient {g : F[X]} (hg : g ≠ 0) {V : Type*} [AddCommGroup V] [Module F V]
    [Module F[X] V] [IsScalarTower F F[X] V] (e : V ≃ₗ[F[X]] F[X] ⧸ F[X] ∙ g)
    (T : Module.End F V) (hT : ∀ x, T x = (X : F[X]) • x) : Splits (bigN F) T := by
  set f := g * C g.leadingCoeff⁻¹ with hf
  have hmonic : f.Monic := monic_mul_leadingCoeff_inv hg
  have hspan : F[X] ∙ g = Ideal.span {f} := by
    refine (Ideal.span_singleton_eq_span_singleton.2 ?_).symm
    exact associated_mul_unit_left g _
      (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg))))
  let e' : V ≃ₗ[F[X]] F[X] ⧸ Ideal.span {f} := e.trans (Submodule.quotEquivOfEq _ _ hspan)
  let e'' : V ≃ₗ[F] AdjoinRoot f := e'.restrictScalars F
  have hX : ∀ v, e'' ((X : F[X]) • v) = AdjoinRoot.root f * e'' v := by
    intro v
    obtain ⟨g', hg'⟩ := Ideal.Quotient.mk_surjective (e' v)
    have h1 : e'' v = AdjoinRoot.mk f g' := hg'.symm
    have h2 : e'' ((X : F[X]) • v) = AdjoinRoot.mk f (X * g') := by
      change e' ((X : F[X]) • v) = Ideal.Quotient.mk _ (X * g')
      rw [map_smul, ← hg']
      rfl
    rw [h1, h2, map_mul, AdjoinRoot.mk_X]
  refine splits_conj F e''.symm ?_ (splits_mul_root hmonic)
  intro y
  apply e''.injective
  rw [e''.apply_symm_apply, hT, hX, e''.apply_symm_apply, LinearMap.mulLeft_apply]

/-- **Proposition 5.** Every endomorphism of a finite-dimensional space over a finite field
is an idempotent plus an element of order dividing `N`. -/
theorem splits_end {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : Module.End F V) : Splits (bigN F) T := by
  classical
  have htor : Module.IsTorsion F[X] (AEval' T) := by
    intro x
    obtain ⟨v, rfl⟩ := (AEval'.of T).surjective x
    have hint : IsIntegral F T := IsIntegral.of_finite F T
    refine ⟨⟨minpoly F T, mem_nonZeroDivisors_of_ne_zero (minpoly.ne_zero hint)⟩, ?_⟩
    change minpoly F T • Module.AEval.of F V T v = 0
    rw [← Module.AEval.of_aeval_smul, minpoly.aeval, zero_smul, map_zero]
  obtain ⟨ι, hι, p, hp, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let Q : ι → Type _ := fun i => F[X] ⧸ F[X] ∙ p i ^ k i
  let e' : AEval' T ≃ₗ[F[X]] ∀ i, Q i := e.trans (linearEquivFunOnFintype F[X] ι Q)
  have hQ : ∀ i, Splits (bigN F)
      (LinearMap.lsmul F[X] (Q i) X |>.restrictScalars F) := fun i =>
    splits_quotient F (pow_ne_zero _ (hp i).ne_zero) (LinearEquiv.refl _ _) _ (fun _ => rfl)
  choose E U hE hU hT using hQ
  have hpi : Splits (bigN F) (LinearMap.pi fun i => (E i + U i) ∘ₗ LinearMap.proj i) := by
    refine ⟨LinearMap.pi fun i => E i ∘ₗ LinearMap.proj i,
      LinearMap.pi fun i => U i ∘ₗ LinearMap.proj i, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun x => funext fun i => ?_
      exact LinearMap.congr_fun (hE i) (x i)
    · have hpow : ∀ m : ℕ, ∀ x : ∀ i, Q i, ∀ i,
          ((LinearMap.pi fun i => U i ∘ₗ LinearMap.proj i : Module.End F (∀ i, Q i)) ^ m) x i
            = (U i ^ m) (x i) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          intro x i
          rw [pow_succ, pow_succ, Module.End.mul_apply, ih]
          rfl
      refine LinearMap.ext fun x => funext fun i => ?_
      rw [hpow, hU]; rfl
    · rfl
  refine splits_conj F (((AEval'.of T).trans (e'.restrictScalars F)).symm) ?_ hpi
  intro y
  apply ((AEval'.of T).trans (e'.restrictScalars F)).injective
  rw [LinearEquiv.apply_symm_apply]
  change e' (AEval'.of T (T (((AEval'.of T).trans (e'.restrictScalars F)).symm y))) = _
  rw [← AEval'.X_smul_of, map_smul]
  have : e' (AEval'.of T (((AEval'.of T).trans (e'.restrictScalars F)).symm y)) = y :=
    ((AEval'.of T).trans (e'.restrictScalars F)).apply_symm_apply y
  rw [this]
  funext i
  exact LinearMap.congr_fun (hT i) (y i)

/-- Proposition 5 for matrices. -/
theorem splits_matrix {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m F) :
    Splits (bigN F) A := by
  have := (splits_end F (Matrix.toLinAlgEquiv' A)).map
    (Matrix.toLinAlgEquiv' (R := F) (n := m)).symm.toRingEquiv.toRingHom
  simpa using this

end

/-! ## The product ring -/

/-- `R = ∏_{k ≥ 1} M_k(F)`; index `k` here is the matrix ring of size `k + 1`. -/
abbrev ProdRing (F : Type*) [Field F] := ∀ k : ℕ, Matrix (Fin (k + 1)) (Fin (k + 1)) F

section

variable (F : Type*) [Field F]

/-- The nilpotent Jordan block. -/
def jordan (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

theorem jordan_pow (k d : ℕ) (i j : Fin (k + 1)) :
    (jordan F k ^ d) i j = if i.val + d = j.val then 1 else 0 := by
  induction d generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hj : ∀ a b : Fin (k + 1), jordan F k a b = if a.val + 1 = b.val then 1 else 0 :=
      fun _ _ => rfl
    simp only [ih, hj, ite_mul, one_mul, zero_mul]
    by_cases h : i.val + d < k + 1
    · rw [Finset.sum_eq_single ⟨i.val + d, h⟩]
      · simp [add_assoc]
      · intro x _ hx
        rw [if_neg]
        exact fun h' => hx (Fin.ext h'.symm)
      · simp
    · rw [Finset.sum_eq_zero, if_neg]
      · have := j.2; omega
      · intro x _
        rw [if_neg]
        have := x.2; omega

theorem jordan_nilpotent (k : ℕ) : jordan F k ^ (k + 1) = 0 := by
  ext i j
  rw [jordan_pow, if_neg (by have := j.2; omega), Matrix.zero_apply]

/-- The order of `1 + Z_k` is larger than `k`. -/
theorem lt_of_one_add_jordan_pow {k m : ℕ} (hm : 0 < m) (h : (1 + jordan F k) ^ m = 1) :
    k < m := by
  by_contra hk
  have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨m, by omega⟩
  rw [add_comm (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F), (Commute.one_right (jordan F k)).add_pow, Matrix.sum_apply,
    Finset.sum_eq_single m] at h01
  · simp [jordan_pow, Matrix.one_apply, Fin.ext_iff, hm.ne] at h01
  · intro d hd hdm
    have : d < m := by rw [Finset.mem_range] at hd; omega
    rw [one_pow, mul_one, ← (Nat.cast_commute _ _).eq, ← nsmul_eq_mul, Matrix.smul_apply,
      jordan_pow, if_neg (by simpa using hdm), smul_zero]
  · simp

/-- The unit `(1 + Z_k)` of one matrix ring. -/
noncomputable def jUnit (k : ℕ) : (Matrix (Fin (k + 1)) (Fin (k + 1)) F)ˣ :=
  (IsNilpotent.isUnit_one_add (r := jordan F k) ⟨k + 1, jordan_nilpotent F k⟩).unit

theorem jUnit_val (k : ℕ) : (jUnit F k : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    = 1 + jordan F k := rfl

variable [Fintype F]

theorem cleanWith_prod : CleanWith (ProdRing F) (bigN F) := by
  intro r
  choose E U hE hU hr using fun k => splits_matrix F (r k)
  exact ⟨E, U, funext hE, funext hU, funext hr⟩

/-- `U(∏ M_k(F))` has an element of infinite order. -/
theorem exists_unit_infinite_order : ∃ u : (ProdRing F)ˣ, orderOf u = 0 := by
  refine ⟨MulEquiv.piUnits.symm (jUnit F), ?_⟩
  rw [orderOf_eq_zero_iff']
  intro m hm h
  have hk := congrArg (fun u : (ProdRing F)ˣ => (u : ProdRing F) m) h
  simp only [Units.val_pow_eq_pow_val, Units.val_one, Pi.pow_apply, Pi.one_apply] at hk
  exact lt_irrefl m (lt_of_one_add_jordan_pow F hm hk)

/-- **Theorem B.** `∏_{k≥1} M_k(F)` is `n`-torsion clean for some `n ≤ (q-1) p^t`,
and has a unit of infinite order. -/
theorem prodRing_torsionClean :
    ∃ n, IsTorsionClean (ProdRing F) n ∧ n ≤ bigN F ∧ (∃ u : (ProdRing F)ˣ, orderOf u = 0) ∧
      Monoid.exponent (ProdRing F)ˣ = 0 := by
  classical
  have hex : ∃ m, 0 < m ∧ CleanWith (ProdRing F) m := ⟨_, bigN_pos F, cleanWith_prod F⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩,
    Nat.find_min' hex ⟨bigN_pos F, cleanWith_prod F⟩, exists_unit_infinite_order F, ?_⟩
  obtain ⟨u, hu⟩ := exists_unit_infinite_order F
  exact Monoid.exponent_eq_zero_of_order_zero hu

/-! ## Corollary 6: a torsion unit group of infinite exponent -/

/-- Sequences that are eventually a constant scalar. -/
def tailRing : Subring (ProdRing F) where
  carrier := {a | ∃ c : F, ∃ k0 : ℕ, ∀ k, k0 ≤ k → a k = algebraMap F _ c}
  one_mem' := ⟨1, 0, fun k _ => by simp⟩
  zero_mem' := ⟨0, 0, fun k _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨c, k0, h⟩ ⟨c', k1, h'⟩
    refine ⟨c * c', max k0 k1, fun k hk => ?_⟩
    rw [Pi.mul_apply, h k (le_trans (le_max_left _ _) hk),
      h' k (le_trans (le_max_right _ _) hk), map_mul]
  add_mem' := by
    rintro a b ⟨c, k0, h⟩ ⟨c', k1, h'⟩
    refine ⟨c + c', max k0 k1, fun k hk => ?_⟩
    rw [Pi.add_apply, h k (le_trans (le_max_left _ _) hk),
      h' k (le_trans (le_max_right _ _) hk), map_add]
  neg_mem' := by
    rintro a ⟨c, k0, h⟩
    exact ⟨-c, k0, fun k hk => by rw [Pi.neg_apply, h k hk, map_neg]⟩

theorem cleanWith_tail : CleanWith (tailRing F) (bigN F) := by
  classical
  rintro ⟨r, c, k0, hr⟩
  have hN : ∀ a : F, a ≠ 0 → a ^ bigN F = 1 := fun a ha => by
    rw [bigN, pow_mul, FiniteField.pow_card_sub_one_eq_one a ha, one_pow]
  obtain ⟨e, v, he, hv, hc⟩ : Splits (bigN F) c := by
    by_cases h : c = 0
    · exact ⟨1, -1, one_mul _, hN _ (neg_ne_zero.2 one_ne_zero), by rw [h, add_neg_cancel]⟩
    · exact ⟨0, c, zero_mul _, hN _ h, (zero_add _).symm⟩
  choose E U hE hU hsum using fun k => splits_matrix F (r k)
  let E' : ProdRing F := fun k => if k0 ≤ k then algebraMap F _ e else E k
  let U' : ProdRing F := fun k => if k0 ≤ k then algebraMap F _ v else U k
  refine ⟨⟨E', e, k0, fun k hk => if_pos hk⟩, ⟨U', v, k0, fun k hk => if_pos hk⟩, ?_, ?_, ?_⟩
  · refine Subtype.ext (funext fun k => ?_)
    change E' k * E' k = E' k
    simp only [E']
    split
    · rw [← map_mul, he]
    · exact hE k
  · refine Subtype.ext (funext fun k => ?_)
    change U' k ^ bigN F = 1
    simp only [U']
    split
    · rw [← map_pow, hv, map_one]
    · exact hU k
  · refine Subtype.ext (funext fun k => ?_)
    change r k = E' k + U' k
    simp only [E', U']
    split
    next h => rw [hr k h, hc, map_add]
    next => exact hsum k

/-- Every unit of the subring has finite order. -/
theorem isOfFinOrder_tail (u : (tailRing F)ˣ) : IsOfFinOrder u := by
  classical
  obtain ⟨c, k0, h⟩ := (u : tailRing F).2
  have hu : ∀ k, IsUnit ((u : tailRing F).1 k) := fun k =>
    (u.isUnit.map ((Pi.evalRingHom _ k).comp (tailRing F).subtype))
  have hfin : ∀ k, ∃ m, 0 < m ∧ (u : tailRing F).1 k ^ m = 1 := by
    intro k
    obtain ⟨w, hw⟩ := hu k
    refine ⟨orderOf w, orderOf_pos w, ?_⟩
    rw [← hw, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  choose m hm hpow using hfin
  set M := ∏ k ∈ Finset.range (k0 + 1), m k with hM
  have hMpos : 0 < M := Finset.prod_pos fun k _ => hm k
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨M, hMpos, ?_⟩
  have key : ∀ k, k ≤ k0 → (u : tailRing F).1 k ^ M = 1 := by
    intro k hk
    obtain ⟨d, hd⟩ : m k ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    rw [hd, pow_mul, hpow, one_pow]
  refine Units.ext (Subtype.ext (funext fun k => ?_))
  change (u : tailRing F).1 k ^ M = 1
  by_cases hk : k ≤ k0
  · exact key k hk
  · -- beyond `k0` the entry is the same scalar as in place `k0`
    have h0 := key k0 le_rfl
    rw [h k0 le_rfl, ← map_pow] at h0
    have hc : c ^ M = 1 :=
      (algebraMap F (Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) F)).injective (by rw [h0, map_one])
    rw [h k (by omega), ← map_pow, hc, map_one]

/-- The unit orders in the subring are unbounded. -/
theorem exponent_tail : Monoid.exponent (tailRing F)ˣ = 0 := by
  classical
  by_contra h
  set m := Monoid.exponent (tailRing F)ˣ with hm
  have hmpos : 0 < m := Nat.pos_of_ne_zero h
  let a : ∀ k, (Matrix (Fin (k + 1)) (Fin (k + 1)) F)ˣ := Pi.mulSingle m (jUnit F m)
  have hmem : ∀ b : ∀ k, (Matrix (Fin (k + 1)) (Fin (k + 1)) F)ˣ, (∀ k, m < k → b k = 1) →
      (fun k => (b k : Matrix (Fin (k + 1)) (Fin (k + 1)) F)) ∈ tailRing F := by
    intro b hb
    exact ⟨1, m + 1, fun k hk => by simp [hb k (by omega)]⟩
  have ha : ∀ k, m < k → a k = 1 := fun k hk => Pi.mulSingle_eq_of_ne hk.ne' _
  have ha' : ∀ k, m < k → (a k)⁻¹ = 1 := fun k hk => by rw [ha k hk, inv_one]
  let u : (tailRing F)ˣ :=
    { val := ⟨_, hmem a ha⟩
      inv := ⟨_, hmem (fun k => (a k)⁻¹) ha'⟩
      val_inv := Subtype.ext (funext fun k => (a k).mul_inv)
      inv_val := Subtype.ext (funext fun k => (a k).inv_mul) }
  have h1 := congrArg (fun w : (tailRing F)ˣ => (w : tailRing F).1 m)
    (Monoid.pow_exponent_eq_one u)
  change (a m : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ^ m = 1 at h1
  rw [show a m = jUnit F m from Pi.mulSingle_eq_same _ _, jUnit_val] at h1
  exact lt_irrefl m (lt_of_one_add_jordan_pow F hmpos h1)

/-- **Corollary 6.** -/
theorem tailRing_torsionClean :
    ∃ n, IsTorsionClean (tailRing F) n ∧ n ≤ bigN F ∧ (∀ u : (tailRing F)ˣ, IsOfFinOrder u) ∧
      Monoid.exponent (tailRing F)ˣ = 0 := by
  classical
  have hex : ∃ m, 0 < m ∧ CleanWith (tailRing F) m := ⟨_, bigN_pos F, cleanWith_tail F⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩,
    Nat.find_min' hex ⟨bigN_pos F, cleanWith_tail F⟩, isOfFinOrder_tail F, exponent_tail F⟩

/-- Neither ring is strongly `m`-torsion clean for any `m`. -/
theorem not_strongly_prod_tail (m : ℕ) :
    ¬ IsStronglyTorsionClean (ProdRing F) m ∧ ¬ IsStronglyTorsionClean (tailRing F) m := by
  constructor
  · intro h
    obtain ⟨n, -, -, -, h0⟩ := prodRing_torsionClean F
    have := exponent_units_of_isStronglyTorsionClean h
    exact h.1.1.ne' (this.symm.trans h0)
  · intro h
    have := exponent_units_of_isStronglyTorsionClean h
    exact h.1.1.ne' (this.symm.trans (exponent_tail F))

end

/-! ## The two questions -/

/-- **Question 2: yes.** -/
theorem question_two (R : Type*) [Ring R] (n : ℕ) (h : IsStronglyTorsionClean R n) :
    Monoid.exponent Rˣ = n :=
  exponent_units_of_isStronglyTorsionClean h

/-- **Question 3: no.** -/
theorem question_three :
    ¬ ∀ (R : Type) [Ring R] (n : ℕ), IsTorsionClean R n → Monoid.exponent Rˣ ≠ 0 := by
  intro h
  obtain ⟨n, hn, -, -, h0⟩ := prodRing_torsionClean (ZMod 2)
  exact h (ProdRing (ZMod 2)) n hn h0

/-! ## Non-vacuity -/

/-- The field with two elements is strongly 1-torsion clean, so the hypothesis of
Question 2 is satisfiable. -/
theorem zmod_two_strongly : IsStronglyTorsionClean (ZMod 2) 1 := by
  refine ⟨⟨one_pos, fun r => ?_⟩, fun m hm => hm.1⟩
  have key : ∀ r : ZMod 2, ∃ e v : ZMod 2, e * e = e ∧ v ^ 1 = 1 ∧ r = e + v := by decide
  obtain ⟨e, v, he, hv, hr⟩ := key r
  exact ⟨e, v, he, hv, Commute.all _ _, hr⟩

/-- `ZMod 3` is strongly 2-torsion clean, an even case. -/
theorem zmod_three_strongly : IsStronglyTorsionClean (ZMod 3) 2 := by
  refine ⟨⟨two_pos, fun r => ?_⟩, fun m hm => ?_⟩
  · have key : ∀ r : ZMod 3, ∃ e v : ZMod 3, e * e = e ∧ v ^ 2 = 1 ∧ r = e + v := by decide
    obtain ⟨e, v, he, hv, hr⟩ := key r
    exact ⟨e, v, he, hv, Commute.all _ _, hr⟩
  · have h1 : ¬ StronglyCleanWith (ZMod 3) 1 := by
      intro h
      obtain ⟨e, v, he, hv, -, hr⟩ := h 0
      have key : ∀ e v : ZMod 3, e * e = e → v ^ 1 = 1 → 0 ≠ e + v := by decide
      exact key e v he hv hr
    rcases hm with ⟨h0, hm⟩
    by_contra hlt
    obtain rfl : m = 1 := by omega
    exact h1 hm

end TorClean
