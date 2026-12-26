/- Bridge E2, algebra. One polynomial in the coefficients of `q` detects whether a root is 0 or two
products of two roots coincide nontrivially (this contains double roots: `a·a = b·b`). -/
import Mathlib

open Polynomial

namespace B301Angle

/-- Products of two members coincide only trivially. -/
def PairDistinct {K : Type*} [Mul K] {m : ℕ} (f : Fin m → K) : Prop :=
  ∀ i j k l, f i * f j = f k * f l → s(i, j) = s(k, l)

lemma PairDistinct.injective {K : Type*} [Mul K] {m : ℕ} {f : Fin m → K} (h : PairDistinct f) :
    Function.Injective f := by
  intro i j hij
  have h1 := h i i j j (by rw [hij])
  rcases Sym2.eq_iff.1 h1 with h2 | h2 <;> exact h2.1

noncomputable def tiePoly (m : ℕ) : MvPolynomial (Fin m) ℝ :=
  (∏ i, MvPolynomial.X i) * ∏ q : (Fin m × Fin m) × (Fin m × Fin m),
    if s(q.1.1, q.1.2) = s(q.2.1, q.2.2) then 1 else
      MvPolynomial.X q.1.1 * MvPolynomial.X q.1.2 - MvPolynomial.X q.2.1 * MvPolynomial.X q.2.2

lemma tiePoly_symm (m : ℕ) : (tiePoly m).IsSymmetric := by
  intro e
  rw [tiePoly, map_mul, map_prod, map_prod]
  congr 1
  · simp only [MvPolynomial.rename_X]
    exact Equiv.prod_comp e fun i => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ)
  · refine Fintype.prod_equiv ((e.prodCongr e).prodCongr (e.prodCongr e)) _ _ fun q => ?_
    obtain ⟨⟨a, b⟩, c, d⟩ := q
    have h : s(e a, e b) = s(e c, e d) ↔ s(a, b) = s(c, d) := by
      simp only [Sym2.eq_iff, e.injective.eq_iff]
    change MvPolynomial.rename e (if s(a, b) = s(c, d) then 1 else
        MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d) =
      if s(e a, e b) = s(e c, e d) then 1 else MvPolynomial.X (e a) * MvPolynomial.X (e b) -
        MvPolynomial.X (e c) * MvPolynomial.X (e d)
    by_cases hq : s(a, b) = s(c, d)
    · rw [if_pos hq, if_pos (h.2 hq), map_one]
    · rw [if_neg hq, if_neg fun h' => hq (h.1 h')]
      simp only [map_sub, map_mul, MvPolynomial.rename_X]

lemma aeval_tiePoly {m : ℕ} (f : Fin m → ℂ) :
    MvPolynomial.aeval f (tiePoly m) ≠ 0 ↔ (∀ i, f i ≠ 0) ∧ PairDistinct f := by
  rw [tiePoly, map_mul, map_prod, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine and_congr ⟨fun h i => ?_, fun h i _ => ?_⟩ ⟨fun h i j k l hij => ?_, fun h q _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    rwa [MvPolynomial.aeval_X] at this
  · rw [MvPolynomial.aeval_X]
    exact h i
  · by_contra hne
    refine h ((i, j), (k, l)) (Finset.mem_univ _) ?_
    rw [if_neg hne]
    simp only [map_sub, map_mul, MvPolynomial.aeval_X]
    exact sub_eq_zero.2 hij
  · by_cases hq : s(q.1.1, q.1.2) = s(q.2.1, q.2.2)
    · rw [if_pos hq, map_one]
      exact one_ne_zero
    · rw [if_neg hq]
      simp only [map_sub, map_mul, MvPolynomial.aeval_X]
      exact fun h0 => hq (h _ _ _ _ (sub_eq_zero.1 h0))

lemma aeval_push {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) (g : σ → A) (p : MvPolynomial σ ℝ) :
    φ (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => φ (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- The fundamental theorem on symmetric polynomials, applied to `tiePoly`. -/
lemma exists_tieQ (m : ℕ) : ∃ Q : MvPolynomial (Fin m) ℝ, MvPolynomial.aeval
    (fun k : Fin m => MvPolynomial.esymm (Fin m) ℝ ((k : ℕ) + 1)) Q = tiePoly m := by
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_fin_surjective ℝ (le_refl m)
    ⟨tiePoly m, tiePoly_symm m⟩
  refine ⟨Q, ?_⟩
  rw [← MvPolynomial.esymmAlgHom_apply, hQ]

noncomputable def tieQ (m : ℕ) : MvPolynomial (Fin m) ℝ := (exists_tieQ m).choose

/-- The tie detector of a polynomial of formal degree `m`. -/
noncomputable def tieVal {A : Type*} [CommRing A] [Algebra ℝ A] (m : ℕ) (q : A[X]) : A :=
  q.coeff m * MvPolynomial.aeval
    (fun k : Fin m => q.coeff m ^ (k : ℕ) * q.coeff (m - ((k : ℕ) + 1))) (tieQ m)

lemma map_tieVal {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) (m : ℕ) (q : A[X]) :
    φ (tieVal m q) = tieVal m (q.map (φ : A →+* B)) := by
  rw [tieVal, map_mul, aeval_push, tieVal]
  simp only [coeff_map, map_mul, map_pow] <;>
  rfl

theorem tieVal_ne_zero_iff {m : ℕ} {L : ℂ} (hL : L ≠ 0) (l : Fin m → ℂ) :
    tieVal m (C L * ∏ i, (X - C (l i))) ≠ 0 ↔ (∀ i, l i ≠ 0) ∧ PairDistinct l := by
  have hp : (∏ i, (X - C (l i)) : ℂ[X]) = ∏ i, (X + C (-l i)) := by
    simp only [sub_eq_add_neg, C_neg]
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hco : ∀ j ≤ m, (∏ i, (X + C (-l i)) : ℂ[X]).coeff j =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - j), ∏ i ∈ t, -l i := by
    intro j hj
    have h := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin m)) (fun i => -l i)
      (k := j) (by rw [hcard]; exact hj)
    rw [hcard] at h
    exact h
  have htop : (∏ i, (X + C (-l i)) : ℂ[X]).coeff m = 1 := by
    rw [hco m le_rfl, Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.prod_empty]
  have key : ∀ k : Fin m, L ^ (k : ℕ) * (L * (∏ i, (X + C (-l i)) : ℂ[X]).coeff
      (m - ((k : ℕ) + 1))) = MvPolynomial.aeval (fun i => L * -l i)
        (MvPolynomial.esymm (Fin m) ℝ ((k : ℕ) + 1)) := by
    intro k
    have hk : m - (m - ((k : ℕ) + 1)) = (k : ℕ) + 1 := by have := k.isLt; omega
    rw [hco _ (Nat.sub_le _ _), hk, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      Finset.esymm_map_val, ← mul_assoc, ← pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 ht).2]
  have hval : tieVal m (C L * ∏ i, (X - C (l i))) =
      L * MvPolynomial.aeval (fun i => L * -l i) (tiePoly m) := by
    rw [tieVal, hp]
    simp only [coeff_C_mul, htop, mul_one]
    congr 1
    rw [← (exists_tieQ m).choose_spec, aeval_push]
    exact congrArg (fun g => MvPolynomial.aeval g (tieQ m)) (funext key)
  rw [hval, mul_ne_zero_iff, aeval_tiePoly]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun i hi => h1 i (by rw [hi, neg_zero, mul_zero]), fun i j k n h => h2 i j k n ?_⟩
    linear_combination L ^ 2 * h
  · rintro ⟨h1, h2⟩
    refine ⟨hL, fun i => mul_ne_zero hL (neg_ne_zero.2 (h1 i)), fun i j k n h => h2 i j k n ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero 2 hL) ?_
    linear_combination h

/-! Factorisations indexed by `Fin m`. -/

lemma exists_enum {m : ℕ} (s : Multiset ℂ) (h : Multiset.card s = m) :
    ∃ l : Fin m → ℂ, (Finset.univ : Finset (Fin m)).val.map l = s := by
  obtain ⟨t, rfl⟩ := Quot.exists_rep s
  have h' : t.length = m := h
  subst h'
  exact ⟨t.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

lemma factor_aux {m : ℕ} {q : ℂ[X]} (h0 : q ≠ 0) {l : Fin m → ℂ}
    (hl : (Finset.univ : Finset (Fin m)).val.map l = q.roots) :
    ∃ L ≠ 0, q = C L * ∏ i, (X - C (l i)) := by
  refine ⟨q.leadingCoeff, leadingCoeff_ne_zero.2 h0,
    (IsAlgClosed.splits q).eq_prod_roots.trans ?_⟩
  rw [← hl, Multiset.map_map]
  rfl

lemma exists_factor {m : ℕ} {q : ℂ[X]} (h0 : q ≠ 0) (hq : q.natDegree = m) :
    ∃ l : Fin m → ℂ, ∃ L ≠ 0, q = C L * ∏ i, (X - C (l i)) := by
  obtain ⟨l, hl⟩ := exists_enum q.roots
    ((IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans hq)
  exact ⟨l, factor_aux h0 hl⟩

lemma factor_of_roots {m : ℕ} {q : ℂ[X]} (h0 : q ≠ 0) (hd : q.natDegree ≤ m) {f : Fin m → ℂ}
    (hf : Function.Injective f) (hr : ∀ i, q.eval (f i) = 0) :
    ∃ L ≠ 0, q = C L * ∏ i, (X - C (f i)) := by
  refine factor_aux h0 (Multiset.eq_of_le_of_card_le ?_ ?_)
  · refine (Multiset.le_iff_subset (Multiset.Nodup.map hf Finset.univ.nodup)).2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact (mem_roots h0).2 (hr i)
  · rw [Multiset.card_map]
    refine (card_roots' q).trans (hd.trans (le_of_eq ?_))
    exact (Finset.card_univ.trans (Fintype.card_fin m)).symm

end B301Angle

#print axioms B301Angle.tieVal_ne_zero_iff
