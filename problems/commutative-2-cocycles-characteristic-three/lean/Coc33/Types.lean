/-
The Cartan matrices of types A, B, C, D, E, F, G are finite-type and indecomposable, so each has an
irreducible root system. AI-written. Apache 2.0.
-/
import Mathlib

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Coc33

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positivity criterion: a symmetrisable matrix with nonpositive off-diagonal entries and a
positive vector `u` with `M u > 0` is of finite type. -/
lemma isFiniteCartan_of {A : Matrix n n ℤ} (d u : n → ℤ) (h2 : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hd : ∀ i, 0 < d i)
    (hs : ∀ i j, d i * A i j = d j * A j i) (hu : ∀ i, 0 < u i)
    (hAu : ∀ i, 0 < ∑ j, A i j * u j) : A.IsFiniteCartan where
  diag := h2
  offDiag_nonpos := hoff
  zero_comm i j := by
    have h := hs i j
    constructor <;> intro h0 <;> rw [h0, mul_zero] at h
    · exact (mul_eq_zero.mp h.symm).resolve_left (hd j).ne'
    · exact (mul_eq_zero.mp h).resolve_left (hd i).ne'
  exists_posDef := by
    refine ⟨d, hd, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
    · ext i j
      simp only [conjTranspose_apply, diagonal_mul, star_trivial]
      exact hs j i
    · have key : (0 : ℚ) < ∑ i, ∑ j, (x i : ℚ) * (d i * A i j) * x j := by
        let y : n → ℚ := fun i => x i / u i
        have hu' : ∀ i, (0 : ℚ) < u i := fun i => by exact_mod_cast hu i
        have hd' : ∀ i, (0 : ℚ) < d i := fun i => by exact_mod_cast hd i
        have hy : ∀ i, (x i : ℚ) = u i * y i := fun i => by
          simp only [y]; field_simp [(hu' i).ne']
        have hs' : ∀ i j, (d i * A i j : ℚ) = d j * A j i := fun i j => by exact_mod_cast hs i j
        have e1 : ∑ i, ∑ j, (d i * A i j : ℚ) * u i * u j * y j ^ 2 =
            ∑ i, ∑ j, (d i * A i j : ℚ) * u i * u j * y i ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hs' j i]; ring
        have e2 : ∑ i, ∑ j, (x i : ℚ) * (d i * A i j) * x j =
            ∑ i, d i * u i * y i ^ 2 * ∑ j, (A i j : ℚ) * u j +
              (1 / 2) * ∑ i, ∑ j, -((d i * A i j : ℚ) * u i * u j * (y i - y j) ^ 2) := by
          have e3 : ∑ i, ∑ j, -((d i * A i j : ℚ) * u i * u j * (y i - y j) ^ 2) =
              2 * ∑ i, ∑ j, (x i : ℚ) * (d i * A i j) * x j -
              ∑ i, ∑ j, (d i * A i j : ℚ) * u i * u j * y i ^ 2 -
              ∑ i, ∑ j, (d i * A i j : ℚ) * u i * u j * y j ^ 2 := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hy i, hy j]; ring
          have e4 : ∑ i, d i * u i * y i ^ 2 * ∑ j, (A i j : ℚ) * u j =
              ∑ i, ∑ j, (d i * A i j : ℚ) * u i * u j * y i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e3, e1, e4]; ring
        rw [e2]
        have hAu' : ∀ i, (0 : ℚ) < ∑ j, (A i j : ℚ) * u j := fun i => by exact_mod_cast hAu i
        refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => ?_))
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          have hyi : y i ≠ 0 := div_ne_zero (by exact_mod_cast hi) (hu' i).ne'
          refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · have := hAu' j; have := hu' j; have := hd' j; positivity
          · have := hAu' i; have := hu' i; have := hd' i; positivity
        · rcases eq_or_ne i j with rfl | hij
          · simp
          · have h0 : (A i j : ℚ) ≤ 0 := by exact_mod_cast hoff i j hij
            have h1 : (0 : ℚ) ≤ d i * u i * u j * (y i - y j) ^ 2 := by
              have := hu' i; have := hu' j; have := hd' i; positivity
            nlinarith
      have h3 : star x ⬝ᵥ ((diagonal d * A) *ᵥ x) = ∑ i, ∑ j, x i * (d i * A i j) * x j := by
        simp only [dotProduct, mulVec, diagonal_mul, Pi.star_apply, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h3]
      exact_mod_cast key

/-- A connectedness criterion. -/
lemma isIndecomposable_of {A : Matrix n n ℤ} (hz : ∀ i j, A i j = 0 ↔ A j i = 0) (r : n)
    (ρ : n → ℕ) (h : ∀ i, i = r ∨ ∃ j, ρ j < ρ i ∧ A i j ≠ 0) : A.IsIndecomposable := by
  rw [Matrix.isIndecomposable_iff_blockTriangular_const (α := ℕ)]
  intro b hb
  refine ⟨b r, funext fun i => ?_⟩
  have adj : ∀ i j, A i j ≠ 0 → b i = b j := by
    intro i j hij
    rcases lt_trichotomy (b i) (b j) with h | h | h
    · exact absurd ((hz i j).mpr (hb h)) hij
    · exact h
    · exact absurd (hb h) hij
  induction hk : ρ i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rcases h i with rfl | ⟨j, hj, hij⟩
    · rfl
    · rw [adj i j hij]
      exact ih (ρ j) (hk ▸ hj) j rfl

lemma sum_val {m : ℕ} (k : ℕ) (f : ℕ → ℤ) :
    ∑ j : Fin m, (if j.val = k then f j.val else 0) = if k < m then f k else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k, h⟩ : Fin m)]
    · simp
    · intro j _ hj
      rw [ite_eq_right]; intro h'; exact hj (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by have := j.2; lia)

lemma sum_val' {m : ℕ} (k : ℕ) (hk : k ≤ m) (f : ℕ → ℤ) :
    ∑ j : Fin m, (if j.val + 1 = k then f j.val else 0) = if 0 < k then f (k - 1) else 0 := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_right_cancel_iff, sum_val]
    simp [Nat.lt_of_succ_le hk]

open CartanMatrix

/-- Case splits closed by linear arithmetic. -/
macro "spl" : tactic => `(tactic| (split_ifs <;>
  first | lia | (exfalso; lia) | ring | norm_num))

/-- Final numerical inequalities. -/
macro "fin" : tactic => `(tactic| first | lia | (exfalso; lia) | (push_cast; ring_nf; norm_num; done) |
  (push_cast; nlinarith))

theorem finite_A (m : ℕ) : (A m).IsFiniteCartan := by
  refine isFiniteCartan_of (fun _ => 1) (fun i => ((i : ℕ) + 1 : ℤ) * (m - (i : ℕ))) (by simp [A])
    (A_apply_le_zero_of_ne m) (by simp) (fun i j => ?_) (fun i => ?_) (fun i => ?_)
  · rw [← (A_isSymm m).apply i j]
  · have := i.2
    have h : (0 : ℤ) < m - (i : ℕ) := by lia
    positivity
  · let u : ℕ → ℤ := fun k => ((k : ℤ) + 1) * (m - k)
    have h1 : ∀ j : Fin m, A m i j * (((j : ℕ) + 1 : ℤ) * (m - (j : ℕ))) =
        2 * (if j.val = i.val then u j.val else 0) - (if j.val = i.val + 1 then u j.val else 0) -
          (if j.val + 1 = i.val then u j.val else 0) := by
      intro j
      simp only [A, of_apply, Fin.ext_iff, u]
      spl
    have hi := i.2
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_val, sum_val, sum_val' _ hi.le]
    generalize i.val = k at hi
    obtain ⟨t, rfl⟩ : ∃ t, m = k + 1 + t := ⟨m - (k + 1), by lia⟩
    clear h1
    simp only [u]
    rcases k with _ | k <;> rcases t with _ | t <;> simp <;> fin

theorem finite_B (m : ℕ) : (B m).IsFiniteCartan := by
  let u : ℕ → ℤ := fun k => if k + 1 = m then (m : ℤ) ^ 2 else 2 * (k + 1) * (2 * m - (k + 1))
  refine isFiniteCartan_of (fun i => if (i : ℕ) + 1 = m then 2 else 1) (fun i => u i)
    (by simp [B]) (B_off_diag_nonpos m) (fun i => by split_ifs <;> norm_num) (fun i j => ?_)
    (fun i => ?_) (fun i => ?_)
  · have := i.2; have := j.2
    simp only [B, of_apply, Fin.ext_iff]
    spl
  · have := i.2
    simp only [u]
    split_ifs
    · have : (0 : ℤ) < m := by lia
      positivity
    · have : (0 : ℤ) < 2 * m - ((i : ℕ) + 1) := by lia
      positivity
  · have h1 : ∀ j : Fin m, B m i j * u j =
        2 * (if j.val = i.val then u j.val else 0) -
          (if i.val + 2 = m then 2 else 1) * (if j.val = i.val + 1 then u j.val else 0) -
          (if j.val + 1 = i.val then u j.val else 0) := by
      intro j
      have := i.2; have := j.2
      simp only [B, of_apply, Fin.ext_iff]
      spl
    have hi := i.2
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_val, sum_val, sum_val' _ hi.le]
    generalize i.val = k at hi
    obtain ⟨t, rfl⟩ : ∃ t, m = k + 1 + t := ⟨m - (k + 1), by lia⟩
    simp only [u]
    clear h1
    rcases k with _ | k <;> rcases t with _ | _ | t <;> simp <;> (try split_ifs) <;> fin

theorem finite_C (m : ℕ) : (C m).IsFiniteCartan := by
  rw [← B_transpose]; exact (finite_B m).transpose

theorem finite_D (m : ℕ) (hm : 3 ≤ m) : (D m).IsFiniteCartan := by
  obtain ⟨u, hu1, hu2⟩ : ∃ u : ℕ → ℤ, (∀ l, m ≤ l + 2 → u l = (m : ℤ) * (m - 1)) ∧
      ∀ l, l + 2 < m → u l = 2 * ((l : ℤ) + 1) * (2 * m - (l + 2)) :=
    ⟨fun l => if m ≤ l + 2 then (m : ℤ) * (m - 1) else 2 * (l + 1) * (2 * m - (l + 2)),
      fun l h => by simp [h], fun l h => by simp [Nat.not_le.mpr h]⟩
  refine isFiniteCartan_of (fun _ => 1) (fun i => u i) (by simp [D]) (D_off_diag_nonpos m)
    (by simp) (fun i j => ?_) (fun i => ?_) (fun i => ?_)
  · rw [← (D_isSymm m).apply i j]
  · have := i.2
    rcases Nat.lt_or_ge (i + 2) m with h | h
    · rw [hu2 _ h]
      have : (0 : ℤ) < 2 * m - ((i : ℕ) + 2) := by lia
      positivity
    · rw [hu1 _ h]
      have h1 : (0 : ℤ) < m := by lia
      have h2 : (0 : ℤ) < m - 1 := by lia
      positivity
  · have h1 : ∀ j : Fin m, D m i j * u j =
        2 * (if j.val = i.val then u j.val else 0) -
          (if i.val + 2 < m then 1 else 0) * (if j.val = i.val + 1 then u j.val else 0) -
          (if i.val + 1 < m then 1 else 0) * (if j.val + 1 = i.val then u j.val else 0) -
          (if i.val + 3 = m then 1 else 0) * (if j.val = m - 1 then u j.val else 0) -
          (if i.val + 1 = m then 1 else 0) * (if j.val = m - 3 then u j.val else 0) := by
      intro j
      generalize u j.val = w
      have hi := i.2
      have hj := j.2
      rcases eq_or_ne i j with rfl | hne
      · rw [D_diag]
        generalize i.val = a at *
        clear hu1 hu2
        repeat' (first | (exfalso; lia) | split)
        all_goals ring
      · have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rw [D, of_apply, ite_eq_right hne, ite_eq_right (by lia)]
        generalize i.val = a at *
        generalize j.val = c at *
        clear hu1 hu2 hne
        repeat' (first | (exfalso; lia) | split)
        all_goals ring
    have hi := i.2
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_val, sum_val, sum_val' _ hi.le,
      sum_val, sum_val]
    clear h1
    generalize i.val = k at hi
    have T : ∀ (q : Prop) [Decidable q] (x : ℤ), q → (if q then x else 0) = x :=
      fun q _ x h => by simp [h]
    have N : ∀ (q : Prop) [Decidable q] (x : ℤ), ¬ q → (if q then x else 0) = 0 :=
      fun q _ x h => by simp [h]
    rw [T (k < m) _ hi]
    rcases (by lia : k + 1 = m ∨ k + 2 = m ∨ k + 3 = m ∨ k + 3 < m) with h | h | h | h
    · rw [N (k + 2 < m) _ (by lia), N (k + 1 < m) 1 (by lia), N (k + 3 = m) _ (by lia),
        T (k + 1 = m) _ h, T (m - 3 < m) _ (by lia), hu1 k (by lia), hu2 (m - 3) (by lia)]
      have : ((m - 3 : ℕ) : ℤ) = m - 3 := by lia
      rw [this]; ring_nf; norm_num
    · rw [N (k + 2 < m) _ (by lia), T (k + 1 < m) 1 (by lia), N (k + 3 = m) _ (by lia),
        N (k + 1 = m) _ (by lia), T (0 < k) _ (by lia), hu1 k (by lia), hu2 (k - 1) (by lia)]
      have h3 : ((k - 1 : ℕ) : ℤ) = k - 1 := by lia
      have h4 : (m : ℤ) = k + 2 := by lia
      rw [h3, h4]; ring_nf; norm_num
    · rw [T (k + 2 < m) 1 (by lia), T (k + 1 < m) 1 (by lia), T (k + 1 < m) _ (by lia),
        T (k + 3 = m) _ (by lia), N (k + 1 = m) _ (by lia), T (m - 1 < m) _ (by lia),
        hu2 k (by lia), hu1 (k + 1) (by lia), hu1 (m - 1) (by lia)]
      have h4 : (m : ℤ) = k + 3 := by lia
      rcases k with _ | k
      · rw [N (0 < 0) _ (by lia), h4]; norm_num
      · rw [T (0 < k + 1) _ (by lia), hu2 (k + 1 - 1) (by lia), h4]
        push_cast; simp; ring_nf; norm_num
    · rw [T (k + 2 < m) 1 (by lia), T (k + 1 < m) 1 (by lia), T (k + 1 < m) _ (by lia),
        N (k + 3 = m) _ (by lia), N (k + 1 = m) _ (by lia),
        hu2 k (by lia), hu2 (k + 1) (by lia)]
      rcases k with _ | k
      · rw [N (0 < 0) _ (by lia)]; push_cast; ring_nf; norm_num
      · rw [T (0 < k + 1) _ (by lia), hu2 (k + 1 - 1) (by lia)]
        push_cast; simp; ring_nf; norm_num; linarith

theorem finite_E6 : (E 6).IsFiniteCartan :=
  isFiniteCartan_of (fun _ => 1) ![16, 22, 30, 42, 30, 16] (by decide) (E_off_diag_nonpos 6) (by decide)
    (by decide) (by decide) (by decide)

theorem finite_E7 : (E 7).IsFiniteCartan :=
  isFiniteCartan_of (fun _ => 1) ![34, 49, 66, 96, 75, 52, 27] (by decide) (E_off_diag_nonpos 7) (by decide)
    (by decide) (by decide) (by decide)

theorem finite_E8 : (E 8).IsFiniteCartan :=
  isFiniteCartan_of (fun _ => 1) ![92, 136, 182, 270, 220, 168, 114, 58] (by decide) (E_off_diag_nonpos 8)
    (by decide) (by decide) (by decide) (by decide)

theorem finite_F4 : F₄.IsFiniteCartan :=
  isFiniteCartan_of ![1, 1, 2, 2] ![22, 42, 30, 16] (by decide) F₄_off_diag_nonpos (by decide)
    (by decide) (by decide) (by decide)

theorem finite_G2 : G₂.IsFiniteCartan :=
  isFiniteCartan_of ![1, 3] ![10, 6] (by decide) G₂_off_diag_nonpos (by decide)
    (by decide) (by decide) (by decide)

theorem indec_A (m : ℕ) (hm : 1 ≤ m) : (A m).IsIndecomposable := by
  refine isIndecomposable_of (finite_A m).zero_comm ⟨0, hm⟩ (fun i => i) fun i => ?_
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Fin.ext h)
  · refine Or.inr ⟨⟨i - 1, by lia⟩, by simp; lia, ?_⟩
    simp only [A, of_apply, Fin.ext_iff]
    spl

theorem indec_B (m : ℕ) (hm : 1 ≤ m) : (B m).IsIndecomposable := by
  refine isIndecomposable_of (finite_B m).zero_comm ⟨0, hm⟩ (fun i => i) fun i => ?_
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Fin.ext h)
  · refine Or.inr ⟨⟨i - 1, by lia⟩, by simp; lia, ?_⟩
    simp only [B, of_apply, Fin.ext_iff]
    spl

theorem indec_C (m : ℕ) (hm : 1 ≤ m) : (C m).IsIndecomposable := by
  refine isIndecomposable_of (finite_C m).zero_comm ⟨0, hm⟩ (fun i => i) fun i => ?_
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Fin.ext h)
  · refine Or.inr ⟨⟨i - 1, by lia⟩, by simp; lia, ?_⟩
    simp only [C, of_apply, Fin.ext_iff]
    spl

theorem indec_D (m : ℕ) (hm : 3 ≤ m) : (D m).IsIndecomposable := by
  refine isIndecomposable_of (finite_D m hm).zero_comm ⟨0, by lia⟩ (fun i => i) fun i => ?_
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Fin.ext h)
  · right
    by_cases h' : i.val + 1 = m
    · refine ⟨⟨i - 2, by lia⟩, by simp; lia, ?_⟩
      simp only [D, of_apply, Fin.ext_iff]
      spl
    · refine ⟨⟨i - 1, by lia⟩, by simp; lia, ?_⟩
      have := i.2
      simp only [D, of_apply, Fin.ext_iff]
      spl

/-- The same criterion with a parent function, for the exceptional types. -/
lemma isIndecomposable_of' {A : Matrix n n ℤ} (hz : ∀ i j, A i j = 0 ↔ A j i = 0) (r : n)
    (ρ : n → ℕ) (par : n → n) (h : ∀ i, i = r ∨ (ρ (par i) < ρ i ∧ A i (par i) = -1)) :
    A.IsIndecomposable :=
  isIndecomposable_of hz r ρ fun i => (h i).imp_right fun h => ⟨par i, h.1, by rw [h.2]; norm_num⟩

theorem indec_E6 : (E 6).IsIndecomposable :=
  isIndecomposable_of' finite_E6.zero_comm 3 ![2, 1, 1, 0, 1, 2] ![2, 3, 3, 3, 3, 4] (by decide)

theorem indec_E7 : (E 7).IsIndecomposable :=
  isIndecomposable_of' finite_E7.zero_comm 3 ![2, 1, 1, 0, 1, 2, 3] ![2, 3, 3, 3, 3, 4, 5]
    (by decide)

theorem indec_E8 : (E 8).IsIndecomposable :=
  isIndecomposable_of' finite_E8.zero_comm 3 ![2, 1, 1, 0, 1, 2, 3, 4] ![2, 3, 3, 3, 3, 4, 5, 6]
    (by decide)

theorem indec_F4 : F₄.IsIndecomposable :=
  isIndecomposable_of' finite_F4.zero_comm 0 ![0, 1, 2, 3] ![0, 0, 1, 2] (by decide)

theorem indec_G2 : G₂.IsIndecomposable :=
  isIndecomposable_of' finite_G2.zero_comm 0 ![0, 1] ![0, 0] (by decide)

end Coc33
