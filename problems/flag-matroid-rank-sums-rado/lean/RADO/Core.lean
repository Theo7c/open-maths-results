import RADO.RankFn

/-! The priced valuation: optimal matchings (paper Lemmas 1 to 4). -/

namespace RADO

open Finset

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

def lft (J : Finset (E × V)) : Finset E := J.image Prod.fst
def rgt (J : Finset (E × V)) : Finset V := J.image Prod.snd

/-- Feasible: a matching with independent right ends. -/
def Feas (ρ : Finset V → ℕ) (J : Finset (E × V)) : Prop :=
  (lft J).card = J.card ∧ ρ (rgt J) = J.card

section Feas
variable {ρ : Finset V → ℕ} (hρ : RankFn ρ) {J K : Finset (E × V)}

omit [DecidableEq V] in
theorem mem_lft {x : E} : x ∈ lft J ↔ ∃ p, (x, p) ∈ J := by simp [lft]
omit [DecidableEq E] in
theorem mem_rgt {p : V} : p ∈ rgt J ↔ ∃ x, (x, p) ∈ J := by simp [rgt]

theorem Feas.injFst (h : Feas ρ J) : Set.InjOn Prod.fst (J : Set (E × V)) :=
  Finset.card_image_iff.1 h.1

include hρ

theorem Feas.card_rgt (h : Feas ρ J) : (rgt J).card = J.card := by
  have h1 := hρ.le_card (rgt J)
  have h2 : (rgt J).card ≤ J.card := Finset.card_image_le
  have := h.2
  omega

theorem Feas.injSnd (h : Feas ρ J) : Set.InjOn Prod.snd (J : Set (E × V)) :=
  Finset.card_image_iff.1 (h.card_rgt hρ)

theorem Feas.subset (h : Feas ρ J) (hK : K ⊆ J) : Feas ρ K := by
  have h1 : (lft K).card = K.card :=
    Finset.card_image_of_injOn (h.injFst.mono (Finset.coe_subset.2 hK))
  have h2 : (rgt K).card = K.card :=
    Finset.card_image_of_injOn ((h.injSnd hρ).mono (Finset.coe_subset.2 hK))
  refine ⟨h1, ?_⟩
  rw [← h2]
  exact hρ.indep_subset (h.2.trans (h.card_rgt hρ).symm) (Finset.image_subset_image hK)

omit hρ in
theorem Feas.addEdge (h : Feas ρ K) {x : E} {p : V} (hx : x ∉ lft K)
    (hp : ρ (insert p (rgt K)) = ρ (rgt K) + 1) :
    Feas ρ (insert (x, p) K) ∧ (x, p) ∉ K := by
  have hn : (x, p) ∉ K := fun hh => hx (mem_lft.2 ⟨p, hh⟩)
  refine ⟨⟨?_, ?_⟩, hn⟩
  · have e : lft (insert (x, p) K) = insert x (lft K) := by simp [lft, Finset.image_insert]
    rw [e, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hn, h.1]
  · have e : rgt (insert (x, p) K) = insert p (rgt K) := by simp [rgt, Finset.image_insert]
    rw [e, hp, Finset.card_insert_of_notMem hn, h.2]

omit hρ in
/-- Turning a shrunk neighbourhood system into a feasible matching. -/
theorem exists_match {Y : Finset E} {N : E → Finset V} (hN : ∀ y ∈ Y, (N y).card ≤ 1)
    {S : Finset V} (hS : ρ S = S.card) (hSU : S ⊆ Y.biUnion N) :
    ∃ J : Finset (E × V), Feas ρ J ∧ rgt J = S ∧ J.card = S.card ∧ lft J ⊆ Y ∧
      ∀ e ∈ J, e.2 ∈ N e.1 := by
  have h1 : ∀ p ∈ S, ∃ y : E, y ∈ Y ∧ p ∈ N y := fun p hp => by
    simpa using hSU hp
  choose g hg using h1
  let J : Finset (E × V) := S.attach.image (fun p => (g p.1 p.2, p.1))
  have hJ : ∀ e ∈ J, ∃ h : e.2 ∈ S, e.1 = g e.2 h := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 he
    exact ⟨p.2, rfl⟩
  have hc : J.card = S.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro p q hpq
    exact Subtype.ext (congrArg Prod.snd hpq)
  have hr : rgt J = S := by
    ext p
    rw [mem_rgt]
    constructor
    · rintro ⟨x, hx⟩; exact (hJ _ hx).1
    · intro hp
      exact ⟨g p hp, Finset.mem_image.2 ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hm : ∀ e ∈ J, e.1 ∈ Y ∧ e.2 ∈ N e.1 := by
    intro e he
    obtain ⟨h, h2⟩ := hJ e he
    rw [h2]; exact hg _ h
  refine ⟨J, ⟨?_, by rw [hr, hS, hc]⟩, hr, hc, ?_, fun e he => (hm e he).2⟩
  · apply Finset.card_image_of_injOn
    intro e he f hf hef
    have h1 := hm e he
    have h2 := hm f hf
    have h3 : e.1 = f.1 := hef
    rw [← h3] at h2
    exact Prod.ext h3 (Finset.card_le_one.1 (hN _ h1.1) _ h1.2 _ h2.2)
  · intro x hx
    obtain ⟨p, hp⟩ := mem_lft.1 hx
    exact (hm _ hp).1

end Feas

/-! ### Sorting lemma (paper Lemma 4) -/

section Sorting
variable {A : ℕ → ℝ}

/-- `A i` plus the jumps of `A` at the levels where `Q` holds. -/
noncomputable def step (A : ℕ → ℝ) (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) : ℝ :=
  ∑ l ∈ range i, (A l - A (l + 1)) * (if Q l then 1 else 0) + A i

theorem step_succ (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) :
    step A Q (i + 1) = step A Q i + (A i - A (i + 1)) * (if Q i then 1 else 0)
      - (A i - A (i + 1)) := by
  unfold step; rw [Finset.sum_range_succ]; ring

theorem step_ge (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) (hA : ∀ l < i, A (l + 1) < A l) :
    A i ≤ step A Q i := by
  unfold step
  have : 0 ≤ ∑ l ∈ range i, (A l - A (l + 1)) * (if Q l then (1 : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro l hl
    have := hA l (Finset.mem_range.1 hl)
    apply mul_nonneg (by linarith)
    split_ifs <;> norm_num
  linarith

theorem le_step (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) (hA : ∀ l < i, A (l + 1) < A l)
    {x : ℝ} (h0 : x ≤ A 0) (h : ∀ l < i, ¬ Q l → x ≤ A (l + 1)) : x ≤ step A Q i := by
  induction i with
  | zero => simpa [step] using h0
  | succ i ih =>
    by_cases hQ : Q i
    · rw [step_succ, ite_eq_left hQ]
      have := ih (fun l hl => hA l (by omega)) (fun l hl => h l (by omega))
      linarith
    · exact (h i (by omega) hQ).trans (step_ge Q _ hA)

theorem step_ge_of (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) (hA : ∀ l < i, A (l + 1) < A l)
    (hQ : ∀ l m, l ≤ m → Q l → Q m) {l : ℕ} (hl : l ≤ i) (h : Q l) : A l ≤ step A Q i := by
  induction i with
  | zero => obtain rfl : l = 0 := by omega
            simp [step]
  | succ i ih =>
    by_cases h1 : l = i + 1
    · rw [h1]; exact step_ge Q _ hA
    · rw [step_succ, ite_eq_left (hQ l i (by omega) h)]
      have := ih (fun l hl => hA l (by omega)) (by omega)
      linarith

theorem step_eq_of_not (Q : ℕ → Prop) [DecidablePred Q] (i : ℕ) (h : ∀ l < i, ¬ Q l) :
    step A Q i = A i := by
  unfold step
  rw [Finset.sum_eq_zero, zero_add]
  intro l hl
  rw [ite_eq_right (h l (Finset.mem_range.1 hl)), mul_zero]

variable {ι : Type*} (K : Finset ι) (Q : ℕ → ι → Prop) [∀ l, DecidablePred (Q l)]

theorem sum_step (i : ℕ) : ∑ e ∈ K, step A (fun l => Q l e) i =
    ∑ l ∈ range i, (A l - A (l + 1)) * ((K.filter (Q l)).card : ℝ) + A i * K.card := by
  unfold step
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, mul_comm (A i)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum, Finset.sum_boole]

theorem tight {c : ι → ℝ} {i : ℕ} {s : ℕ → ℕ} (hA : ∀ l < i, A (l + 1) < A l)
    (h0 : ∀ e ∈ K, c e ≤ A 0) (h : ∀ l < i, ∀ e ∈ K, ¬ Q l e → c e ≤ A (l + 1))
    (hs : ∀ l < i, (K.filter (Q l)).card ≤ s l)
    (hc : ∑ e ∈ K, c e = ∑ l ∈ range i, (A l - A (l + 1)) * (s l : ℝ) + A i * K.card) :
    (∀ e ∈ K, c e = step A (fun l => Q l e) i) ∧ ∀ l < i, (K.filter (Q l)).card = s l := by
  have h1 : ∀ e ∈ K, c e ≤ step A (fun l => Q l e) i := fun e he =>
    le_step _ i hA (h0 e he) (fun l hl => h l hl e he)
  have h2 : ∀ l ∈ range i, (A l - A (l + 1)) * ((K.filter (Q l)).card : ℝ) ≤
      (A l - A (l + 1)) * (s l : ℝ) := by
    intro l hl
    have h3 := hA l (Finset.mem_range.1 hl)
    have h4 : ((K.filter (Q l)).card : ℝ) ≤ s l := by exact_mod_cast hs l (Finset.mem_range.1 hl)
    exact mul_le_mul_of_nonneg_left h4 (by linarith)
  have h5 := Finset.sum_le_sum h1
  have h6 := Finset.sum_le_sum h2
  rw [sum_step] at h5
  refine ⟨(Finset.sum_eq_sum_iff_of_le h1).1 (by rw [sum_step]; linarith), fun l hl => ?_⟩
  have h7 := (Finset.sum_eq_sum_iff_of_le h2).1 (by linarith) l (Finset.mem_range.2 hl)
  have h8 := hA l hl
  have h9 := mul_left_cancel₀ (by linarith : A l - A (l + 1) ≠ 0 ) h7
  exact_mod_cast h9

end Sorting

/-! ### The setting -/

/-- A flag of rank functions `r 0 = 0, r 1, ..., r k`, levels `A 0 > A 1 > ... > A k > 0`, and a
Rado valuation equal to the weighted sum. -/
structure Setup (r : ℕ → Finset E → ℕ) (ρ : Finset V → ℕ) (A : ℕ → ℝ) (k : ℕ)
    (G : Finset (E × V)) (c : E × V → ℝ) : Prop where
  hr : ∀ l ≤ k, RankFn (r l)
  r0 : ∀ X, r 0 X = 0
  quot : ∀ l i, l ≤ i → i ≤ k → ∀ X Y, X ⊆ Y → r l Y + r i X ≤ r l X + r i Y
  hρ : RankFn ρ
  hA : ∀ l ≤ k, A (l + 1) < A l
  hAk : A (k + 1) = 0
  le : ∀ X J, J ⊆ G → Feas ρ J → lft J ⊆ X →
    ∑ e ∈ J, c e ≤ ∑ l ∈ range (k + 1), (A l - A (l + 1)) * (r l X : ℝ)
  ex : ∀ X, ∃ J ⊆ G, Feas ρ J ∧ lft J ⊆ X ∧
    ∑ e ∈ J, c e = ∑ l ∈ range (k + 1), (A l - A (l + 1)) * (r l X : ℝ)

/-- Value of an `i`-optimal matching for `X`. -/
noncomputable def W (r : ℕ → Finset E → ℕ) (A : ℕ → ℝ) (i : ℕ) (X : Finset E) : ℝ :=
  ∑ l ∈ range i, (A l - A (l + 1)) * (r l X : ℝ) + A i * r i X

namespace Setup

variable {r : ℕ → Finset E → ℕ} {ρ : Finset V → ℕ} {A : ℕ → ℝ} {k : ℕ}
  {G : Finset (E × V)} {c : E × V → ℝ} (S : Setup r ρ A k G c)
include S

theorem A_anti {l m : ℕ} (h : l ≤ m) (hm : m ≤ k + 1) : A m ≤ A l := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih => exact (S.hA m (by omega)).le.trans (ih (by omega))

theorem A_pos {l : ℕ} (h : l ≤ k) : 0 < A l := by
  have h1 := S.A_anti (l := l + 1) (m := k + 1) (by omega) le_rfl
  have h2 := S.hA l h
  rw [S.hAk] at h1; linarith

theorem tele_le (i : ℕ) (X : Finset E) (n : ℕ) (h : i + 1 ≤ n) (hn : n ≤ k + 1) :
    ∑ l ∈ range n, (A l - A (l + 1)) * (r l X : ℝ) ≤
      ∑ l ∈ range (i + 1), (A l - A (l + 1)) * (r l X : ℝ) + (A (i + 1) - A n) * X.card := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := S.hA n (by omega)
    have h3 : (r n X : ℝ) ≤ X.card := by exact_mod_cast (S.hr n (by omega)).le_card X
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ A n - A (n + 1))
    linarith

omit S in
theorem tele_eq (i : ℕ) (B : Finset E) (n : ℕ) (h : i ≤ n)
    (hB : ∀ l, i ≤ l → l < n → r l B = B.card) :
    ∑ l ∈ range n, (A l - A (l + 1)) * (r l B : ℝ) =
      ∑ l ∈ range i, (A l - A (l + 1)) * (r l B : ℝ) + (A i - A n) * B.card := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_range_succ, ih (fun l h1 h2 => hB l h1 (by omega)), hB n h (by omega)]
    ring

/-- Paper Lemma 1, upper bound. -/
theorem upper {X : Finset E} {J : Finset (E × V)} (hJ : J ⊆ G) (hF : Feas ρ J) (hX : lft J ⊆ X)
    {i : ℕ} (hi : i ≤ k) {L : ℝ} (h1 : A (i + 1) ≤ L) (h2 : L ≤ A i) :
    ∑ e ∈ J, c e - L * J.card ≤ W r A i X - L * r i X := by
  have h3 := S.le (lft J) J hJ hF (Finset.Subset.refl _)
  have h4 := S.tele_le i (lft J) (k + 1) (by omega) le_rfl
  rw [S.hAk, hF.1, Finset.sum_range_succ _ i] at h4
  have h5 : ∑ l ∈ range i, (A l - A (l + 1)) * (r l (lft J) : ℝ) ≤
      ∑ l ∈ range i, (A l - A (l + 1)) * (r l X : ℝ) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl := Finset.mem_range.1 hl
    have := S.hA l (by omega)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact_mod_cast (S.hr l (by omega)).mono hX
  have h6 : (r i (lft J) : ℝ) ≤ r i X := by exact_mod_cast (S.hr i hi).mono hX
  have h7 : (r i (lft J) : ℝ) ≤ J.card := by
    rw [← hF.1]; exact_mod_cast (S.hr i hi).le_card (lft J)
  have h8 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h6)
  have h9 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h7)
  unfold W
  nlinarith

/-- Paper Lemma 2: an `i`-optimal matching. -/
theorem opt (X : Finset E) {i : ℕ} (hi : i ≤ k) :
    ∃ K ⊆ G, Feas ρ K ∧ lft K ⊆ X ∧ K.card = r i X ∧ ∑ e ∈ K, c e = W r A i X ∧
      ∀ e ∈ K, A i ≤ c e := by
  obtain ⟨B, hB, h1, h2⟩ := (S.hr i hi).exists_basis X
  obtain ⟨K, hK, hF, hKB, hc⟩ := S.ex B
  have hKX := hKB.trans hB
  have h3 : ∀ l ≤ i, r l B = r l X := by
    intro l hl
    have := S.quot l i hl hi B X hB
    have := (S.hr l (by omega)).mono hB
    omega
  have h4 : ∀ l, i ≤ l → l < k + 1 → r l B = B.card := by
    intro l hl hl2
    have h5 := S.quot i l hl (by omega) ∅ B (Finset.empty_subset _)
    rw [(S.hr l (by omega)).empty, (S.hr i hi).empty] at h5
    have := (S.hr l (by omega)).le_card B
    omega
  have h5 : ∑ e ∈ K, c e = W r A i X := by
    rw [hc, tele_eq i B (k + 1) (by omega) h4, S.hAk, h2]
    unfold W
    rw [Finset.sum_congr rfl (fun l hl => by rw [h3 l (Finset.mem_range.1 hl).le]), sub_zero]
  have h6 : K.card = r i X := by
    have h7 : K.card ≤ r i X := by
      rw [← hF.1, ← h2]; exact Finset.card_le_card hKB
    have h8 := S.upper hK hF hKX hi (S.hA i hi).le le_rfl
    rw [h5] at h8
    have h9 : (r i X : ℝ) ≤ K.card := le_of_mul_le_mul_left (by linarith) (S.A_pos hi)
    have : r i X ≤ K.card := by exact_mod_cast h9
    omega
  refine ⟨K, hK, hF, hKX, h6, h5, fun e he => ?_⟩
  have h7 := S.upper ((Finset.erase_subset e K).trans hK)
    (hF.subset S.hρ (Finset.erase_subset e K))
    ((Finset.image_subset_image (Finset.erase_subset e K)).trans hKX) hi (S.hA i hi).le le_rfl
  have h8 := Finset.sum_erase_add K c he
  have h9 : ((K.erase e).card : ℝ) + 1 = K.card := by exact_mod_cast Finset.card_erase_add_one he
  have h10 : (K.card : ℝ) = r i X := by exact_mod_cast h6
  have h11 : ((K.erase e).card : ℝ) = r i X - 1 := by linarith
  rw [h11] at h7
  linarith

omit S in
theorem W_congr {i : ℕ} {X Y : Finset E} (h : ∀ l ≤ i, r l X = r l Y) : W r A i X = W r A i Y := by
  unfold W
  rw [h i le_rfl, Finset.sum_congr rfl (fun l hl => by rw [h l (Finset.mem_range.1 hl).le])]

theorem edge_le {K : Finset (E × V)} (hK : K ⊆ G) (hF : Feas ρ K) : ∀ e ∈ K, c e ≤ A 1 := by
  intro e he
  have h1 : ({e} : Finset (E × V)) ⊆ K := Finset.singleton_subset_iff.2 he
  have h2 := S.upper (h1.trans hK) (hF.subset S.hρ h1) (Finset.Subset.refl _) (Nat.zero_le k)
    (L := A 1) le_rfl (S.hA 0 (Nat.zero_le k)).le
  simp [W, S.r0] at h2
  linarith

end Setup

end RADO
