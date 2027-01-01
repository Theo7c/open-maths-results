/- Section 8.1 of contact-theorem.md: unitary polarity incidence over a field with s^2 elements, s a power of two. -/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open Finset

namespace TA

/-- If all fibres are at most as large as needed, they are exactly that large. -/
lemma fibres {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (T : Finset β)
    (hT : ∀ a ∈ S, f a ∈ T) {t n : ℕ} (ht : T.card ≤ t) (hn : ∀ b ∈ T, (S.filter fun a => f a = b).card ≤ n)
    (hc : S.card = t * n) (hn0 : 0 < n) :
    T.card = t ∧ ∀ b ∈ T, (S.filter fun a => f a = b).card = n := by
  have h1 := Finset.card_eq_sum_card_fiberwise hT
  have h2 : ∑ b ∈ T, (S.filter fun a => f a = b).card ≤ ∑ _b ∈ T, n := Finset.sum_le_sum hn
  have h3 : ∑ _b ∈ T, n = T.card * n := by rw [Finset.sum_const, smul_eq_mul]
  have h4 : t * n ≤ T.card * n := by rw [← hc, h1, ← h3]; exact h2
  have h5 : T.card = t := le_antisymm ht (Nat.le_of_mul_le_mul_right h4 hn0)
  refine ⟨h5, (Finset.sum_eq_sum_iff_of_le hn).1 ?_⟩
  rw [h3, h5, ← hc, h1]

lemma roots_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : Polynomial K) (hf : f ≠ 0)
    {n : ℕ} (hn : f.natDegree ≤ n) (p : K → Prop) [DecidablePred p] (hp : ∀ x, p x → f.eval x = 0) :
    (univ.filter p).card ≤ n := by
  refine le_trans ?_ ((Polynomial.card_roots' f).trans hn)
  refine le_trans (Finset.card_le_card (t := f.roots.toFinset) fun x hx => ?_)
    (Multiset.toFinset_card_le _)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
  exact hp x (Finset.mem_filter.1 hx).2

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {s : ℕ}

/-- The fixed field. -/
def fix (c : K →+* K) : Finset K := univ.filter fun x => c x = x

variable (c : K →+* K) (hcc : ∀ x, c (c x) = x) (hcs : ∀ x, c x = x ^ s) (hs : 2 ≤ s)
  (hK : Fintype.card K = s ^ 2)

include hcc in
lemma tr_mem (x : K) : x + c x ∈ fix c :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_add, hcc, add_comm]⟩

include hcc in
lemma no_mem (x : K) : x * c x ∈ fix c :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_mul, hcc, mul_comm]⟩

include hcs hs in
lemma fix_le : (fix c).card ≤ s := by
  have hd : (Polynomial.X ^ s - Polynomial.X : Polynomial K).natDegree = s := by
    compute_degree!
    all_goals (try omega)
    rw [if_neg (by omega)]; simp
  refine roots_le (Polynomial.X ^ s - Polynomial.X) (fun h => ?_) hd.le _ fun x hx => ?_
  · rw [h] at hd; simp at hd; omega
  · rw [hcs] at hx; simp [hx]

include hcc hcs hs hK in
lemma tr_count : (fix c).card = s ∧
    ∀ a ∈ fix c, (univ.filter fun x => x + c x = a).card = s := by
  refine fibres univ (fun x => x + c x) (fix c) (fun x _ => tr_mem c hcc x) (fix_le c hcs hs)
    (fun a _ => ?_) (by rw [Finset.card_univ, hK, pow_two]) (by omega)
  have hd : (Polynomial.X ^ s + Polynomial.X - Polynomial.C a : Polynomial K).natDegree = s := by
    compute_degree!
    all_goals (try omega)
    rw [if_neg (by omega), if_neg (by omega)]; simp
  refine roots_le (Polynomial.X ^ s + Polynomial.X - Polynomial.C a) (fun h => ?_) hd.le _
    fun x hx => ?_
  · rw [h] at hd; simp at hd; omega
  · rw [hcs] at hx; simp [← hx]; ring

include hcc hcs hs hK in
lemma no_count {a : K} (ha : a ∈ fix c) (ha0 : a ≠ 0) :
    (univ.filter fun x => x * c x = a).card = s + 1 := by
  have h0 : (0 : K) ∈ fix c := Finset.mem_filter.2 ⟨Finset.mem_univ _, map_zero c⟩
  have h := (fibres (univ.erase (0 : K)) (fun x => x * c x) ((fix c).erase 0) (fun x hx => ?_)
    (t := s - 1) (n := s + 1) (by rw [Finset.card_erase_of_mem h0, (tr_count c hcc hcs hs hK).1])
    (fun b _ => ?_) ?_ (by omega)).2 a (Finset.mem_erase.2 ⟨ha0, ha⟩)
  · rw [← h]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    exact ⟨fun hx => ⟨fun h0 => ha0 (by rw [← hx, h0, zero_mul]), hx⟩, fun hx => hx.2⟩
  · have hx0 := Finset.ne_of_mem_erase hx
    exact Finset.mem_erase.2 ⟨mul_ne_zero hx0 ((map_ne_zero c).2 hx0), no_mem c hcc x⟩
  · have hd : (Polynomial.X ^ (s + 1) - Polynomial.C b : Polynomial K).natDegree = s + 1 :=
      Polynomial.natDegree_X_pow_sub_C
    refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans ?_
    refine roots_le (Polynomial.X ^ (s + 1) - Polynomial.C b) (fun h => ?_) hd.le _ fun x hx => ?_
    · rw [h] at hd; simp at hd
    · rw [hcs] at hx; simp [← hx]; ring
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK]
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have : (t + 1) ^ 2 = t * (t + 1 + 1) + 1 := by ring
    rw [this]; simp

include hcc hcs hs hK in
lemma no_le {a : K} (ha : a ∈ fix c) : (univ.filter fun x => x * c x = a).card ≤ s + 1 := by
  by_cases ha0 : a = 0
  · refine (Finset.card_le_card (t := {0}) fun x hx => ?_).trans (by simp)
    have := (Finset.mem_filter.1 hx).2
    rw [ha0] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Finset.mem_singleton.2 h
    · exact Finset.mem_singleton.2 ((map_eq_zero c).1 h)
  · exact (no_count c hcc hcs hs hK ha ha0).le

lemma no_zero : (univ.filter fun x => x * c x = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp

/-! ### The plane -/

/-- Points: `(b : c : 1)`, `(1 : m : 0)` and `(0 : 1 : 0)`. -/
abbrev Pt (K : Type) := (K × K) ⊕ Option K

def vec : Pt K → K × K × K
  | .inl (b, e) => (b, e, 1)
  | .inr (some m) => (1, m, 0)
  | .inr none => (0, 1, 0)

def fm (u v : K × K × K) : K := u.1 * c v.1 + u.2.1 * c v.2.2 + u.2.2 * c v.2.1

/-- Incidence. -/
def inc (p q : Pt K) : Prop := fm c (vec p) (vec q) = 0

instance : DecidableRel (inc c) := fun _ _ => by unfold inc; infer_instance

/-- The first family. -/
def US (a : K) (p : Pt K) : Prop := fm c (vec p) (vec p) = a * ((vec p).2.2 * c (vec p).2.2)

/-- The second family. -/
def VS (a : K) (p : Pt K) : Prop := fm c (vec p) (vec p) = a * ((vec p).2.1 * c (vec p).2.1)

instance (a : K) : DecidablePred (US c a) := fun _ => by unfold US; infer_instance
instance (a : K) : DecidablePred (VS c a) := fun _ => by unfold VS; infer_instance

include hcc in
lemma fm_symm (u v : K × K × K) : fm c u v = c (fm c v u) := by
  unfold fm; simp only [map_add, map_mul, hcc]; ring

include hcc in
lemma inc_symm (p q : Pt K) : inc c p q ↔ inc c q p := by
  unfold inc; rw [fm_symm c hcc, map_eq_zero]

lemma inc_aa (b e x y : K) : inc c (.inl (b, e)) (.inl (x, y)) ↔ b * c x + e + c y = 0 := by
  simp [inc, fm, vec]
lemma inc_am (b e m : K) : inc c (.inl (b, e)) (.inr (some m)) ↔ b + c m = 0 := by
  simp [inc, fm, vec]
lemma inc_ao (b e : K) : ¬ inc c (.inl (b, e)) (.inr none) := by simp [inc, fm, vec]
lemma inc_ma (m x y : K) : inc c (.inr (some m)) (.inl (x, y)) ↔ c x + m = 0 := by
  simp [inc, fm, vec]
lemma inc_mm (m m' : K) : ¬ inc c (.inr (some m)) (.inr (some m')) := by simp [inc, fm, vec]
lemma inc_mo (m : K) : inc c (.inr (some m)) (.inr none) := by simp [inc, fm, vec]
lemma inc_oa (x y : K) : ¬ inc c (.inr none) (.inl (x, y)) := by simp [inc, fm, vec]
lemma inc_om (m : K) : inc c (.inr none) (.inr (some m)) := by simp [inc, fm, vec]
lemma inc_oo : inc c (.inr none) (.inr none) := by simp [inc, fm, vec]

lemma US_a (a x y : K) : US c a (.inl (x, y)) ↔ x * c x + (y + c y) = a := by
  simp [US, fm, vec, add_assoc]
lemma US_m (a m : K) : ¬ US c a (.inr (some m)) := by simp [US, fm, vec]
lemma US_o (a : K) : US c a (.inr none) := by simp [US, fm, vec]

lemma VS_a (a x y : K) : VS c a (.inl (x, y)) ↔ x * c x + (y + c y) = a * (y * c y) := by
  simp [VS, fm, vec, add_assoc]
lemma VS_o (a : K) : VS c a (.inr none) ↔ a = 0 := by simp [VS, fm, vec, eq_comm]

lemma US_zero (p : Pt K) : US c 0 p ↔ inc c p p := by simp [US, inc]
lemma VS_zero (p : Pt K) : VS c 0 p ↔ inc c p p := by simp [VS, inc]

/-- Indicator as a natural number. -/
def iv (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

lemma iv_t {p : Prop} [Decidable p] (h : p) : iv p = 1 := if_pos h
lemma iv_f {p : Prop} [Decidable p] (h : ¬ p) : iv p = 0 := if_neg h
lemma iv_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : iv p = iv q := by
  unfold iv; simp only [h]
lemma iv_and (p q : Prop) [Decidable p] [Decidable q] : iv p * iv q = iv (p ∧ q) := by
  unfold iv; by_cases h : p <;> by_cases h' : q <;> simp [h, h']
lemma sum_iv {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ∑ i, iv (p i) = (univ.filter p).card := by
  unfold iv; rw [Finset.card_filter]
lemma sum_one {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p] (i₀ : ι)
    (h : ∀ i, p i ↔ i = i₀) : ∑ i, iv (p i) = 1 := by
  rw [sum_iv, Finset.card_eq_one]
  exact ⟨i₀, by ext i; simp [h]⟩

lemma sum_pt (f : Pt K → ℕ) : ∑ p, f p = ∑ x, ∑ y, f (.inl (x, y)) + (f (.inr none) +
    ∑ m, f (.inr (some m))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option]

variable [CharP K 2]

include hcc in
lemma solve_y (b e x y : K) : b * c x + e + c y = 0 ↔ y = c (b * c x + e) := by
  rw [CharTwo.add_eq_zero]
  exact ⟨fun h => by rw [h, hcc], fun h => by rw [h, hcc]⟩

include hcc hK in
lemma row (p : Pt K) : ∑ q, iv (inc c p q) = s ^ 2 + 1 := by
  rw [sum_pt]
  rcases p with ⟨b, e⟩ | _ | m
  · have h1 : ∀ x, ∑ y, iv (inc c (.inl (b, e)) (.inl (x, y))) = 1 := fun x =>
      sum_one (c (b * c x + e)) fun y => by rw [inc_aa, solve_y c hcc]
    have h2 : ∑ m, iv (inc c (.inl (b, e)) (.inr (some m))) = 1 :=
      sum_one (c b) fun m => by
        rw [inc_am, CharTwo.add_eq_zero]
        exact ⟨fun h => by rw [h, hcc], fun h => by rw [h, hcc]⟩
    rw [Finset.sum_congr rfl fun x _ => h1 x, h2, iv_f (inc_ao c b e)]
    simp [hK]
  · rw [iv_t (inc_oo c), Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      iv_f (inc_oa c x y), Finset.sum_congr rfl fun m _ => iv_t (inc_om c m)]
    simp [hK, add_comm]
  · rw [iv_t (inc_mo c m), Finset.sum_eq_zero fun m' _ => iv_f (inc_mm c m m'), Finset.sum_comm]
    have h1 : ∀ y, ∑ x, iv (inc c (.inr (some m)) (.inl (x, y))) = 1 := fun y =>
      sum_one (c m) fun x => by
        rw [inc_ma, CharTwo.add_eq_zero]
        exact ⟨fun h => by rw [← h, hcc], fun h => by rw [h, hcc]⟩
    rw [Finset.sum_congr rfl fun y _ => h1 y]
    simp [hK]

include hcc in
/-- Two polar lines meet in one point. -/
lemma meet {p p' : Pt K} (h : p ≠ p') : ∃ q₀, ∀ q, (inc c p q ∧ inc c p' q) ↔ q = q₀ := by
  have key_am : ∀ b e m : K, ∀ q, (inc c (.inl (b, e)) q ∧ inc c (.inr (some m)) q) ↔
      q = .inl (c m, c (b * m + e)) := by
    rintro b e m (⟨x, y⟩ | _ | m')
    · rw [inc_aa, inc_ma, solve_y c hcc, CharTwo.add_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2, ← h2, hcc]
      · intro h1
        have h1 := Prod.mk.inj (Sum.inl.inj h1)
        rw [h1.1, h1.2, hcc]; exact ⟨rfl, rfl⟩
    · exact ⟨fun h => (inc_ao c b e h.1).elim, fun h => by cases h⟩
    · exact ⟨fun h => (inc_mm c m m' h.2).elim, fun h => by cases h⟩
  have key_ao : ∀ b e : K, ∀ q, (inc c (.inl (b, e)) q ∧ inc c (.inr none) q) ↔
      q = .inr (some (c b)) := by
    rintro b e (⟨x, y⟩ | _ | m')
    · exact ⟨fun h => (inc_oa c x y h.2).elim, fun h => by cases h⟩
    · exact ⟨fun h => (inc_ao c b e h.1).elim, fun h => by cases h⟩
    · rw [inc_am, CharTwo.add_eq_zero, and_iff_left (inc_om c m')]
      constructor
      · intro h1; rw [h1, hcc]
      · intro h1; rw [Option.some.inj (Sum.inr.inj h1), hcc]
  have key_mo : ∀ m : K, ∀ q, (inc c (.inr (some m)) q ∧ inc c (.inr none) q) ↔
      q = .inr none := by
    rintro m (⟨x, y⟩ | _ | m')
    · exact ⟨fun h => (inc_oa c x y h.2).elim, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨inc_mo c m, inc_oo c⟩⟩
    · exact ⟨fun h => (inc_mm c m m' h.1).elim, fun h => by cases h⟩
  rcases p with ⟨b, e⟩ | _ | m <;> rcases p' with ⟨b', e'⟩ | _ | m'
  · by_cases hb : b = b'
    · subst hb
      have he : e ≠ e' := fun h1 => h (by rw [h1])
      refine ⟨.inr (some (c b)), ?_⟩
      rintro (⟨x, y⟩ | _ | m')
      · refine ⟨fun h1 => ?_, fun h1 => by cases h1⟩
        rw [inc_aa, inc_aa] at h1
        exact (he (by linear_combination h1.1 - h1.2)).elim
      · exact ⟨fun h1 => (inc_ao c b e h1.1).elim, fun h1 => by cases h1⟩
      · rw [inc_am, inc_am, and_self, CharTwo.add_eq_zero]
        constructor
        · intro h1; rw [h1, hcc]
        · intro h1; rw [Option.some.inj (Sum.inr.inj h1), hcc]
    · have hb' : b - b' ≠ 0 := sub_ne_zero.2 hb
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, c x₀ = (e' - e) / (b - b') := ⟨c _, hcc _⟩
      refine ⟨.inl (x₀, c (b * c x₀ + e)), ?_⟩
      rintro (⟨x, y⟩ | _ | m')
      · rw [inc_aa, inc_aa]
        constructor
        · rintro ⟨h1, h2⟩
          have h3 : c x = c x₀ := by
            rw [hx₀, eq_div_iff hb']; linear_combination h1 - h2
          have h4 : x = x₀ := c.injective h3
          rw [← h4, (solve_y c hcc b e x y).1 h1]
        · intro h1
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl.inj h1)
          subst h1
          have h3 := (solve_y c hcc b e x y).2 h2
          refine ⟨h3, ?_⟩
          have h4 : c x * (b - b') = e' - e := by rw [hx₀]; field_simp
          linear_combination h3 - h4
      · exact ⟨fun h1 => (inc_ao c b e h1.1).elim, fun h1 => by cases h1⟩
      · refine ⟨fun h1 => ?_, fun h1 => by cases h1⟩
        rw [inc_am, inc_am] at h1
        exact (hb (by linear_combination h1.1 - h1.2)).elim
  · exact ⟨_, key_ao b e⟩
  · exact ⟨_, key_am b e m'⟩
  · exact ⟨_, fun q => and_comm.trans (key_ao b' e' q)⟩
  · exact (h rfl).elim
  · exact ⟨_, fun q => and_comm.trans (key_mo m' q)⟩
  · exact ⟨_, fun q => and_comm.trans (key_am b' e' m q)⟩
  · exact ⟨_, key_mo m⟩
  · refine ⟨.inr none, ?_⟩
    rintro (⟨x, y⟩ | _ | m'')
    · refine ⟨fun h1 => ?_, fun h1 => by cases h1⟩
      rw [inc_ma, inc_ma] at h1
      exact (h (by rw [show m = m' by linear_combination h1.1 - h1.2])).elim
    · exact ⟨fun _ => rfl, fun _ => ⟨inc_mo c m, inc_mo c m'⟩⟩
    · exact ⟨fun h1 => (inc_mm c m m'' h1.1).elim, fun h1 => by cases h1⟩

include hcc hK in
lemma square (p p' : Pt K) :
    ∑ q, iv (inc c p q) * iv (inc c q p') = (if p = p' then s ^ 2 else 0) + 1 := by
  have e : ∀ q, iv (inc c p q) * iv (inc c q p') = iv (inc c p q ∧ inc c p' q) := fun q => by
    rw [iv_and]; exact iv_congr (and_congr_right fun _ => inc_symm c hcc _ _)
  rw [Finset.sum_congr rfl fun q _ => e q]
  by_cases h : p = p'
  · subst h
    rw [if_pos rfl, ← row c hcc hK p]
    exact Finset.sum_congr rfl fun q _ => iv_congr (and_self_iff)
  · obtain ⟨q₀, hq⟩ := meet c hcc h
    rw [if_neg h, sum_one q₀ hq]

include hcc hcs hs hK in
lemma line_U {a : K} (ha : a ∈ fix c) (p : Pt K) :
    ∑ q, iv (inc c p q) * iv (US c a q) = if US c a p then 1 else s + 1 := by
  rw [sum_pt]
  have hmz : ∀ p, ∑ m, iv (inc c p (.inr (some m))) * iv (US c a (.inr (some m))) = 0 := fun p =>
    Finset.sum_eq_zero fun m _ => by rw [iv_f (US_m c a m), mul_zero]
  rw [hmz, iv_t (US_o c a)]
  have hfa : c a = a := (Finset.mem_filter.1 ha).2
  rcases p with ⟨b, e⟩ | _ | m
  · rw [iv_f (inc_ao c b e)]
    obtain ⟨t, ht⟩ : ∃ t, t = a + b * c b + (e + c e) := ⟨_, rfl⟩
    have htf : t ∈ fix c := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [ht]; simp only [map_add, map_mul, hcc, hfa]; ring⟩
    have h1 : ∀ x, ∑ y, iv (inc c (.inl (b, e)) (.inl (x, y))) * iv (US c a (.inl (x, y))) =
        iv ((x + b) * c (x + b) = t) := by
      intro x
      rw [Finset.sum_eq_single (c (b * c x + e)) (fun y _ hy => by
        rw [iv_f fun h => hy ((solve_y c hcc b e x y).1 ((inc_aa c b e x y).1 h)), zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim),
        iv_t ((inc_aa c b e x _).2 ((solve_y c hcc b e x _).2 rfl)), one_mul]
      refine iv_congr ?_
      rw [US_a, ht]
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      simp only [map_add, map_mul, hcc]
      constructor <;> intro h
      · linear_combination h - (e + c e) * h2
      · linear_combination h + (e + c e) * h2
    have hsh : ∑ x, iv ((x + b) * c (x + b) = t) = ∑ x, iv (x * c x = t) :=
      Equiv.sum_comp (Equiv.addRight b) (fun x => iv (x * c x = t))
    rw [Finset.sum_congr rfl fun x _ => h1 x, hsh, sum_iv]
    have hU : US c a (.inl (b, e)) ↔ t = 0 := by
      rw [US_a, ht]
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      constructor <;> intro h
      · linear_combination h + a * h2
      · linear_combination h - a * h2
    by_cases h0 : t = 0
    · rw [if_pos (hU.2 h0), h0, no_zero]
    · rw [if_neg fun h => h0 (hU.1 h), no_count c hcc hcs hs hK htf h0]
  · rw [if_pos (US_o c a), iv_t (inc_oo c), Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun y _ => by rw [iv_f (inc_oa c x y), zero_mul]]
  · rw [if_neg (US_m c a m), iv_t (inc_mo c m)]
    have hx : ∀ x y, inc c (.inr (some m)) (.inl (x, y)) ↔ x = c m := fun x y => by
      rw [inc_ma, CharTwo.add_eq_zero]
      exact ⟨fun h => by rw [← h, hcc], fun h => by rw [h, hcc]⟩
    rw [Finset.sum_eq_single (c m) (fun x _ hxm => Finset.sum_eq_zero fun y _ => by
      rw [iv_f fun h => hxm ((hx x y).1 h), zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
    have h1 : ∀ y, iv (inc c (.inr (some m)) (.inl (c m, y))) * iv (US c a (.inl (c m, y))) =
        iv (y + c y = a - c m * m) := fun y => by
      rw [iv_t ((hx _ y).2 rfl), one_mul]
      refine iv_congr ?_
      rw [US_a, hcc]
      constructor <;> intro h <;> linear_combination h
    rw [Finset.sum_congr rfl fun y _ => h1 y, sum_iv, (tr_count c hcc hcs hs hK).2]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [map_sub, map_mul, hcc, hfa]; ring

include hcc hcs hs hK in
lemma card_U {a : K} (ha : a ∈ fix c) : ∑ q, iv (US c a q) = s ^ 3 + 1 := by
  have hfa : c a = a := (Finset.mem_filter.1 ha).2
  rw [sum_pt, iv_t (US_o c a), Finset.sum_eq_zero fun m _ => iv_f (US_m c a m)]
  have h1 : ∀ x, ∑ y, iv (US c a (.inl (x, y))) = s := fun x => by
    have h2 : ∀ y, iv (US c a (.inl (x, y))) = iv (y + c y = a - x * c x) := fun y =>
      iv_congr (by rw [US_a]; constructor <;> intro h <;> linear_combination h)
    rw [Finset.sum_congr rfl fun y _ => h2 y, sum_iv, (tr_count c hcc hcs hs hK).2]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [map_sub, map_mul, hcc, hfa]; ring
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  simp [hK]; ring

omit [CharP K 2] in
lemma UU {a b : K} (hab : a ≠ b) : ∑ q, iv (US c a q) * iv (US c b q) = 1 := by
  have hm : ∑ m, iv (US c a (.inr (some m))) * iv (US c b (.inr (some m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [iv_f (US_m c a m), zero_mul]
  have hx : ∑ x, ∑ y, iv (US c a (.inl (x, y))) * iv (US c b (.inl (x, y))) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      rw [iv_and]
      exact iv_f fun h => hab (((US_a c a x y).1 h.1).symm.trans ((US_a c b x y).1 h.2))
  rw [sum_pt, iv_t (US_o c a), iv_t (US_o c b), hm, hx]

include hcc hcs hs hK in
lemma UV {a b : K} (ha : a ∈ fix c) (hb : b ∈ fix c) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∑ q, iv (US c a q) * iv (VS c b q) ≤ (s + 1) ^ 2 := by
  have hfa : c a = a := (Finset.mem_filter.1 ha).2
  have hfb : c b = b := (Finset.mem_filter.1 hb).2
  have hm0 : ∑ m, iv (US c a (.inr (some m))) * iv (VS c b (.inr (some m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [iv_f (US_m c a m), zero_mul]
  rw [sum_pt, hm0, iv_f fun h => hb0 ((VS_o c b).1 h), mul_zero, add_zero, add_zero,
    Finset.sum_comm]
  have h1 : ∀ y, ∑ x, iv (US c a (.inl (x, y))) * iv (VS c b (.inl (x, y))) ≤
      (s + 1) * iv (y * c y = a / b) := by
    intro y
    by_cases hy : y * c y = a / b
    · rw [iv_t hy, mul_one]
      have hm : a - (y + c y) ∈ fix c := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp only [map_sub, map_add, hcc, hfa]; ring⟩
      refine le_trans ?_ (no_le c hcc hcs hs hK hm)
      rw [← sum_iv]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : US c a (.inl (x, y))
      · rw [iv_t (p := x * c x = a - (y + c y)) (by linear_combination (US_a c a x y).1 h)]
        unfold iv; split_ifs <;> norm_num
      · rw [iv_f h, zero_mul]; exact Nat.zero_le _
    · rw [iv_f hy, mul_zero]
      refine (Finset.sum_eq_zero fun x _ => ?_).le
      rw [iv_and]
      refine iv_f fun h => hy ?_
      rw [eq_div_iff hb0]
      linear_combination (US_a c a x y).1 h.1 - (VS_a c b x y).1 h.2
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum, sum_iv, pow_two]
  refine Nat.mul_le_mul_left _ (no_le c hcc hcs hs hK ?_)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_div₀, hfa, hfb]⟩

/-! ### Exchanging `y` and `z` -/

def sw (u : K × K × K) : K × K × K := (u.1, u.2.2, u.2.1)
def sm (t : K) (u : K × K × K) : K × K × K := (t * u.1, t * u.2.1, t * u.2.2)

omit [Fintype K] [CharP K 2] in
lemma normalise (p : Pt K) : ∃ q t, t ≠ 0 ∧ sw (vec p) = sm t (vec q) := by
  have key : ∀ u : K × K × K, u ≠ (0, 0, 0) → ∃ q t, t ≠ 0 ∧ u = sm t (vec q) := by
    rintro ⟨x, y, z⟩ hu
    by_cases hz : z = 0
    · by_cases hx : x = 0
      · refine ⟨.inr none, y, fun hy => hu (by rw [hx, hy, hz]), ?_⟩
        simp [sm, vec, hx, hz]
      · refine ⟨.inr (some (y / x)), x, hx, ?_⟩
        simp only [sm, vec, hz, mul_one, mul_zero, mul_div_cancel₀ _ hx]
    · refine ⟨.inl (x / z, y / z), z, hz, ?_⟩
      simp only [sm, vec, mul_one, mul_div_cancel₀ _ hz]
  refine key _ ?_
  rcases p with ⟨b, e⟩ | _ | m <;> simp [sw, vec]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma vec_prop {p p' : Pt K} {t t' : K} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (h : sm t (vec p) = sm t' (vec p')) : p = p' := by
  rcases p with ⟨b, e⟩ | _ | m <;> rcases p' with ⟨b', e'⟩ | _ | m' <;>
    simp only [sm, vec, Prod.mk.injEq, mul_one, mul_zero] at h
  · obtain ⟨h1, h2, h3⟩ := h
    subst h3
    rw [mul_left_cancel₀ ht h1, mul_left_cancel₀ ht h2]
  · exact (ht h.2.2).elim
  · exact (ht h.2.2).elim
  · exact (ht' h.2.2.symm).elim
  · rfl
  · exact (ht' h.1.symm).elim
  · exact (ht' h.2.2.symm).elim
  · exact (ht h.1).elim
  · obtain ⟨h1, h2, _⟩ := h
    subst h1
    rw [mul_left_cancel₀ ht h2]

omit [CharP K 2] in
lemma exists_swap : ∃ τ : Pt K ≃ Pt K, (∀ p q, inc c (τ p) (τ q) ↔ inc c p q) ∧
    ∀ a p, US c a (τ p) ↔ VS c a p := by
  choose τ t ht hτ using normalise (K := K)
  have hsw : ∀ u : K × K × K, sw (sw u) = u := fun u => rfl
  have hsmsw : ∀ (r : K) (u : K × K × K), sw (sm r u) = sm r (sw u) := fun r u => rfl
  have hinj : Function.Injective τ := by
    intro p p' h
    have h1 := hτ p
    have h2 := hτ p'
    rw [← h] at h2
    refine vec_prop (ht p') (ht p) ?_
    have e1 : sm (t p') (sw (vec p)) = sm (t p) (sw (vec p')) := by
      rw [h1, h2]; unfold sm
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
    have := congrArg sw e1
    rwa [hsmsw, hsmsw, hsw, hsw] at this
  have hfm : ∀ u v : K × K × K, fm c (sw u) (sw v) = fm c u v := fun u v => by
    unfold fm sw; ring
  have hsm : ∀ (r r' : K) (u v : K × K × K), fm c (sm r u) (sm r' v) = r * c r' * fm c u v :=
    fun r r' u v => by unfold fm sm; simp only [map_mul]; ring
  have hne : ∀ p q, t p * c (t q) ≠ 0 := fun p q => mul_ne_zero (ht p) ((map_ne_zero c).2 (ht q))
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), fun p q => ?_, fun a p => ?_⟩
  · change inc c (τ p) (τ q) ↔ _
    unfold inc
    rw [← hfm (vec p) (vec q), hτ, hτ, hsm, mul_eq_zero, or_iff_right (hne p q)]
  · change US c a (τ p) ↔ _
    unfold US VS
    have h1 : (vec p).2.1 = t p * (vec (τ p)).2.2 := congrArg (fun u => u.2.2) (hτ p)
    rw [← hfm (vec p) (vec p), hτ, hsm, h1, map_mul]
    constructor <;> intro h
    · rw [h]; ring
    · refine mul_left_cancel₀ (hne p p) ?_
      rw [h]; ring

end Field

/-! ### The data used in Section 8.2 -/

structure Geo (s : ℕ) {Q : Type} [Fintype Q] [DecidableEq Q] (A : Q → Q → ℝ) (h : Q → ℝ)
    (Z : Fin (s - 1) ⊕ Fin 6 → Q → ℝ) : Prop where
  card : Fintype.card Q = s ^ 4 + s ^ 2 + 1
  A01 : ∀ p q, A p q = 0 ∨ A p q = 1
  symm : ∀ p q, A p q = A q p
  row : ∀ p, ∑ q, A p q = (s : ℝ) ^ 2 + 1
  square : ∀ p p', ∑ q, A p q * A q p' = (if p = p' then (s : ℝ) ^ 2 else 0) + 1
  diag : ∀ p, h p = A p p
  Z01 : ∀ i p, Z i p = 0 ∨ Z i p = 1
  Ah : ∀ p, ∑ q, A p q * h q = (s + 1) - s * h p
  AZ : ∀ i p, ∑ q, A p q * Z i q = (s + 1) - s * Z i p
  sumh : ∑ p, h p = (s : ℝ) ^ 3 + 1
  sumZ : ∀ i, ∑ p, Z i p = (s : ℝ) ^ 3 + 1
  hZ : ∀ i, ∑ p, h p * Z i p = 1
  same : ∀ i i', i ≠ i' → i.isLeft = i'.isLeft → ∑ p, Z i p * Z i' p = 1
  cross : ∀ i i', i.isLeft ≠ i'.isLeft → ∑ p, Z i p * Z i' p ≤ ((s : ℝ) + 1) ^ 2

theorem exists_geo {e : ℕ} (he : 3 ≤ e) : ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (A : Q → Q → ℝ) (h : Q → ℝ) (Z : Fin (2 ^ e - 1) ⊕ Fin 6 → Q → ℝ), Geo (2 ^ e) A h Z := by
  classical
  obtain ⟨s, hse⟩ : ∃ s, s = 2 ^ e := ⟨_, rfl⟩
  rw [← hse]
  have hs8 : 8 ≤ s := by
    rw [hse]; exact (show 8 = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) he
  have hs : 2 ≤ s := by omega
  let K := GaloisField 2 (2 * e)
  letI : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = s ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (by omega), hse]; ring
  let c : K →+* K := iterateFrobenius K 2 e
  have hcs : ∀ x, c x = x ^ s := fun x => by rw [hse]; exact iterateFrobenius_def 2 e x
  have hcc : ∀ x, c (c x) = x := fun x => by
    rw [hcs, hcs, ← pow_mul, ← pow_two, ← hK, FiniteField.pow_card]
  have hfix := (tr_count c hcc hcs hs hK).1
  have h0 : (0 : K) ∈ fix c := Finset.mem_filter.2 ⟨Finset.mem_univ _, map_zero c⟩
  have hfe : Fintype.card ((fix c).erase 0) = s - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem h0, hfix]
  let g : Fin (s - 1) ≃ (fix c).erase 0 := (Fintype.equivFinOfCardEq hfe).symm
  let g' : Fin 6 → (fix c).erase 0 := fun i => g (Fin.castLE (by omega) i)
  have hg0 : ∀ i, (g i : K) ≠ 0 := fun i => (Finset.mem_erase.1 (g i).2).1
  have hgf : ∀ i, (g i : K) ∈ fix c := fun i => (Finset.mem_erase.1 (g i).2).2
  obtain ⟨τ, hτ1, hτ2⟩ := exists_swap c
  let S : Fin (s - 1) ⊕ Fin 6 → Pt K → Prop := fun i p =>
    match i with
    | .inl i => US c (g i) p
    | .inr i => VS c (g' i) p
  -- transport to the first family
  have VU : ∀ (a : K) (p : Pt K), iv (VS c a p) = iv (US c a (τ p)) := fun a p =>
    iv_congr (hτ2 a p).symm
  have hhU : ∀ p, iv (inc c p p) = iv (US c 0 p) := fun p => iv_congr (US_zero c p).symm
  have hhV : ∀ p, iv (inc c p p) = iv (VS c 0 p) := fun p => iv_congr (VS_zero c p).symm
  have lineS : ∀ i p, ∑ q, iv (inc c p q) * iv (S i q) + s * iv (S i p) = s + 1 := by
    have l1 : ∀ a ∈ fix c, ∀ p, ∑ q, iv (inc c p q) * iv (US c a q) + s * iv (US c a p) = s + 1 := by
      intro a ha p
      rw [line_U c hcc hcs hs hK ha]
      by_cases h : US c a p
      · rw [if_pos h, iv_t h]; ring
      · rw [if_neg h, iv_f h]; ring
    rintro (i | i) p
    · exact l1 _ (hgf i) p
    · rw [← l1 _ (hgf (Fin.castLE (by omega) i)) (τ p), ← Equiv.sum_comp τ (fun q =>
        iv (inc c (τ p) q) * iv (US c (g (Fin.castLE (by omega) i)) q))]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) ?_
      · rw [iv_congr (hτ1 p q)]; exact congrArg _ (VU _ q)
      · exact congrArg _ (VU _ p)
  have lineh : ∀ p, ∑ q, iv (inc c p q) * iv (inc c q q) + s * iv (inc c p p) = s + 1 := by
    intro p
    simp only [hhU]
    rw [line_U c hcc hcs hs hK h0]
    by_cases h : US c 0 p
    · rw [if_pos h, iv_t h]; ring
    · rw [if_neg h, iv_f h]; ring
  have sumS : ∀ i, ∑ q, iv (S i q) = s ^ 3 + 1 := by
    rintro (i | i)
    · exact card_U c hcc hcs hs hK (hgf i)
    · rw [← card_U c hcc hcs hs hK (hgf (Fin.castLE (by omega) i)),
        ← Equiv.sum_comp τ (fun q => iv (US c (g (Fin.castLE (by omega) i)) q))]
      exact Finset.sum_congr rfl fun q _ => VU _ q
  have VV : ∀ a b : K, a ≠ b → ∑ q, iv (VS c a q) * iv (VS c b q) = 1 := fun a b hab => by
    rw [← UU c hab, ← Equiv.sum_comp τ (fun q => iv (US c a q) * iv (US c b q))]
    exact Finset.sum_congr rfl fun q _ => by rw [VU, VU]
  have cast01 : ∀ (p : Prop) [Decidable p], ((iv p : ℕ) : ℝ) = 0 ∨ ((iv p : ℕ) : ℝ) = 1 := by
    intro p _
    by_cases h : p
    · right; rw [iv_t h]; norm_num
    · left; rw [iv_f h]; norm_num
  refine ⟨Pt K, inferInstance, inferInstance, fun p q => (iv (inc c p q) : ℝ),
    fun p => (iv (inc c p p) : ℝ), fun i p => (iv (S i p) : ℝ), ?_⟩
  constructor
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, hK]; ring
  · exact fun p q => cast01 _
  · exact fun p q => by rw [iv_congr (inc_symm c hcc p q)]
  · intro p; exact_mod_cast row c hcc hK p
  · intro p p'
    have := square c hcc hK p p'
    have h2 := congrArg (fun n : ℕ => (n : ℝ)) this
    push_cast at h2
    exact h2
  · exact fun p => rfl
  · exact fun i p => cast01 _
  · intro p
    have := congrArg (fun n : ℕ => (n : ℝ)) (lineh p)
    push_cast at this
    linarith
  · intro i p
    have := congrArg (fun n : ℕ => (n : ℝ)) (lineS i p)
    push_cast at this
    linarith
  · have h1 : ∑ p, iv (inc c p p) = s ^ 3 + 1 := by
      simp only [hhU]; exact card_U c hcc hcs hs hK h0
    exact_mod_cast h1
  · intro i; exact_mod_cast sumS i
  · intro i
    have h1 : ∑ p, iv (inc c p p) * iv (S i p) = 1 := by
      rcases i with i | i
      · simp only [hhU]; exact UU c (hg0 i).symm
      · simp only [hhV]; exact VV _ _ (hg0 _).symm
    exact_mod_cast h1
  · rintro (i | i) (i' | i') hne hl
    · have h1 : ∑ p, iv (S (.inl i) p) * iv (S (.inl i') p) = 1 :=
        UU c fun h => hne (by rw [g.injective (Subtype.ext h)])
      exact_mod_cast h1
    · simp at hl
    · simp at hl
    · have h1 : ∑ p, iv (S (.inr i) p) * iv (S (.inr i') p) = 1 :=
        VV _ _ fun h => hne (by
          rw [Fin.castLE_injective (by omega) (g.injective (Subtype.ext h))])
      exact_mod_cast h1
  · rintro (i | i) (i' | i') hl
    · simp at hl
    · have h1 : ∑ p, iv (S (.inl i) p) * iv (S (.inr i') p) ≤ (s + 1) ^ 2 :=
        UV c hcc hcs hs hK (hgf _) (hgf _) (hg0 _) (hg0 _)
      exact_mod_cast h1
    · have h1 : ∑ p, iv (S (.inr i) p) * iv (S (.inl i') p) ≤ (s + 1) ^ 2 := by
        refine le_trans (le_of_eq ?_) (UV c hcc hcs hs hK (hgf i') (hgf _) (hg0 i')
          (hg0 (Fin.castLE (by omega) i)))
        exact Finset.sum_congr rfl fun q _ => mul_comm _ _
      exact_mod_cast h1
    · simp at hl

end TA

#print axioms TA.exists_geo
