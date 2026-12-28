import DPM.Defs

/-! The gadget H = theta(2,2,3,3) and Lemma 1. -/
namespace DPM
open Finset

inductive HV | x | w | y1 | y2 | u1 | v1 | u2 | v2
  deriving DecidableEq

instance : Fintype HV :=
  ⟨{.x, .w, .y1, .y2, .u1, .v1, .u2, .v2}, by intro a; cases a <;> decide⟩

/-- The ten edges of the gadget, each in one direction. -/
def he : HV → HV → Bool
  | .x, .y1 | .w, .y1 | .x, .y2 | .w, .y2 => true
  | .x, .u1 | .u1, .v1 | .w, .v1 => true
  | .x, .u2 | .u2, .v2 | .w, .v2 => true
  | _, _ => false

def hadj (a b : HV) : Bool := he a b || he b a

/-- The branch vertices. -/
def big : HV → Bool
  | .x | .w => true
  | _ => false

/-- `f` in the paper. -/
def need (v : HV) : ℕ := if big v then 3 else 2

theorem card_le_two_of {α : Type*} (B : Finset α) (P Q : α → Prop)
    (h : ∀ p ∈ B, P p ∨ Q p) (hP : ∀ p ∈ B, ∀ q ∈ B, P p → P q → p = q)
    (hQ : ∀ p ∈ B, ∀ q ∈ B, Q p → Q q → p = q) : B.card ≤ 2 := by
  classical
  rw [← card_filter_add_card_filter_not (s := B) P]
  have h1 : (B.filter P).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact hP a ha.1 b hb.1 ha.2 hb.2
  have h2 : (B.filter (fun a => ¬ P a)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact hQ a ha.1 b hb.1 ((h a ha.1).resolve_left ha.2) ((h b hb.1).resolve_left hb.2)
  omega

variable {W : Type*} {R : W → W → Prop}

/-- Every element of `A` has at most one `R`-partner in `B`. -/
def Mt (R : W → W → Prop) (A B : Finset W) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, R a b → R a b' → b = b'

open Classical in
theorem yKill (hs : ∀ a b, R a b → R b a) (X Z Y : Finset W)
    (h1 : Mt R X Y) (h2 : Mt R Y X) (h3 : Mt R Z Y) (h4 : Mt R Y Z) (hY : 2 ≤ Y.card) :
    ((X ×ˢ Z).filter (fun p => ∀ y ∈ Y, R p.1 y ∨ R p.2 y)).card ≤ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hY
  apply card_le_two_of _ (fun p => R p.1 a ∧ R p.2 b) (fun p => R p.1 b ∧ R p.2 a)
  · rintro ⟨c, d⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨hc, hd⟩, h⟩ := hp
    have e1 := h a ha
    have e2 := h b hb
    have e3 : R c a → R c b → False := fun p q => hab (h1 c hc a ha b hb p q)
    have e4 : R d a → R d b → False := fun p q => hab (h3 d hd a ha b hb p q)
    tauto
  · rintro ⟨c, d⟩ hp ⟨c', d'⟩ hq h h'
    simp only [mem_filter, mem_product] at hp hq h h'
    rw [h2 a ha c hp.1.1 c' hq.1.1 (hs _ _ h.1) (hs _ _ h'.1),
      h4 b hb d hp.1.2 d' hq.1.2 (hs _ _ h.2) (hs _ _ h'.2)]
  · rintro ⟨c, d⟩ hp ⟨c', d'⟩ hq h h'
    simp only [mem_filter, mem_product] at hp hq h h'
    rw [h2 b hb c hp.1.1 c' hq.1.1 (hs _ _ h.1) (hs _ _ h'.1),
      h4 a ha d hp.1.2 d' hq.1.2 (hs _ _ h.2) (hs _ _ h'.2)]

open Classical in
theorem pathKill (hs : ∀ a b, R a b → R b a) (X Z U V : Finset W)
    (h1 : Mt R X U) (h2 : Mt R U X) (h3 : Mt R U V) (h4 : Mt R V U) (h5 : Mt R Z V)
    (h6 : Mt R V Z) (hU : 2 ≤ U.card) (hV : 2 ≤ V.card) :
    ((X ×ˢ Z).filter (fun p => ∀ u ∈ U, ∀ v ∈ V, R p.1 u ∨ R u v ∨ R p.2 v)).card ≤ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hU
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hV
  have key : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ X, ∀ d ∈ Z, ∀ c' ∈ X, ∀ d' ∈ Z,
      (R c b ∧ (R a i ∧ R d j ∨ R a j ∧ R d i)) →
      (R c' b ∧ (R a i ∧ R d' j ∨ R a j ∧ R d' i)) → (c, d) = (c', d') := by
    intro a ha b hb c hc d hd c' hc' d' hd' h h'
    have hcc := h2 b hb c hc c' hc' (hs _ _ h.1) (hs _ _ h'.1)
    have hdd : d = d' := by
      rcases h.2 with h | h <;> rcases h'.2 with h' | h'
      · exact h6 j hj d hd d' hd' (hs _ _ h.2) (hs _ _ h'.2)
      · exact absurd (h3 a ha i hi j hj h.1 h'.1) hij
      · exact absurd (h3 a ha i hi j hj h'.1 h.1) hij
      · exact h6 i hi d hd d' hd' (hs _ _ h.2) (hs _ _ h'.2)
    rw [hcc, hdd]
  apply card_le_two_of _ (fun p => R p.1 b ∧ (R a i ∧ R p.2 j ∨ R a j ∧ R p.2 i))
    (fun p => R p.1 a ∧ (R b i ∧ R p.2 j ∨ R b j ∧ R p.2 i))
  · rintro ⟨c, d⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨hc, hd⟩, h⟩ := hp
    have e1 := h a ha i hi
    have e2 := h a ha j hj
    have e3 := h b hb i hi
    have e4 := h b hb j hj
    have f1 : R c a → R c b → False := fun p q => hab (h1 c hc a ha b hb p q)
    have f2 : R d i → R d j → False := fun p q => hij (h5 d hd i hi j hj p q)
    have f3 : R a i → R a j → False := fun p q => hij (h3 a ha i hi j hj p q)
    have f4 : R b i → R b j → False := fun p q => hij (h3 b hb i hi j hj p q)
    have f5 : R a i → R b i → False := fun p q => hab (h4 i hi a ha b hb (hs _ _ p) (hs _ _ q))
    have f6 : R a j → R b j → False := fun p q => hab (h4 j hj a ha b hb (hs _ _ p) (hs _ _ q))
    by_cases ca : R c a
    · have cb := f1 ca
      refine Or.inr ⟨ca, ?_⟩
      rcases e3.resolve_left cb with x | x <;> rcases e4.resolve_left cb with y | y
      · exact (f4 x y).elim
      · exact Or.inl ⟨x, y⟩
      · exact Or.inr ⟨y, x⟩
      · exact (f2 x y).elim
    · by_cases cb : R c b
      · refine Or.inl ⟨cb, ?_⟩
        rcases e1.resolve_left ca with x | x <;> rcases e2.resolve_left ca with y | y
        · exact (f3 x y).elim
        · exact Or.inl ⟨x, y⟩
        · exact Or.inr ⟨y, x⟩
        · exact (f2 x y).elim
      · by_cases di : R d i
        · exact (f6 ((e2.resolve_left ca).resolve_right (f2 di))
            ((e4.resolve_left cb).resolve_right (f2 di))).elim
        · exact (f5 ((e1.resolve_left ca).resolve_right di)
            ((e3.resolve_left cb).resolve_right di)).elim
  · rintro ⟨c, d⟩ hp ⟨c', d'⟩ hq h h'
    simp only [mem_filter, mem_product] at hp hq h h'
    exact key a ha b hb c hp.1.1 d hp.1.2 c' hq.1.1 d' hq.1.2 h h'
  · rintro ⟨c, d⟩ hp ⟨c', d'⟩ hq h h'
    simp only [mem_filter, mem_product] at hp hq h h'
    exact key b hb a ha c hp.1.1 d hp.1.2 c' hq.1.1 d' hq.1.2 h h'

/-- **Lemma 1.** -/
theorem lemma1 (hs : ∀ a b, R a b → R b a) (F : HV → Finset W)
    (hF : ∀ v, need v ≤ (F v).card) (hM : ∀ a b, hadj a b = true → Mt R (F a) (F b)) :
    ∃ s : HV → W, (∀ v, s v ∈ F v) ∧ ∀ a b, hadj a b = true → ¬ R (s a) (s b) := by
  classical
  have k1 := yKill hs (F .x) (F .w) (F .y1) (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl)
    (hF .y1)
  have k2 := yKill hs (F .x) (F .w) (F .y2) (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl)
    (hF .y2)
  have k3 := pathKill hs (F .x) (F .w) (F .u1) (F .v1) (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl)
    (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl) (hF .u1) (hF .v1)
  have k4 := pathKill hs (F .x) (F .w) (F .u2) (F .v2) (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl)
    (hM _ _ rfl) (hM _ _ rfl) (hM _ _ rfl) (hF .u2) (hF .v2)
  have h9 : 9 ≤ (F .x ×ˢ F .w).card := by
    rw [card_product]
    exact Nat.mul_le_mul (hF .x) (hF .w)
  set B := F .x ×ˢ F .w
  set B1 := B.filter (fun p => ∀ y ∈ F .y1, R p.1 y ∨ R p.2 y)
  set B2 := B.filter (fun p => ∀ y ∈ F .y2, R p.1 y ∨ R p.2 y)
  set B3 := B.filter (fun p => ∀ u ∈ F .u1, ∀ v ∈ F .v1, R p.1 u ∨ R u v ∨ R p.2 v)
  set B4 := B.filter (fun p => ∀ u ∈ F .u2, ∀ v ∈ F .v2, R p.1 u ∨ R u v ∨ R p.2 v)
  have hlt : ((B1 ∪ B2) ∪ (B3 ∪ B4)).card < B.card := by
    have := card_union_le (B1 ∪ B2) (B3 ∪ B4)
    have := card_union_le B1 B2
    have := card_union_le B3 B4
    omega
  obtain ⟨⟨c, d⟩, hp, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at hn
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
  have hcd := mem_product.1 hp
  have g1 : ¬ ∀ y ∈ F .y1, R c y ∨ R d y := fun h => n1 (mem_filter.2 ⟨hp, h⟩)
  have g2 : ¬ ∀ y ∈ F .y2, R c y ∨ R d y := fun h => n2 (mem_filter.2 ⟨hp, h⟩)
  have g3 : ¬ ∀ u ∈ F .u1, ∀ v ∈ F .v1, R c u ∨ R u v ∨ R d v := fun h => n3 (mem_filter.2 ⟨hp, h⟩)
  have g4 : ¬ ∀ u ∈ F .u2, ∀ v ∈ F .v2, R c u ∨ R u v ∨ R d v := fun h => n4 (mem_filter.2 ⟨hp, h⟩)
  push Not at g1 g2 g3 g4
  obtain ⟨p1, hp1, a1, a2⟩ := g1
  obtain ⟨p2, hp2, a3, a4⟩ := g2
  obtain ⟨p3, hp3, p4, hp4, a5, a6, a7⟩ := g3
  obtain ⟨p5, hp5, p6, hp6, a8, a9, a10⟩ := g4
  let s : HV → W := fun v => match v with
    | .x => c
    | .w => d
    | .y1 => p1
    | .y2 => p2
    | .u1 => p3
    | .v1 => p4
    | .u2 => p5
    | .v2 => p6
  refine ⟨s, ?_, ?_⟩
  · intro v
    cases v <;> first | exact hcd.1 | exact hcd.2 | assumption
  · intro a b h
    cases a <;> cases b <;>
      first
      | exact absurd h (by decide)
      | assumption
      | exact fun e => absurd (hs _ _ e) (by assumption)

end DPM
