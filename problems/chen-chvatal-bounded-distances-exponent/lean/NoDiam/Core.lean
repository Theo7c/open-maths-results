import Mathlib.Algebra.Order.Chebyshev
import NoDiam.Descent

/-! # Steps 2 to 5: the counting argument, with weights instead of cutting classes into pieces -/

open Finset

namespace NoDiam

open CCExt

universe u
variable {V : Type u} [MetricSpace V] [Fintype V]

/-- Inequality (1) of the written proof: no line has more than `3 √M` disjoint generators. -/
lemma matchBound {D : Finset ℝ} (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) {k : ℕ} (hk : 1 ≤ k)
    (hDk : D.card ≤ k) {v : ℝ} (hv : (k : ℝ) ≤ v) (hm : ((lines V).ncard : ℝ) ≤ v ^ 2)
    {X : Finset V} {l : ℝ} (hl : 0 < l) (hX : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * l) :
    MatchBound X l (3 * v) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hq : (2 * D.card + 2 : ℝ) ≤ 3 * v
  · exact cor4 hD hm (by linarith) (by ring) hq hl hX
  · -- only possible for `k = 1`; take the smallest admissible value instead
    intro L M hM
    by_contra hc
    push Not at hc hq
    have h1 : 3 * k < M.card := by
      have : ((3 * k : ℕ) : ℝ) < M.card := by push_cast; linarith
      exact_mod_cast this
    have h2 : (2 * D.card + 2 : ℝ) ≤ M.card := by
      have : 2 * D.card + 2 ≤ M.card := by omega
      exact_mod_cast this
    have hDk' : (D.card : ℝ) ≤ k := by exact_mod_cast hDk
    set q : ℝ := 2 * D.card + 2 with hqdef
    -- `cor4` with `q` needs `lines ≤ q^2 / 9`, which holds since `3 v < q`
    have h3 : MatchBound X l q :=
      cor4 (m := q ^ 2 / 9) hD (by nlinarith) (by positivity) (by ring) le_rfl hl hX
    -- so `M` has exactly `2|D|+2` members, and Lemma 3 is applied to it directly
    have h4 := h3 L M hM
    have h5 : (M.card : ℝ) = q := le_antisymm h4 h2
    have h6 : (3 * k + 1 : ℝ) ≤ M.card := by exact_mod_cast h1
    have h7 : (k : ℝ) ≤ 1 := by linarith
    have h8 : (M.card : ℝ) ≤ 4 := by linarith
    -- `k = 1`, `|M| = 4 > 3 v`, `lines ≤ v^2 < 16/9`, but Lemma 3 gives at least 6 lines
    let p : M → Bool → V := fun e s => if s then e.1.2 else e.1.1
    have hp : ∀ e s, p e s ∈ X := by
      intro e s
      obtain ⟨h1, h2, _⟩ := hM.edge e.1 e.2
      cases s <;> simp [p, h1, h2]
    have hF : Family p l L := by
      refine ⟨hl, ?_, ?_, ?_, fun i j s t => hX _ (hp i s) _ (hp j t)⟩
      · intro e; simpa [p] using (hM.edge e.1 e.2).2.2.1
      · intro e; simpa [p] using (hM.edge e.1 e.2).2.2.2
      · intro e f hef s t
        obtain ⟨h1, h2, h3, h4⟩ := hM.disj e.1 e.2 f.1 f.2 (fun h => hef (Subtype.ext h))
        cases s <;> cases t <;> simp [p, h1, h2, h3, h4]
    have h9 := lemma3 hF hD (by rw [Fintype.card_coe]; omega)
    rw [Fintype.card_coe] at h9
    have h10 : 4 ≤ M.card := by omega
    have h11 : 4 * 3 ≤ M.card * (M.card - 1) := Nat.mul_le_mul h10 (by omega)
    have h12 : 6 ≤ (lines V).ncard := by omega
    have h12 : (6 : ℝ) ≤ (lines V).ncard := by exact_mod_cast h12
    nlinarith

/-- Points of `X` at distance more than `d` from `c`: the neighbours of `c` in `H`. -/
noncomputable def far (X : Finset V) (d : ℝ) (c : V) : Finset V :=
  open Classical in X.filter fun x => d < dist x c

lemma mem_far {X : Finset V} {d : ℝ} {c x : V} : x ∈ far X d c ↔ x ∈ X ∧ d < dist x c := by
  simp [far]

/-- Step 2: the pairs longer than `d` are rare. -/
lemma far_sum {D : Finset ℝ} {X : Finset V} {d q m : ℝ} {k : ℕ}
    (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) (hDk : D.card ≤ k) (hd : 0 < d)
    (hX : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * d) (hq : ∀ l, d ≤ l → MatchBound X l q)
    (hq0 : 0 ≤ q) (hm : ((lines V).ncard : ℝ) ≤ m) :
    ∑ c ∈ X, ((far X d c).card : ℝ) ≤ k * (4 * q * m) := by
  classical
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hne : ∀ c x, x ∈ far X d c → x ≠ c := by
    rintro c x hx rfl
    have := (mem_far.1 hx).2
    rw [dist_self] at this; linarith
  have h1 : ((X.sigma fun c => far X d c).card : ℝ) ≤ (D.filter (d < ·)).card * (4 * q * m) := by
    apply card_le_real (f := fun y => dist y.2 y.1)
    · intro y hy
      have hy := (mem_sigma.1 hy).2
      exact mem_filter.2 ⟨hD _ _ (hne _ _ hy), (mem_far.1 hy).2⟩
    · intro e he
      have hde := (mem_filter.1 he).2
      refine le_trans ?_ (cor5 hd hde hX (hq e hde.le) hq0 hm)
      have : ((X.sigma fun c => far X d c).filter fun y => dist y.2 y.1 = e).card ≤
          (pairsAt X e).card := by
        apply card_le_card_of_injOn (fun y => (y.2, y.1))
        · intro y hy
          obtain ⟨y1, y2⟩ := mem_filter.1 hy
          obtain ⟨y3, y4⟩ := mem_sigma.1 y1
          exact mem_pairsAt.2 ⟨(mem_far.1 y4).1, y3, y2⟩
        · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hy
          simp only [Prod.mk.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy; rfl
      exact_mod_cast this
  rw [card_sigma] at h1
  push_cast at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (card_filter_le _ _).trans hDk

/-- Pairs `(b, a)` at distance `d` with `a` in a class of size at least `s` at `b`. -/
noncomputable def large (X : Finset V) (d s : ℝ) : Finset (V × V) :=
  open Classical in (pairsAt X d).filter fun e => s ≤ (cls X d e.1 e.2).card

lemma mem_large {X : Finset V} {d s : ℝ} {e : V × V} :
    e ∈ large X d s ↔ e ∈ pairsAt X d ∧ s ≤ (cls X d e.1 e.2).card := by
  simp [large]

/-- Step 3. (The argument of `CCExt.large_classes`, without its hypothesis on every point.) -/
lemma large_card {X : Finset V} {d q m s : ℝ} (hd : 0 < d) (hq : MatchBound X d q)
    (hq0 : 0 ≤ q) (hm : ((lines V).ncard : ℝ) ≤ m) (hs0 : 0 ≤ s) :
    ((pairsAt X d).card : ℝ) / 2 - 2 * m * q * s ≤ (large X d s).card := by
  classical
  choose K hK hcov using exists_cover hq hd
  set E := pairsAt X d with hE
  have hne : ∀ e ∈ E, e.1 ≠ e.2 := by
    intro e he h
    have := (mem_pairsAt.1 he).2.2
    rw [h, dist_self] at this; linarith
  set E1 := E.filter fun e => e.1 ∈ K (line e.1 e.2) with hE1
  have hhalf : E.card ≤ E1.card + E1.card := by
    have : E ⊆ E1 ∪ E1.image Prod.swap := by
      intro e he
      obtain ⟨h1, h2, h3⟩ := mem_pairsAt.1 he
      rcases hcov _ e.1 h1 e.2 h2 h3 rfl with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
      · apply mem_union_right
        refine mem_image.2 ⟨e.swap, mem_filter.2 ⟨mem_pairsAt.2 ⟨h2, h1, ?_⟩, ?_⟩, by simp⟩
        · rw [Prod.fst_swap, Prod.snd_swap, dist_comm]; exact h3
        · rw [Prod.fst_swap, Prod.snd_swap, line_comm]; exact h
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hsmall : ((E1.filter fun e => ¬ s ≤ (cls X d e.1 e.2).card).card : ℝ) ≤
      (linesF V).card * (2 * q * s) := by
    apply card_le_real (f := fun e : V × V => line e.1 e.2)
    · intro e he
      exact mem_linesF (hne e (mem_filter.1 (mem_filter.1 he).1).1)
    · intro L _
      refine (card_le_real (t := K L) (f := fun e : V × V => e.1) (c := s) ?_ ?_).trans ?_
      · intro e he
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        have := (mem_filter.1 (mem_filter.1 h1).1).2
        rwa [h2] at this
      · intro b _
        set F := ((E1.filter fun e => ¬ s ≤ (cls X d e.1 e.2).card).filter
          fun e => line e.1 e.2 = L).filter fun e => e.1 = b with hF
        rcases F.eq_empty_or_nonempty with h0 | ⟨f, hf⟩
        · rw [h0]; simpa using hs0
        · have hf' := hf
          simp only [hF, mem_filter, not_le] at hf'
          obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := hf'
          have : F.card ≤ (cls X d f.1 f.2).card := by
            apply card_le_card_of_injOn Prod.snd
            · intro e he
              have he' : e ∈ F := he
              simp only [hF, hE1, mem_filter] at he'
              obtain ⟨⟨⟨⟨k1, _⟩, _⟩, k2⟩, k3⟩ := he'
              obtain ⟨k4, k5, k6⟩ := mem_pairsAt.1 k1
              refine mem_cls.2 ⟨k5, ?_, ?_⟩
              · rw [h3, ← k3]; exact k6
              · rw [h2, h3, ← k3]; exact k2
            · intro e he g hg heg
              have k1 := (mem_filter.1 he).2
              have k2 := (mem_filter.1 hg).2
              exact Prod.ext (k1.trans k2.symm) heg
          have : (F.card : ℝ) ≤ (cls X d f.1 f.2).card := by exact_mod_cast this
          linarith
      · exact mul_le_mul_of_nonneg_right (hK L) hs0
  have hsplit := card_filter_add_card_filter_not (s := E1)
    (fun e => s ≤ ((cls X d e.1 e.2).card : ℝ))
  have hsplit : (((E1.filter fun e => s ≤ (cls X d e.1 e.2).card).card : ℝ)) +
      (E1.filter fun e => ¬ s ≤ (cls X d e.1 e.2).card).card = E1.card := by
    exact_mod_cast hsplit
  have hhalf : (E.card : ℝ) ≤ E1.card + E1.card := by exact_mod_cast hhalf
  have hsub : ((E1.filter fun e => s ≤ (cls X d e.1 e.2).card).card : ℝ) ≤
      (large X d s).card := by
    have : (E1.filter fun e => s ≤ ((cls X d e.1 e.2).card : ℝ)).card ≤ (large X d s).card := by
      apply card_le_card
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_large.2 ⟨(mem_filter.1 h1).1, h2⟩
    exact_mod_cast this
  rw [card_linesF] at hsmall
  have : ((lines V).ncard : ℝ) * (2 * q * s) ≤ m * (2 * q * s) := by gcongr
  linarith

/-- The line through two points of a class meets the class only in these two points. -/
lemma cls_meet {X : Finset V} {d : ℝ} (hd : 0 < d) {b c c' x : V} (h3 : dist b c = d)
    (h4 : dist b c' = d) (h5 : c ≠ c') (h6 : line b c' = line b c) (hx : x ∈ cls X d b c)
    (hxM : x ∈ line c c') : x = c ∨ x = c' := by
  obtain ⟨_, x2, x3⟩ := mem_cls.1 hx
  by_contra hc
  push Not at hc
  have d1 := two_gen hd h3 x2 x3.symm hc.1.symm
  have d2 := two_gen hd h4 x2 (h6.trans x3.symm) hc.2.symm
  rw [mem_line, d1, d2, two_gen hd h3 h4 h6.symm h5] at hxM
  rcases hxM with h | h | h <;> linarith

/-- Triples `((b, c), c')` with `c ≠ c'` in one large class at `b`. -/
noncomputable def triples (X : Finset V) (d s : ℝ) : Finset ((_ : V × V) × V) :=
  open Classical in (large X d s).sigma fun e => (cls X d e.1 e.2).erase e.2

lemma mem_triples {X : Finset V} {d s : ℝ} {x : (_ : V × V) × V} (hx : x ∈ triples X d s) :
    x.1.1 ∈ X ∧ x.1.2 ∈ X ∧ x.2 ∈ X ∧ dist x.1.1 x.1.2 = d ∧ dist x.1.1 x.2 = d ∧
      x.1.2 ≠ x.2 ∧ line x.1.1 x.2 = line x.1.1 x.1.2 ∧ s ≤ (cls X d x.1.1 x.1.2).card := by
  classical
  simp only [triples] at hx
  obtain ⟨h1, h2⟩ := mem_sigma.1 hx
  obtain ⟨h3, h4⟩ := mem_large.1 h1
  obtain ⟨h5, h6, h7⟩ := mem_pairsAt.1 h3
  obtain ⟨h8, h9⟩ := mem_erase.1 h2
  obtain ⟨h10, h11, h12⟩ := mem_cls.1 h9
  exact ⟨h5, h6, h10, h7, h11, h8.symm, h12, h4⟩

lemma triples_mk {X : Finset V} {d s : ℝ} {b c c' : V} (hb : b ∈ X) (hc : c ∈ X) (hc' : c' ∈ X)
    (h1 : dist b c = d) (h2 : dist b c' = d) (hne : c ≠ c') (hL : line b c' = line b c)
    (hs : s ≤ (cls X d b c).card) : (⟨(b, c), c'⟩ : (_ : V × V) × V) ∈ triples X d s := by
  classical
  simp only [triples]
  exact mem_sigma.2 ⟨mem_large.2 ⟨mem_pairsAt.2 ⟨hb, hc, h1⟩, hs⟩,
    mem_erase.2 ⟨hne.symm, mem_cls.2 ⟨hc', h2, hL⟩⟩⟩

lemma cls_eq {X : Finset V} {d : ℝ} {b c c' : V} (hL : line b c' = line b c) :
    cls X d b c' = cls X d b c := by
  ext x; rw [mem_cls, mem_cls, hL]

/-- The key `(b, line c c')` of a triple. -/
def key (x : (_ : V × V) × V) : V × Set V := (x.1.1, line x.1.2 x.2)

/-- The weight `1 / (|class| - 1)` of a triple. -/
noncomputable def wt (X : Finset V) (d : ℝ) (x : (_ : V × V) × V) : ℝ :=
  1 / ((cls X d x.1.1 x.1.2).card - 1)

/-- The union of the classes of the triples with key `y`, minus the line of the key. -/
noncomputable def uni (X : Finset V) (d s : ℝ) (y : V × Set V) : Finset V :=
  open Classical in X.filter fun v => v ∉ y.2 ∧
    ∃ x ∈ triples X d s, key x = y ∧ v ∈ cls X d x.1.1 x.1.2

lemma mem_uni {X : Finset V} {d s : ℝ} {y : V × Set V} {v : V} :
    v ∈ uni X d s y ↔ v ∈ X ∧ v ∉ y.2 ∧
      ∃ x ∈ triples X d s, key x = y ∧ v ∈ cls X d x.1.1 x.1.2 := by
  simp [uni]

/-- Step 5, key claim: every point of the union is far from `c` or from `c'`. -/
lemma uni_upper {X : Finset V} {d s : ℝ} (hd : 0 < d) {x : (_ : V × V) × V}
    (hx : x ∈ triples X d s) :
    ((uni X d s (key x)).card : ℝ) ≤ (far X d x.1.2).card + (far X d x.2).card := by
  classical
  obtain ⟨_, _, _, h3, h4, h5, h6, _⟩ := mem_triples hx
  have hcc := two_gen hd h3 h4 h6.symm h5
  have hsub : uni X d s (key x) ⊆ far X d x.1.2 ∪ far X d x.2 := by
    intro v hv
    obtain ⟨v1, v2, _⟩ := mem_uni.1 hv
    by_contra hc
    rw [mem_union, not_or, mem_far, mem_far] at hc
    obtain ⟨c1, c2⟩ := hc
    have c1 : dist v x.1.2 ≤ d := by by_contra h; exact c1 ⟨v1, not_le.1 h⟩
    have c2 : dist v x.2 ≤ d := by by_contra h; exact c2 ⟨v1, not_le.1 h⟩
    have tri := dist_triangle_left x.1.2 x.2 v
    apply v2
    change v ∈ line x.1.2 x.2
    rw [mem_line, dist_comm x.1.2 v, dist_comm x.2 v, hcc]
    left; linarith
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

/-- Step 5: the union is large. -/
lemma uni_lower {X : Finset V} {d s : ℝ} (hd : 0 < d) (y : V × Set V)
    [DecidablePred fun x : (_ : V × V) × V => key x = y] :
    (((triples X d s).filter fun x => key x = y).card : ℝ) * (s - 2) ≤
      2 * (uni X d s y).card := by
  classical
  set R := (triples X d s).filter fun x => key x = y with hR
  have hRm : ∀ r ∈ R, r ∈ triples X d s ∧ r.1.1 = y.1 ∧ line r.1.2 r.2 = y.2 := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_filter.1 hr
    exact ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  let W : Finset ((_ : (_ : V × V) × V) × V) :=
    R.sigma fun r => (cls X d r.1.1 r.1.2).filter fun x => x ∉ y.2
  have w1 : (R.card : ℝ) * (s - 2) ≤ W.card := by
    rw [card_sigma]; push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨r1, _, r3⟩ := hRm r hr
    obtain ⟨_, _, _, h3, h4, h5, h6, h7⟩ := mem_triples r1
    have h1 : cls X d r.1.1 r.1.2 ⊆
        ((cls X d r.1.1 r.1.2).filter fun x => x ∉ y.2) ∪ {r.1.2, r.2} := by
      intro x hx
      by_cases h : x ∈ y.2
      · apply mem_union_right
        rw [← r3] at h
        rcases cls_meet hd h3 h4 h5 h6 hx h with h | h <;> simp [h]
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_le_two _))
    have h2 : ((cls X d r.1.1 r.1.2).card : ℝ) ≤
        ((cls X d r.1.1 r.1.2).filter fun x => x ∉ y.2).card + 2 := by exact_mod_cast h2
    linarith
  have w2 : (W.card : ℝ) ≤ (uni X d s y).card * 2 := by
    apply card_le_real (f := fun x => x.2)
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_sigma.1 hx
      obtain ⟨h2, h3⟩ := mem_filter.1 h2
      obtain ⟨h4, h5⟩ := mem_filter.1 h1
      exact mem_uni.2 ⟨(mem_cls.1 h2).1, h3, x.1, h4, h5, h2⟩
    · intro v _
      set F := W.filter fun x => x.2 = v with hF
      rcases F.eq_empty_or_nonempty with h0 | ⟨⟨⟨⟨b, c⟩, c'⟩, v'⟩, hf⟩
      · rw [h0]; simp
      · have key' : F ⊆ {⟨⟨(b, c), c'⟩, v⟩, ⟨⟨(b, c'), c⟩, v⟩} := by
          rintro ⟨⟨⟨b₂, a⟩, a'⟩, v₂⟩ hg
          obtain ⟨f1, f2⟩ := mem_filter.1 hf
          obtain ⟨g1, g2⟩ := mem_filter.1 hg
          obtain ⟨f3, f4⟩ := mem_sigma.1 f1
          obtain ⟨g3, g4⟩ := mem_sigma.1 g1
          have f5 := mem_cls.1 (mem_filter.1 f4).1
          have g5 := mem_cls.1 (mem_filter.1 g4).1
          obtain ⟨p1, p2, p3⟩ := hRm _ f3
          obtain ⟨q1, q2, q3⟩ := hRm _ g3
          obtain ⟨_, _, _, a3, a4, a5, a6, _⟩ := mem_triples p1
          obtain ⟨_, b1, b2, b3, b4, b5, b6, _⟩ := mem_triples q1
          simp only at *
          subst f2; subst g2
          have hb : b₂ = b := q2.trans p2.symm
          subst hb
          have hL : line b₂ a = line b₂ c := g5.2.2.symm.trans f5.2.2
          have n1 : a ∈ line c c' := by rw [p3, ← q3]; exact left_mem _ _
          have n2 : a' ∈ line c c' := by rw [p3, ← q3]; exact right_mem _ _
          have m1 := cls_meet hd a3 a4 a5 a6 (mem_cls.2 ⟨b1, b3, hL⟩) n1
          have m2 := cls_meet hd a3 a4 a5 a6 (mem_cls.2 ⟨b2, b4, b6.trans hL⟩) n2
          rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
          · exact absurd rfl b5
          · simp
          · simp
          · exact absurd rfl b5
        have := (card_le_card key').trans card_le_two
        exact_mod_cast this
  linarith

/-- Steps 4 and 5 together. -/
lemma count {X : Finset V} {d m s : ℝ} (hd : 0 < d) (hs : 4 ≤ s)
    (hm : ((lines V).ncard : ℝ) ≤ m) :
    ((large X d s).card : ℝ) ^ 2 * ((s - 1) * (s - 2)) ≤
      4 * (X.card : ℝ) ^ 2 * m * ∑ c ∈ X, ((far X d c).card : ℝ) := by
  classical
  set T := triples X d s with hT
  set Y := X ×ˢ linesF V with hY
  set w := wt X d with hw
  set A : ℝ := (s - 1) * (s - 2) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  have hmaps : ∀ x ∈ T, key x ∈ Y := by
    intro x hx
    obtain ⟨h1, _, _, _, _, h5, _⟩ := mem_triples hx
    exact mem_product.2 ⟨h1, mem_linesF h5⟩
  have hwb : ∀ x ∈ T, 0 ≤ w x ∧ (s - 1) * w x ≤ 1 := by
    intro x hx
    obtain ⟨_, _, _, _, _, _, _, h7⟩ := mem_triples hx
    have h0 : (0 : ℝ) < (cls X d x.1.1 x.1.2).card - 1 := by linarith
    refine ⟨by simp only [hw, wt]; positivity, ?_⟩
    simp only [hw, wt]
    rw [mul_one_div, div_le_one h0]; linarith
  -- a sum over triples of a function of `(b, c)`
  have hsum : ∀ g : V × V → ℝ, ∑ x ∈ T, w x * g x.1 = ∑ e ∈ large X d s, g e := by
    intro g
    rw [hT]; simp only [triples]
    rw [sum_sigma]
    apply sum_congr rfl
    intro e he
    obtain ⟨h1, h2⟩ := mem_large.1 he
    obtain ⟨_, h3, h4⟩ := mem_pairsAt.1 h1
    have h5 := card_erase_add_one (mem_cls.2 ⟨h3, h4, rfl⟩ : e.2 ∈ cls X d e.1 e.2)
    have h5 : (((cls X d e.1 e.2).erase e.2).card : ℝ) = (cls X d e.1 e.2).card - 1 := by
      have : (((cls X d e.1 e.2).erase e.2).card : ℝ) + 1 = (cls X d e.1 e.2).card := by
        exact_mod_cast h5
      linarith
    have h0 : ((cls X d e.1 e.2).card : ℝ) - 1 ≠ 0 := by
      have : (0 : ℝ) < (cls X d e.1 e.2).card - 1 := by linarith
      exact this.ne'
    simp only [hw, wt]
    rw [sum_const, nsmul_eq_mul, h5]
    field_simp
  -- symmetry in `c`, `c'`
  have hsymm : ∑ x ∈ T, w x * ((far X d x.2).card : ℝ) =
      ∑ x ∈ T, w x * ((far X d x.1.2).card : ℝ) := by
    let σ : ((_ : V × V) × V) → ((_ : V × V) × V) := fun x => ⟨(x.1.1, x.2), x.1.2⟩
    have hσ : ∀ x ∈ T, σ x ∈ T := by
      intro x hx
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := mem_triples hx
      exact triples_mk h1 h3 h2 h5 h4 h6.symm h7.symm (by rw [cls_eq h7]; exact h8)
    refine sum_nbij' σ σ hσ hσ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro x hx
    obtain ⟨_, _, _, _, _, _, h7, _⟩ := mem_triples hx
    simp only [σ, hw, wt, cls_eq h7]
  let S : V × Set V → ℝ := fun y => ∑ x ∈ T with key x = y, w x
  have hS0 : ∀ y, 0 ≤ S y := fun y => sum_nonneg fun x hx => (hwb x (mem_filter.1 hx).1).1
  have hStot : ∑ y ∈ Y, S y = (large X d s).card := by
    have h1 := hsum fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1
    rw [← h1]
    exact sum_fiberwise_of_maps_to hmaps _
  have hlow : ∀ y, A * S y ≤ 2 * (uni X d s y).card := by
    intro y
    have h1 : (s - 1) * S y ≤ ((T.filter fun x => key x = y).card : ℝ) := by
      simp only [S]
      rw [mul_sum, ← nsmul_one, ← sum_const]
      exact sum_le_sum fun x hx => (hwb x (mem_filter.1 hx).1).2
    have h2 := uni_lower (X := X) (s := s) hd y
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ s - 2)
    calc A * S y = (s - 1) * S y * (s - 2) := by rw [hA]; ring
      _ ≤ _ := h3.trans h2
  have hup : ∑ y ∈ Y, S y * ((uni X d s y).card : ℝ) ≤
      2 * ∑ x ∈ T, w x * ((far X d x.1.2).card : ℝ) := by
    calc ∑ y ∈ Y, S y * ((uni X d s y).card : ℝ)
        = ∑ y ∈ Y, ∑ x ∈ T with key x = y, w x * ((uni X d s (key x)).card : ℝ) := by
          apply sum_congr rfl
          intro y _
          simp only [S]
          rw [sum_mul]
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.1 hx).2]
      _ = ∑ x ∈ T, w x * ((uni X d s (key x)).card : ℝ) := sum_fiberwise_of_maps_to hmaps _
      _ ≤ ∑ x ∈ T, (w x * ((far X d x.1.2).card : ℝ) + w x * ((far X d x.2).card : ℝ)) := by
          apply sum_le_sum
          intro x hx
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (uni_upper hd hx) (hwb x hx).1
      _ = _ := by rw [sum_add_distrib, hsymm]; ring
  have hfar : ∑ x ∈ T, w x * ((far X d x.1.2).card : ℝ) ≤
      X.card * ∑ c ∈ X, ((far X d c).card : ℝ) := by
    rw [hsum fun e => ((far X d e.2).card : ℝ)]
    calc _ ≤ ∑ e ∈ X ×ˢ X, ((far X d e.2).card : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro e he
            obtain ⟨h1, h2, _⟩ := mem_pairsAt.1 (mem_large.1 he).1
            exact mem_product.2 ⟨h1, h2⟩
          · intro _ _ _; positivity
      _ = _ := by rw [sum_product]; simp only [sum_const, nsmul_eq_mul]
  have hcs : ((large X d s).card : ℝ) ^ 2 ≤ X.card * m * ∑ y ∈ Y, S y ^ 2 := by
    rw [← hStot]
    refine (sq_sum_le_card_mul_sum_sq (s := Y) (f := S)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [hY, card_product, card_linesF]; push_cast
    gcongr
  have hsq : A * ∑ y ∈ Y, S y ^ 2 ≤ 2 * ∑ y ∈ Y, S y * ((uni X d s y).card : ℝ) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro y _
    have := mul_le_mul_of_nonneg_left (hlow y) (hS0 y)
    linarith
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hXm : 0 ≤ (X.card : ℝ) * m := by positivity
  calc ((large X d s).card : ℝ) ^ 2 * A
      ≤ X.card * m * (∑ y ∈ Y, S y ^ 2) * A := mul_le_mul_of_nonneg_right hcs hA0
    _ = X.card * m * (A * ∑ y ∈ Y, S y ^ 2) := by ring
    _ ≤ X.card * m * (4 * (X.card * ∑ c ∈ X, ((far X d c).card : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hXm
    _ = _ := by ring

/-- The finite inequality behind (2): `N^6 ≤ 10^10 k M^(11/2)`, with `v = √M`. -/
lemma core {D : Finset ℝ} (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) {k : ℕ} (hk : 1 ≤ k)
    (hDk : D.card ≤ k) {v : ℝ} (hv : (k : ℝ) ≤ v) (hm : ((lines V).ncard : ℝ) ≤ v ^ 2)
    {X : Finset V} {d : ℝ} (hd : 0 < d) (hX : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * d)
    (hhalf : 2 * ((low X d).card : ℝ) ≤ X.card * (X.card - 1)) :
    (X.card : ℝ) ^ 6 ≤ 10 ^ 10 * k * v ^ 11 := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv1 : 1 ≤ v := hk1.trans hv
  have hv0 : 0 < v := by linarith
  set N : ℝ := (X.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hkv : 0 < (k : ℝ) * v ^ 11 := by positivity
  -- small `N`
  by_cases h8 : N < 8
  · have h1 : N ^ 6 ≤ 8 ^ 6 := pow_le_pow_left₀ hN0 h8.le 6
    have h2 : 1 ≤ (k : ℝ) * v ^ 11 := one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hv1)
    calc N ^ 6 ≤ 8 ^ 6 := h1
      _ ≤ 10 ^ 10 * ((k : ℝ) * v ^ 11) := by linarith
      _ = _ := by ring
  push Not at h8
  -- `s < 4`
  by_cases h4 : N ^ 2 < 512 * v ^ 3
  · have h1 : (N ^ 2) ^ 3 ≤ (512 * v ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) h4.le 3
    have h2 : 1 ≤ (k : ℝ) * v ^ 2 := one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hv1)
    have h3 : v ^ 9 * 1 ≤ v ^ 9 * (k * v ^ 2) := by gcongr
    calc N ^ 6 = (N ^ 2) ^ 3 := by ring
      _ ≤ 512 ^ 3 * (v ^ 9 * 1) := h1.trans (le_of_eq (by ring))
      _ ≤ 512 ^ 3 * (v ^ 9 * (k * v ^ 2)) := by gcongr
      _ = 512 ^ 3 * ((k : ℝ) * v ^ 11) := by ring
      _ ≤ 10 ^ 10 * ((k : ℝ) * v ^ 11) := by gcongr; norm_num
      _ = _ := by ring
  push Not at h4
  -- many long pairs
  by_cases h96 : N ^ 2 < 96 * k * v ^ 3
  · have h1 : (N ^ 2) ^ 3 ≤ (96 * k * v ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) h96.le 3
    have h2 : (k : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by linarith) hv 2
    calc N ^ 6 = (N ^ 2) ^ 3 := by ring
      _ ≤ 96 ^ 3 * (k * v ^ 9 * k ^ 2) := h1.trans (le_of_eq (by ring))
      _ ≤ 96 ^ 3 * (k * v ^ 9 * v ^ 2) := by gcongr
      _ = 96 ^ 3 * ((k : ℝ) * v ^ 11) := by ring
      _ ≤ 10 ^ 10 * ((k : ℝ) * v ^ 11) := by gcongr; norm_num
      _ = _ := by ring
  push Not at h96
  have hMB : ∀ l, d ≤ l → MatchBound X l (3 * v) := fun l hl =>
    matchBound hD hk hDk hv hm (hd.trans_le hl) fun a ha b hb => by
      have := hX a ha b hb; linarith
  set H : ℝ := ∑ c ∈ X, ((far X d c).card : ℝ) with hH
  have hH1 : H ≤ 12 * k * v ^ 3 :=
    (far_sum hD hDk hd hX hMB (by positivity) hm).trans (le_of_eq (by ring))
  -- pairs at distance exactly `d`
  have hE : 5 / 16 * N ^ 2 ≤ (pairsAt X d).card := by
    have h1 : X.offDiag ⊆ (low X d ∪ pairsAt X d) ∪
        (X.sigma fun c => far X d c).image fun y => (y.2, y.1) := by
      intro e he
      obtain ⟨e1, e2, e3⟩ := mem_offDiag.1 he
      rcases lt_trichotomy (dist e.1 e.2) d with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_low.2 ⟨⟨e1, e2, e3⟩, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_pairsAt.2 ⟨e1, e2, h⟩))
      · exact mem_union_right _ (mem_image.2 ⟨⟨e.2, e.1⟩,
          mem_sigma.2 ⟨e2, mem_far.2 ⟨e1, h⟩⟩, rfl⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (add_le_add (card_union_le _ _) card_image_le))
    rw [card_sigma, offDiag_card] at h2
    have h3 : X.card * X.card ≤ (low X d).card + (pairsAt X d).card +
        ∑ c ∈ X, (far X d c).card + X.card := by omega
    have h3 : N * N ≤ (low X d).card + (pairsAt X d).card + H + N := by
      rw [hN, hH]; exact_mod_cast h3
    nlinarith
  set s : ℝ := N ^ 2 / (128 * v ^ 3) with hs
  have hsm : 128 * v ^ 3 * s = N ^ 2 := by rw [hs]; field_simp
  have hs4 : 4 ≤ s := by rw [hs, le_div_iff₀ (by positivity)]; linarith
  have hB := large_card hd (hMB d le_rfl) (by positivity) hm (by linarith : 0 ≤ s)
  have hB' : 7 / 64 * N ^ 2 ≤ (large X d s).card := by
    have : 2 * v ^ 2 * (3 * v) * s = 3 / 64 * N ^ 2 := by rw [← hsm]; ring
    linarith
  have hc := count (X := X) hd hs4 hm
  have hs2 : 3 / 8 * s ^ 2 ≤ (s - 1) * (s - 2) := by nlinarith
  have h1 : (7 / 64 * N ^ 2) ^ 2 * (3 / 8 * s ^ 2) ≤ 4 * N ^ 2 * v ^ 2 * (12 * k * v ^ 3) := by
    calc _ ≤ ((large X d s).card : ℝ) ^ 2 * ((s - 1) * (s - 2)) := by gcongr
      _ ≤ _ := hc
      _ ≤ _ := by gcongr
  have hNp : 0 < N ^ 2 := by positivity
  have h2 : N ^ 2 * (147 / 32768 * (N ^ 2 * s ^ 2)) ≤ N ^ 2 * (48 * k * v ^ 5) := by
    calc _ = (7 / 64 * N ^ 2) ^ 2 * (3 / 8 * s ^ 2) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hNp
  have h4' : N ^ 6 = 16384 * v ^ 6 * (N ^ 2 * s ^ 2) := by
    calc N ^ 6 = N ^ 2 * (N ^ 2) ^ 2 := by ring
      _ = N ^ 2 * (128 * v ^ 3 * s) ^ 2 := by rw [hsm]
      _ = _ := by ring
  have h5 : N ^ 2 * s ^ 2 ≤ 11000 * (k * v ^ 5) := by
    have : 0 ≤ (k : ℝ) * v ^ 5 := by positivity
    linarith
  calc N ^ 6 = 16384 * v ^ 6 * (N ^ 2 * s ^ 2) := h4'
    _ ≤ 16384 * v ^ 6 * (11000 * (k * v ^ 5)) := by gcongr
    _ = 16384 * 11000 * ((k : ℝ) * v ^ 11) := by ring
    _ ≤ 10 ^ 10 * ((k : ℝ) * v ^ 11) := by gcongr; norm_num
    _ = _ := by ring

end NoDiam
