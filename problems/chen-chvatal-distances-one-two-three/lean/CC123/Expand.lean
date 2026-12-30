import CC123.Growth

/-! Adding one more generator to a configuration. -/

set_option linter.unusedSectionVars false
namespace CC123
open Finset
variable {V : Type*} [DecidableEq V]

abbrev Cfg := List (List ℕ) × List (ℕ × ℕ)

def isIn (gens : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  gens.any fun g => (Nat.beq g.1 i && Nat.beq g.2 j) || (Nat.beq g.1 j && Nat.beq g.2 i)

theorem isIn_iff {gens : List (ℕ × ℕ)} {i j : ℕ} : isIn gens i j = true ↔ (i, j) ∈ gens ∨ (j, i) ∈ gens := by
  simp only [isIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨⟨a, b⟩, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp only at h1 h2 <;> subst h1 h2
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

def triOf (D : List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | i :: s => s.map (fun j => ent D i j) :: triOf D s

/-- the sub-configuration at positions `s` of `(D, gens)` is `k` -/
def subOK (D : List (List ℕ)) (gens : List (ℕ × ℕ)) (s : List ℕ) (k : Cfg) : Bool :=
  nodupB s && s.all (fun i => Nat.blt i D.length) && triOf D s == k.1 &&
  k.2.all fun g => match s[g.1]?, s[g.2]? with
    | some a, some b => isIn gens a b
    | _, _ => false

theorem forall2_get {α β : Type*} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ {i : ℕ} {a : α}, l[i]? = some a → ∃ b : β, l'[i]? = some b ∧ R a b
  | _, _, .nil, i, a, h => by simp at h
  | _, _, .cons (b := b) h1 h2, 0, a, h => ⟨b, by simp, by simpa using (by simpa using h : _ = a) ▸ h1⟩
  | _, _, .cons h1 h2, i + 1, a, h => by simpa using forall2_get h2 (i := i) (by simpa using h)

theorem not_holds_of_sub {d : V → V → ℕ} (h : IsD d) {S M : Finset V} {ws T gens} (H : Holds d S M ws T gens)
    {s : List ℕ} {k : Cfg} (hs : subOK (full T) gens s k = true) (hk : Closed d S M k.1 k.2) : False := by
  obtain ⟨hn, hS, hM, rfl, hg⟩ := H
  rw [full_tri h] at hs
  simp only [subOK, Bool.and_eq_true, List.length_map] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  have s1' := nodupB_iff _ s1
  let R : ℕ → V → Prop := fun i w => ws[i]? = some w
  obtain ⟨ws', hR⟩ : ∃ ws', List.Forall₂ R s ws' := by
    clear s1 s1' s3 s4
    induction s with
    | nil => exact ⟨[], .nil⟩
    | cons i s ih =>
      simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at s2
      obtain ⟨l, hl⟩ := ih s2.2
      exact ⟨ws[i] :: l, .cons (List.getElem?_eq_getElem s2.1) hl⟩
  have hmem : ∀ {s ws'}, List.Forall₂ R s ws' → ∀ w ∈ ws', ∃ i ∈ s, R i w := by
    intro s ws' hR
    induction hR with
    | nil => simp
    | cons h1 _ ih =>
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨i, hi, hw⟩ := ih w hw; exact ⟨i, by simp [hi], hw⟩
  have hin : ∀ w ∈ ws', w ∈ ws := fun w hw => by
    obtain ⟨i, _, hi⟩ := hmem hR w hw; exact List.mem_of_getElem? hi
  have htri : ∀ {s ws'}, List.Forall₂ R s ws' → tri d ws' = triOf (ws.map fun w => ws.map (d w)) s := by
    intro s ws' hR
    induction hR with
    | nil => rfl
    | @cons i w s l h1 h2 ih =>
      rw [tri, triOf, ih]
      congr 1
      clear ih
      induction h2 with
      | nil => rfl
      | cons h3 _ ih => rw [List.map_cons, List.map_cons, ih, ent_eq d h1 h3]
  have hnod : ∀ {s ws'}, List.Forall₂ R s ws' → s.Nodup → ws'.Nodup := by
    intro s ws' hR
    induction hR with
    | nil => simp
    | @cons i w s l h1 h2 ih =>
      intro hs
      obtain ⟨hs1, hs2⟩ := List.nodup_cons.1 hs
      refine List.nodup_cons.2 ⟨fun hw => ?_, ih hs2⟩
      obtain ⟨j, hj, hj'⟩ := hmem h2 w hw
      obtain ⟨p1, p2⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 hj'
      have := (List.Nodup.getElem_inj_iff hn).1 (p2.trans q2.symm)
      exact hs1 (this ▸ hj)
  refine hk ws' ⟨hnod hR s1', fun w hw => hS w (hin w hw), fun w hw => hM w (hin w hw), ?_, ?_⟩
  · rw [htri hR]; exact eq_of_beq s3
  · intro g hgk
    have := List.all_eq_true.1 s4 g hgk
    split at this
    · rename_i a b ha hb
      obtain ⟨x, hx, hx'⟩ := forall2_get hR ha
      obtain ⟨y, hy, hy'⟩ := forall2_get hR hb
      rcases isIn_iff.1 this with h1 | h1
      · obtain ⟨p, q, hp, hq, hpq, hl⟩ := hg _ h1
        rw [show ws[a]? = _ from hx'] at hp; rw [show ws[b]? = _ from hy'] at hq
        obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
        exact ⟨x, y, hx, hy, hpq, hl⟩
      · obtain ⟨p, q, hp, hq, hpq, hl⟩ := hg _ h1
        rw [show ws[b]? = _ from hy'] at hp; rw [show ws[a]? = _ from hx'] at hq
        obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
        exact ⟨x, y, hx, hy, hpq.symm, by rw [ln_symm h]; exact hl⟩
    · exact absurd this (by simp)

/-! ### Children -/

def goodgen (skip : ℕ) (T : List (List ℕ)) (g : ℕ × ℕ) : Bool :=
  let D := full T
  !Nat.beq (ent D g.1 g.2) skip && Nat.beq (intCode D g) (allOnes T.length)

def shift (k : ℕ) (gens : List (ℕ × ℕ)) : List (ℕ × ℕ) := gens.map fun g => (g.1 + k, g.2 + k)

/-- types of points on the line -/
def tin (T : List (List ℕ)) (gens : List (ℕ × ℕ)) : List (List ℕ) :=
  let D := full T
  (allT T).filter fun t => gens.all fun g => col (ent D g.1 g.2) (t.getD g.1 0) (t.getD g.2 0)

def children (skip : ℕ) (T : List (List ℕ)) (gens : List (ℕ × ℕ)) : List Cfg :=
  let r := List.range T.length
  let ti := tin T gens
  (r.flatMap fun i => (r.filter fun j => Nat.blt i j && !isIn gens i j && goodgen skip T (i, j)).map
    fun j => (T, (i, j) :: gens)) ++
  (ti.flatMap fun t => (r.filter fun i => goodgen skip (t :: T) (0, i + 1)).map
    fun i => (t :: T, (0, i + 1) :: shift 1 gens)) ++
  (ti.flatMap fun t => ti.flatMap fun u =>
    ([1, 2, 3].filter fun e => okrow e t u && goodgen skip ((e :: u) :: t :: T) (0, 1)).map
      fun e => ((e :: u) :: t :: T, (0, 1) :: shift 2 gens))

def coverAll (known : List Cfg) : List Cfg → List (ℕ × List ℕ) → Bool
  | [], _ => true
  | c :: cs, h :: hs => (match known[h.1]? with
      | some k => subOK (full c.1) c.2 h.2 k
      | none => false) && coverAll known cs hs
  | _ :: _, [] => false

theorem coverAll_spec {known : List Cfg} : ∀ {cs hs}, coverAll known cs hs = true →
    ∀ c ∈ cs, ∃ k ∈ known, ∃ s, subOK (full c.1) c.2 s k = true
  | [], _, _, c, hc => by simp at hc
  | c' :: cs, [], h, _, _ => by simp [coverAll] at h
  | c' :: cs, x :: hs, h, c, hc => by
    rw [coverAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hc with rfl | hc
    · have h1 := h.1
      split at h1
      · rename_i k hk
        exact ⟨k, List.mem_of_getElem? hk, x.2, h1⟩
      · exact absurd h1 (by simp)
    · exact coverAll_spec h.2 c hc

theorem goodgen_true {d : V → V → ℕ} (h : IsD d) {S M : Finset V} {ws : List V} {g : ℕ × ℕ} {a b : V} {skip : ℕ}
    (hS : ∀ w ∈ ws, w ∈ S) (hM : ∀ w ∈ ws, w ∈ M) (ha : ws[g.1]? = some a) (hb : ws[g.2]? = some b)
    (hl : ln d S a b = M) (hsk : d a b ≠ skip) : goodgen skip (tri d ws) g = true := by
  have rowD : ∀ (i : ℕ) (w : V), ws[i]? = some w → (ws.map fun w => ws.map (d w)).getD i [] = ws.map (d w) := by
    intro i w hw; simp [List.getD_eq_getElem?_getD, hw]
  simp only [goodgen, full_tri h, intCode, ent_eq d ha hb, rowD _ _ ha, rowD _ _ hb, code_eq d a b ws hS, hl,
    memc_full M ws hM, tri_length, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, and_true]
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact hsk

theorem IsGen.shift {d : V → V → ℕ} {S M : Finset V} {ws : List V} {g : ℕ × ℕ} (y : V) (h : IsGen d S M ws g) :
    IsGen d S M (y :: ws) (g.1 + 1, g.2 + 1) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a, b, by simpa using ha, by simpa using hb, h⟩

theorem mem_tin {d : V → V → ℕ} (h : IsD d) {S M : Finset V} {ws T gens} (H : Holds d S M ws T gens)
    {y : V} (hyS : y ∈ S) (hy : y ∈ M) (hyw : y ∉ ws) : ws.map (d y) ∈ tin T gens := by
  obtain ⟨hn, hS, hM, rfl, hg⟩ := H
  simp only [tin, List.mem_filter, full_tri h, List.all_eq_true]
  refine ⟨mem_allT h y ws hyw, fun g hgg => ?_⟩
  obtain ⟨a, b, ha, hb, _, hl⟩ := hg g hgg
  rw [ent_eq d ha hb, getD_type d y ha, getD_type d y hb]
  exact (gen_mem h hl hyS).1 hy

/-- a new generator leads to a child -/
theorem child {d : V → V → ℕ} (h : IsD d) {S M : Finset V} {ws T gens} (H : Holds d S M ws T gens) {skip : ℕ}
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hl : ln d S a b = M) (hsk : d a b ≠ skip)
    (hnew : ∀ i j, ws[i]? = some a → ws[j]? = some b → (i, j) ∉ gens ∧ (j, i) ∉ gens) :
    ∃ c ∈ children skip T gens, ∃ ws', Holds d S M ws' c.1 c.2 := by
  have H0 := H
  obtain ⟨hn, hS, hM, rfl, hg⟩ := H
  have haM : a ∈ M := hl ▸ left_mem_ln h ha
  have hbM : b ∈ M := hl ▸ right_mem_ln h hb
  have hl' : ln d S b a = M := by rw [ln_symm h]; exact hl
  have hsk' : d b a ≠ skip := by rw [h.symm]; exact hsk
  -- one point old, one point new
  have one : ∀ {x y : V}, x ∈ S → x ∈ M → x ∉ ws → y ∈ ws → x ≠ y → ln d S x y = M → d x y ≠ skip →
      ∃ c ∈ children skip (tri d ws) gens, ∃ ws', Holds d S M ws' c.1 c.2 := by
    intro x y hx hxM hxw hy hxy hxl hxs
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hy
    have hi2 : ws[i]? = some y := by rw [List.getElem?_eq_getElem hi, hi']
    have hS' : ∀ w ∈ x :: ws, w ∈ S := by simpa [hx] using hS
    have hM' : ∀ w ∈ x :: ws, w ∈ M := by simpa [hxM] using hM
    refine ⟨(ws.map (d x) :: tri d ws, (0, i + 1) :: shift 1 gens), ?_, x :: ws,
      ⟨List.nodup_cons.2 ⟨hxw, hn⟩, hS', hM', rfl, ?_⟩⟩
    · simp only [children, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, tri_length]
      left; right
      refine ⟨_, mem_tin h H0 hx hxM hxw, i, ⟨hi, ?_⟩, rfl⟩
      exact goodgen_true h (ws := x :: ws) (a := x) (b := y) hS' hM' (by simp) (by simpa using hi2) hxl hxs
    · intro g hgg
      rcases List.mem_cons.1 hgg with rfl | hgg
      · exact ⟨x, y, by simp, by simpa using hi2, hxy, hxl⟩
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hgg
        exact (hg g' hg').shift x
  by_cases haw : a ∈ ws <;> by_cases hbw : b ∈ ws
  · -- both old
    have two : ∀ {x y : V} {i j : ℕ}, ws[i]? = some x → ws[j]? = some y → i < j → x ≠ y → ln d S x y = M →
        d x y ≠ skip → (i, j) ∉ gens ∧ (j, i) ∉ gens →
        ∃ c ∈ children skip (tri d ws) gens, ∃ ws', Holds d S M ws' c.1 c.2 := by
      intro x y i j hi hj hij hxy hxl hxs hng
      refine ⟨(tri d ws, (i, j) :: gens), ?_, ws, ⟨hn, hS, hM, rfl, ?_⟩⟩
      · simp only [children, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, tri_length]
        left; left
        refine ⟨i, (List.getElem?_eq_some_iff.1 hi).1, j, ⟨(List.getElem?_eq_some_iff.1 hj).1, ?_⟩, rfl⟩
        rw [Bool.and_eq_true, Bool.and_eq_true, goodgen_true h hS hM hi hj hxl hxs]
        refine ⟨⟨by simpa [Nat.blt_eq] using hij, ?_⟩, rfl⟩
        rw [Bool.not_eq_true', ← Bool.not_eq_true, isIn_iff]
        tauto
      · intro g hgg
        rcases List.mem_cons.1 hgg with rfl | hgg
        · exact ⟨x, y, hi, hj, hxy, hxl⟩
        · exact hg g hgg
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem haw
    obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hbw
    have hi2 : ws[i]? = some a := by rw [List.getElem?_eq_getElem hi, hi']
    have hj2 : ws[j]? = some b := by rw [List.getElem?_eq_getElem hj, hj']
    have hng := hnew i j hi2 hj2
    rcases lt_trichotomy i j with hij | hij | hij
    · exact two hi2 hj2 hij hab hl hsk hng
    · subst hij; rw [hi2] at hj2; exact absurd (Option.some.inj hj2) hab
    · exact two hj2 hi2 hij hab.symm hl' hsk' hng.symm
  · exact one hb hbM hbw haw hab.symm hl' hsk'
  · exact one ha haM haw hbw hab hl hsk
  · -- both new: add b first, then a
    have hS' : ∀ w ∈ a :: b :: ws, w ∈ S := by simpa [ha, hb] using hS
    have hM' : ∀ w ∈ a :: b :: ws, w ∈ M := by simpa [haM, hbM] using hM
    refine ⟨((d a b :: ws.map (d a)) :: ws.map (d b) :: tri d ws, (0, 1) :: shift 2 gens), ?_, a :: b :: ws,
      ⟨List.nodup_cons.2 ⟨by simp [hab, haw], List.nodup_cons.2 ⟨hbw, hn⟩⟩, hS', hM', rfl, ?_⟩⟩
    · simp only [children, List.mem_append, List.mem_flatMap]
      right
      refine ⟨_, mem_tin h H0 hb hbM hbw, _, mem_tin h H0 ha haM haw, ?_⟩
      rw [List.mem_map]
      refine ⟨d a b, List.mem_filter.2 ⟨mem123 h hab, ?_⟩, rfl⟩
      rw [Bool.and_eq_true, okrow_true h a b ws]
      exact ⟨rfl, goodgen_true h (ws := a :: b :: ws) (a := a) (b := b) hS' hM' (by simp) (by simp) hl hsk⟩
    · intro g hgg
      rcases List.mem_cons.1 hgg with rfl | hgg
      · exact ⟨a, b, by simp, by simp, hab, hl⟩
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hgg
        exact ((hg g' hg').shift b).shift a

/-- Expansion: valid when there are more generators than those listed. -/
theorem closed_of_expand {d : V → V → ℕ} {S M : Finset V} (c : Ctx d S M) {T gens} (known : List Cfg)
    (hk : ∀ k ∈ known, Closed d S M k.1 k.2) (hints : List (ℕ × List ℕ))
    (hc : coverAll known (children 0 T gens) hints = true) (hq : 2 * gens.length < S.card) :
    Closed d S M T gens := by
  intro ws H
  -- ordered pairs already listed
  let f : ℕ × ℕ → List (V × V) := fun g => match ws[g.1]?, ws[g.2]? with
    | some a, some b => [(a, b), (b, a)]
    | _, _ => []
  have hf : ∀ g, (f g).length ≤ 2 := by intro g; simp only [f]; split <;> simp
  have hlen : ∀ l : List (ℕ × ℕ), (l.flatMap f).length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih => have := hf g; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  obtain ⟨⟨a, b⟩, hp, hnot⟩ : ∃ p ∈ S.offDiag.filter (fun p => ln d S p.1 p.2 = M), p ∉ (gens.flatMap f).toFinset := by
    by_contra hcon
    push Not at hcon
    have h1 := card_le_card (fun p hp => hcon p hp)
    have h2 := (gens.flatMap f).toFinset_card_le
    have h3 := hlen gens
    have := c.many
    omega
  obtain ⟨hp1, hl⟩ := mem_filter.1 hp
  obtain ⟨ha, hb, hab⟩ := mem_offDiag.1 hp1
  simp only at ha hb hab hl
  obtain ⟨ch, hch, ws', H'⟩ := child c.isD H (skip := 0) ha hb hab hl
    (by rcases c.isD.rng a b hab with h | h | h <;> omega) (by
      intro i j hi hj
      constructor <;> intro hg <;> apply hnot <;> rw [List.mem_toFinset, List.mem_flatMap] <;>
        refine ⟨_, hg, ?_⟩ <;> simp [f, hi, hj])
  obtain ⟨k, hkk, s, hs⟩ := coverAll_spec hc ch hch
  exact not_holds_of_sub c.isD H' hs (hk k hkk)

theorem allNil {d : V → V → ℕ} {S M : Finset V} : ∀ k ∈ ([] : List Cfg), Closed d S M k.1 k.2 := by simp

theorem allCons {d : V → V → ℕ} {S M : Finset V} {k : Cfg} {l : List Cfg} (h : Closed d S M k.1 k.2)
    (hl : ∀ k ∈ l, Closed d S M k.1 k.2) : ∀ k' ∈ k :: l, Closed d S M k'.1 k'.2 := by
  intro k' hk'
  rcases List.mem_cons.1 hk' with rfl | h'
  · exact h
  · exact hl _ h'

/-- all tables of three points `x, y, z` where `z` lies on the line `xy`, with the generators `xy` and `xz` -/
def rootCh : List Cfg :=
  [1, 2, 3].flatMap fun a => [1, 2, 3].flatMap fun b => ([1, 2, 3].filter fun e => col a b e).map
    fun e => ([[a, b], [e], []], [(0, 1), (0, 2)])

/-- two generators with a common point -/
theorem fork {d : V → V → ℕ} {S M : Finset V} (c : Ctx d S M) (known : List Cfg)
    (hk : ∀ k ∈ known, Closed d S M k.1 k.2) (hints : List (ℕ × List ℕ))
    (hc : coverAll known rootCh hints = true) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : ln d S x y = M) (h2 : ln d S x z = M) : False := by
  have h := c.isD
  have H : Holds d S M [x, y, z] [[d x y, d x z], [d y z], []] [(0, 1), (0, 2)] := by
    refine ⟨by simp [hxy, hxz, hyz], by simp [hx, hy, hz], ?_, rfl, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact h1 ▸ left_mem_ln h hx
      · exact h1 ▸ right_mem_ln h hy
      · exact h2 ▸ right_mem_ln h hz
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨x, y, rfl, rfl, hxy, h1⟩
      · exact ⟨x, z, rfl, rfl, hxz, h2⟩
  have hzM : z ∈ ln d S x y := by rw [h1, ← h2]; exact right_mem_ln h hz
  have hcol : col (d x y) (d x z) (d y z) = true := by simpa [ln, hz] using hzM
  have hmem : (([[d x y, d x z], [d y z], []], [(0, 1), (0, 2)]) : Cfg) ∈ rootCh := by
    simp only [rootCh, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨_, mem123 h hxy, _, mem123 h hxz, _, ⟨mem123 h hyz, hcol⟩, rfl⟩
  obtain ⟨k, hkk, s, hs⟩ := coverAll_spec hc _ hmem
  exact not_holds_of_sub h H hs (hk k hkk)

end CC123
