import CC123.Basic

/-! Context of a minimal counterexample, and the growth certificate. -/

set_option linter.unusedSectionVars false
namespace CC123
open Finset
variable {V : Type*} [DecidableEq V]

/-- lower bound for the number of lines on `a` points used in the induction -/
def Bt (a : ℕ) : ℕ := if a < 9 then [0, 0, 1, 1, 1, 4, 4, 7, 7].getD a 0 else a

/-- `S` is a minimal counterexample, `M` a line with many generators. -/
structure Ctx (d : V → V → ℕ) (S M : Finset V) : Prop where
  isD : IsD d
  nine : 9 ≤ S.card
  few : L d S < S.card
  ih : ∀ A ⊆ S, A.card < S.card → Bt A.card ≤ L d A
  many : S.card ≤ (S.offDiag.filter fun p => ln d S p.1 p.2 = M).card

/-- a generator given by positions in the list, with its length -/
def IsGen (d : V → V → ℕ) (S M : Finset V) (ws : List V) (g : ℕ × ℕ) : Prop :=
  ∃ a b, ws[g.1]? = some a ∧ ws[g.2]? = some b ∧ a ≠ b ∧ ln d S a b = M

/-- The points `ws` realise the table `T`, and `gens` are generators of `M`. -/
structure Holds (d : V → V → ℕ) (S M : Finset V) (ws : List V) (T : List (List ℕ)) (gens : List (ℕ × ℕ)) : Prop where
  nodup : ws.Nodup
  sub : ∀ w ∈ ws, w ∈ S
  subM : ∀ w ∈ ws, w ∈ M
  tab : tri d ws = T
  gen : ∀ g ∈ gens, IsGen d S M ws g

def Closed (d : V → V → ℕ) (S M : Finset V) (T : List (List ℕ)) (gens : List (ℕ × ℕ)) : Prop :=
  ∀ ws, ¬ Holds d S M ws T gens

def ent (D : List (List ℕ)) (i j : ℕ) : ℕ := (D.getD i []).getD j 0

/-- a type is in all or in none of the generator lines -/
def cons (D : List (List ℕ)) (gens : List (ℕ × ℕ)) (t : List ℕ) : Bool :=
  gens.all (fun g => col (ent D g.1 g.2) (t.getD g.1 0) (t.getD g.2 0)) ||
  gens.all (fun g => !col (ent D g.1 g.2) (t.getD g.1 0) (t.getD g.2 0))

theorem ent_eq (d : V → V → ℕ) {ws : List V} {i j : ℕ} {a b : V} (ha : ws[i]? = some a) (hb : ws[j]? = some b) :
    ent (ws.map fun w => ws.map (d w)) i j = d a b := by
  simp [ent, List.getD_eq_getElem?_getD, ha, hb]

theorem getD_type (d : V → V → ℕ) {ws : List V} {i : ℕ} {a : V} (y : V) (ha : ws[i]? = some a) :
    (ws.map (d y)).getD i 0 = d y a := by
  simp [List.getD_eq_getElem?_getD, ha]

theorem gen_mem {d : V → V → ℕ} (h : IsD d) {S M : Finset V} {a b : V} (hM : ln d S a b = M) {y : V} (hy : y ∈ S) :
    y ∈ M ↔ col (d a b) (d y a) (d y b) = true := by
  rw [← hM, h.symm y a, h.symm y b]; simp [ln, hy]

theorem cons_true {d : V → V → ℕ} (h : IsD d) {S M : Finset V} {ws T gens} (H : Holds d S M ws T gens)
    {y : V} (hy : y ∈ S) : cons (ws.map fun w => ws.map (d w)) gens (ws.map (d y)) = true := by
  have key : ∀ g ∈ gens, (col (ent (ws.map fun w => ws.map (d w)) g.1 g.2) ((ws.map (d y)).getD g.1 0)
      ((ws.map (d y)).getD g.2 0) = true ↔ y ∈ M) := by
    intro g hg
    obtain ⟨a, b, ha, hb, _, hM⟩ := H.gen g hg
    rw [ent_eq d ha hb, getD_type d y ha, getD_type d y hb, gen_mem h hM hy]
  rw [cons, Bool.or_eq_true, List.all_eq_true, List.all_eq_true]
  by_cases hyM : y ∈ M
  · left; intro g hg; exact (key g hg).2 hyM
  · right; intro g hg
    have := (key g hg).not.2 hyM
    simpa using this

/-! ### Search from a configuration -/

noncomputable def srchCfg (T : List (List ℕ)) (gens : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  Nat.ble T.length n &&
  srch (fun _ => false) (n - 1) (n - T.length) T
    ((allT T).filter fun t => cons (full T) gens t && Nat.ble (nl (t :: T)) (n - 1))

theorem closed_of_srch {d : V → V → ℕ} {S M : Finset V} (c : Ctx d S M) {T gens}
    (hs : srchCfg T gens S.card = true) : Closed d S M T gens := by
  intro ws H
  obtain ⟨hn, hS, hM, rfl, hg⟩ := id H
  rw [srchCfg, Bool.and_eq_true, Nat.ble_eq, tri_length] at hs
  have hK : L d S ≤ S.card - 1 := by have := c.few; omega
  have hC : ∀ y ∈ S, y ∉ ws → ws.map (d y) ∈ (allT (tri d ws)).filter
      fun t => cons (full (tri d ws)) gens t && Nat.ble (nl (t :: tri d ws)) (S.card - 1) := by
    intro y hy hyw
    rw [List.mem_filter, Bool.and_eq_true, full_tri c.isD, Nat.ble_eq]
    refine ⟨mem_allT c.isD y ws hyw, cons_true c.isD H hy, ?_⟩
    exact (nl_le c.isD (S := S) (ws := y :: ws) (List.nodup_cons.2 ⟨hyw, hn⟩) (by simpa [hy] using hS)).trans hK
  obtain ⟨_, _, _, _, hf⟩ := srch_sound c.isD hK _ _ ws _ hn hS (by omega) hC hs.2
  exact Bool.false_ne_true hf

/-! ### Growth certificates -/

structure Cert where
  /-- every point outside the induction set gets `c` lines -/
  c : ℕ
  /-- valid from this number of points on -/
  n0 : ℕ
  /-- types handled by induction -/
  G : List (List ℕ)
  /-- table points handled by induction -/
  Gw : List ℕ
  /-- trace code ↦ (table point, distance to it) -/
  keys : List (ℕ × ℕ × ℕ)
  /-- pairs of table points whose lines are counted -/
  ints : List (ℕ × ℕ)

def look (c : ℕ) : List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => none
  | k :: ks => bif Nat.beq k.1 c then some k.2 else look c ks

theorem look_mem {c : ℕ} {p : ℕ × ℕ} : ∀ {ks}, look c ks = some p → c ∈ ks.map Prod.fst
  | [], h => by simp [look] at h
  | k :: ks, h => by
    rw [look] at h
    by_cases hk : Nat.beq k.1 c = true
    · simp [Nat.eq_of_beq_eq_true hk]
    · simp only [hk, Bool.cond_false] at h
      simp [look_mem h]

/-- does the line from a point of type `t` to table point `i` have its own key? -/
def own (keys : List (ℕ × ℕ × ℕ)) (D : List (List ℕ)) (t : List ℕ) (i : ℕ) : Bool :=
  Nat.ble 2 (t.getD i 0) &&
  match look (code (t.getD i 0) t (D.getD i [])) keys with
  | some p => Nat.beq p.1 i && Nat.beq p.2 (t.getD i 0)
  | none => false

def okall (e : ℕ) : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => ok e x y && okall e xs ys
  | _, _ => true

theorem okall_true {d : V → V → ℕ} (h : IsD d) (p q : V) : ∀ ws : List V,
    okall (d p q) (ws.map (d p)) (ws.map (d q)) = true
  | [] => rfl
  | x :: ws => by
    simp only [List.map_cons, okall, okall_true h p q ws, Bool.and_true]
    exact h.ok p q x

def intCode (D : List (List ℕ)) (p : ℕ × ℕ) : ℕ := code (ent D p.1 p.2) (D.getD p.1 []) (D.getD p.2 [])

def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.elem x && nodupB xs

theorem nodupB_iff : ∀ l, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_contains, List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, nodupB_iff xs h.2⟩

def Cert.arith (C : Cert) (m : ℕ) : Bool :=
  ((C.G.isEmpty && Nat.blt C.Gw.length 9) || Nat.ble m (C.ints.length + C.Gw.length)) && Nat.ble 1 C.c &&
  (List.range 9).all fun a =>
    -- `a` points in the induction set
    !(Nat.ble C.Gw.length a && (!C.G.isEmpty || Nat.beq a C.Gw.length)) ||
    Nat.ble (m + a) (C.ints.length + C.Gw.length + (C.c - 1) * (C.n0 - m - (a - C.Gw.length)) + Bt a)

def Cert.check (C : Cert) (T : List (List ℕ)) (gens : List (ℕ × ℕ)) : Bool :=
  let D := full T
  let m := T.length
  let ks := C.keys.map Prod.fst
  let is := C.ints.map (intCode D)
  let A := C.G ++ C.Gw.map fun i => D.getD i []
  ((allT T).all fun t => !cons D gens t || C.G.elem t ||
      Nat.ble C.c ((List.range m).filter (own C.keys D t)).length) &&
  (A.all fun p => A.all fun q => [1, 2, 3].all fun e => !okall e p q ||
      (!ks.elem (code e p q) && !is.elem (code e p q))) &&
  nodupB is && (is.all fun x => !ks.elem x) &&
  nodupB C.Gw && (C.Gw.all fun i => Nat.blt i m) && Nat.blt C.Gw.length m &&
  (C.ints.all fun p => Nat.blt p.1 m && Nat.blt p.2 m && !Nat.beq p.1 p.2) &&
  C.arith m

theorem closed_of_cert {d : V → V → ℕ} {S M : Finset V} (c : Ctx d S M) {T gens} (C : Cert)
    (hc : C.check T gens = true) (hn0 : C.n0 ≤ S.card) : Closed d S M T gens := by
  intro ws H
  obtain ⟨hn, hS, hM, rfl, hg⟩ := id H
  have h := c.isD
  simp only [Cert.check, Bool.and_eq_true, full_tri h, tri_length] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  set D := ws.map fun w => ws.map (d w) with hD
  set m := ws.length with hm
  set ks := C.keys.map Prod.fst
  -- positions in the table
  have pos : ∀ i : ℕ, i < m → ∃ w, ws[i]? = some w ∧ w ∈ ws := fun i hi =>
    ⟨ws[i], List.getElem?_eq_getElem hi, List.getElem_mem hi⟩
  have rowD : ∀ (i : ℕ) (w : V), ws[i]? = some w → D.getD i [] = ws.map (d w) := by
    intro i w hw; simp [hD, List.getD_eq_getElem?_getD, hw]
  have posinj : ∀ (i j : ℕ) (w : V), ws[i]? = some w → ws[j]? = some w → i = j := by
    intro i j w hi hj
    obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.1 hj
    exact (List.Nodup.getElem_inj_iff hn).1 (hi2.trans hj2.symm)
  let ty : V → List ℕ := fun y => ws.map (d y)
  let W : Finset V := ws.toFinset
  have hWS : W ⊆ S := fun w hw => hS w (by simpa [W] using hw)
  have hWc : W.card = m := List.toFinset_card_of_nodup hn
  let Z : Finset V := (S \ W).filter fun y => ty y ∈ C.G
  let N : Finset V := (S \ W).filter fun y => ty y ∉ C.G
  let P : Finset V := (C.Gw.toFinset).biUnion fun i => (ws[i]?).toFinset
  have hZN : Z.card + N.card + m = S.card := by
    have e1 : Z.card + N.card = (S \ W).card := card_filter_add_card_filter_not _
    have e2 := card_sdiff_add_card_eq_card hWS
    omega
  have memP : ∀ p, p ∈ P ↔ ∃ i ∈ C.Gw, ws[i]? = some p := by
    intro p; simp [P]
  have hPW : P ⊆ W := by
    intro p hp
    obtain ⟨i, _, hi⟩ := (memP p).1 hp
    exact List.mem_toFinset.2 (List.mem_of_getElem? hi)
  have hGwn := nodupB_iff _ h5
  have hPc : P.card = C.Gw.length := by
    rw [card_biUnion]
    · rw [← List.toFinset_card_of_nodup hGwn, card_eq_sum_ones]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < m := by
        have := List.all_eq_true.1 h6 i (by simpa using hi)
        simpa [Nat.blt_eq] using this
      obtain ⟨w, hw, _⟩ := pos i hi'
      simp [hw]
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [Option.mem_toFinset, Option.mem_def] at hx hx'
      exact hij (posinj i j x hx hx')
  have hZP : Disjoint Z P := by
    rw [disjoint_left]; intro x hx hx'
    exact (mem_sdiff.1 (mem_filter.1 hx).1).2 (hPW hx')
  let A : Finset V := Z ∪ P
  have hAc : A.card = Z.card + C.Gw.length := by rw [card_union_of_disjoint hZP, hPc]
  have hAS : A ⊆ S := union_subset (fun x hx => (mem_sdiff.1 (mem_filter.1 hx).1).1) (hPW.trans hWS)
  have h7' : C.Gw.length < m := by simpa [Nat.blt_eq] using h7
  have hIH := c.ih A hAS (by omega)
  -- first family: lines generated inside A
  let F1 := A.offDiag.image fun p => ln d S p.1 p.2
  have hF1 : L d A ≤ F1.card := L_le_gen d hAS
  -- second family
  let I : V → Finset ℕ := fun y => ((List.range m).filter (own C.keys D (ty y))).toFinset
  let line2 : (Σ _ : V, ℕ) → Finset V := fun p => match ws[p.2]? with
    | some w => ln d S p.1 w
    | none => ∅
  let F2 := (N.sigma I).image line2
  have ownspec : ∀ y i, i ∈ I y → ∃ w, ws[i]? = some w ∧ w ∈ ws ∧ 2 ≤ d y w ∧
      look (memc (ln d S y w) ws) C.keys = some (i, d y w) := by
    intro y i hi
    simp only [I, List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    obtain ⟨w, hw, hw'⟩ := pos i hi.1
    refine ⟨w, hw, hw', ?_⟩
    have ho := hi.2
    rw [own, getD_type d y hw, rowD i w hw, code_eq d y w ws hS, Bool.and_eq_true, Nat.ble_eq] at ho
    refine ⟨ho.1, ?_⟩
    have ho2 := ho.2
    split at ho2
    · rename_i p hp
      rw [Bool.and_eq_true] at ho2
      rw [hp, ← Nat.eq_of_beq_eq_true ho2.1, ← Nat.eq_of_beq_eq_true ho2.2]
    · exact absurd ho2 (by simp)
  have hF2 : C.c * N.card ≤ F2.card := by
    rw [card_image_of_injOn]
    · rw [card_sigma, mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨hyS, hyW⟩ := mem_sdiff.1 hy1
      have := List.all_eq_true.1 h1 (ty y) (mem_allT h y ws (by simpa [W] using hyW))
      rw [cons_true h H hyS] at this
      have hy3 : C.G.elem (ty y) = false := by simpa using hy2
      rw [hy3] at this
      simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at this
      rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact this
    · rintro ⟨y, i⟩ hy ⟨y', i'⟩ hy' he
      simp only [mem_coe, mem_sigma] at hy hy'
      obtain ⟨w, hw, hw', hw2, hl⟩ := ownspec y i hy.2
      obtain ⟨w', hx, hx', hx2, hl'⟩ := ownspec y' i' hy'.2
      have he' : ln d S y w = ln d S y' w' := by simpa [line2, hw, hx] using he
      rw [he', hl'] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, hd⟩ := hl
      rw [hw] at hx
      obtain rfl := Option.some.inj hx
      by_cases hyy : y = y'
      · subst hyy; rfl
      · exfalso
        have hyS' : y' ∈ S := (mem_sdiff.1 (mem_filter.1 hy'.1).1).1
        have hin : y' ∈ ln d S y w := by rw [he']; exact left_mem_ln h hyS'
        rw [mem_ln, h.symm w y'] at hin
        have := h.rng y y' hyy
        omega
  -- third family
  let line3 : ℕ × ℕ → Finset V := fun p => match ws[p.1]?, ws[p.2]? with
    | some a, some b => ln d S a b
    | _, _ => ∅
  let F3 := (C.ints.map line3).toFinset
  have intspec : ∀ p ∈ C.ints, ∃ a b, ws[p.1]? = some a ∧ ws[p.2]? = some b ∧ a ∈ ws ∧ b ∈ ws ∧ a ≠ b ∧
      intCode D p = memc (ln d S a b) ws := by
    intro p hp
    have := List.all_eq_true.1 h8 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at this
    obtain ⟨a, ha, ha'⟩ := pos p.1 this.1.1
    obtain ⟨b, hb, hb'⟩ := pos p.2 this.1.2
    refine ⟨a, b, ha, hb, ha', hb', ?_, ?_⟩
    · rintro rfl
      have h12 := posinj _ _ _ ha hb
      rw [h12] at this
      simp at this
    · rw [intCode, rowD _ _ ha, rowD _ _ hb, ent_eq d ha hb, code_eq d a b ws hS]
  have line3code : ∀ p ∈ C.ints, memc (line3 p) ws = intCode D p := by
    intro p hp
    obtain ⟨a, b, ha, hb, _, _, _, he⟩ := intspec p hp
    simp only [line3, ha, hb, he]
  have hF3 : C.ints.length ≤ F3.card := by
    have hnd : (C.ints.map line3).Nodup := by
      refine List.Nodup.of_map (fun M => memc M ws) ?_
      have : (C.ints.map line3).map (fun M => memc M ws) = C.ints.map (intCode D) := by
        rw [List.map_map]; exact List.map_congr_left line3code
      rw [this]; exact nodupB_iff _ h3
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  -- codes of the families
  have ksel : ∀ x, ks.elem x = false → x ∉ ks := by intro x hx; simpa using hx
  have c1 : ∀ X ∈ F1, memc X ws ∉ ks ∧ memc X ws ∉ C.ints.map (intCode D) := by
    intro X hX
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hX
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    have memA : ∀ x ∈ A, ty x ∈ C.G ++ C.Gw.map fun i => D.getD i [] := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · exact List.mem_append_left _ (mem_filter.1 hx).2
      · obtain ⟨i, hi, hw⟩ := (memP x).1 hx
        exact List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rowD i x hw⟩)
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 _ (memA p hp)) _ (memA q hq)) _
      (mem123 h hne)
    rw [okall_true h p q ws, code_eq d p q ws hS] at this
    simpa using this
  have c2 : ∀ X ∈ F2, memc X ws ∈ ks := by
    intro X hX
    obtain ⟨⟨y, i⟩, hy, rfl⟩ := mem_image.1 hX
    obtain ⟨w, hw, _, _, hl⟩ := ownspec y i (mem_sigma.1 hy).2
    simp only [line2, hw]
    exact look_mem hl
  have c3 : ∀ X ∈ F3, memc X ws ∈ C.ints.map (intCode D) := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hX)
    rw [line3code p hp]; exact List.mem_map.2 ⟨p, hp, rfl⟩
  have d12 : Disjoint F1 F2 := disjoint_left.2 fun X hX hX' => (c1 X hX).1 (c2 X hX')
  have d123 : Disjoint (F1 ∪ F2) F3 := by
    refine disjoint_left.2 fun X hX hX' => ?_
    rcases mem_union.1 hX with hX | hX
    · exact (c1 X hX).2 (c3 X hX')
    · have := List.all_eq_true.1 h4 _ (c3 X hX')
      exact ksel _ (by simpa using this) (c2 X hX)
  have hsub : (F1 ∪ F2) ∪ F3 ⊆ lines d S := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact image_subset_image (offDiag_mono hAS)
    · intro X hX
      obtain ⟨⟨y, i⟩, hy, rfl⟩ := mem_image.1 hX
      obtain ⟨hyN, hi⟩ := mem_sigma.1 hy
      obtain ⟨w, hw, hw', _, _⟩ := ownspec y i hi
      obtain ⟨hyS, hyW⟩ := mem_sdiff.1 (mem_filter.1 hyN).1
      simp only [line2, hw]
      refine ln_mem_lines hyS (hS w hw') ?_
      rintro rfl; exact hyW (by simpa [W] using hw')
    · intro X hX
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hX)
      obtain ⟨a, b, ha, hb, ha', hb', hab, _⟩ := intspec p hp
      simp only [line3, ha, hb]
      exact ln_mem_lines (hS a ha') (hS b hb') hab
  have htot := card_le_card hsub
  rw [card_union_of_disjoint d123, card_union_of_disjoint d12] at htot
  have hfew := c.few
  rw [L] at hfew
  -- arithmetic
  rw [Cert.arith, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at h9
  obtain ⟨⟨a1, a2⟩, a3⟩ := h9
  obtain ⟨k, hk⟩ : ∃ k, C.c = k + 1 := ⟨C.c - 1, by omega⟩
  have hmul : C.c * N.card = k * N.card + N.card := by rw [hk]; ring
  have hG : C.G.isEmpty = true → A.card = C.Gw.length := by
    intro he
    have : Z = ∅ := by
      apply filter_eq_empty_iff.2
      intro y _ hy
      rw [List.isEmpty_iff.1 he] at hy
      simp at hy
    rw [hAc, this]; simp
  by_cases ha : A.card < 9
  · have := List.all_eq_true.1 a3 A.card (by simpa using ha)
    have hcond : (Nat.ble C.Gw.length A.card && (!C.G.isEmpty || Nat.beq A.card C.Gw.length)) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq]
      refine ⟨by omega, ?_⟩
      cases he : C.G.isEmpty with
      | false => rfl
      | true => rw [hG he]; simp
    rw [hcond] at this
    simp only [Bool.not_true, Bool.false_or, Nat.ble_eq, hk, Nat.add_sub_cancel] at this
    have hle : k * (C.n0 - m - (A.card - C.Gw.length)) ≤ k * N.card := Nat.mul_le_mul_left _ (by omega)
    omega
  · have hB : Bt A.card = A.card := by simp [Bt, ha]
    have : 0 ≤ k * N.card := Nat.zero_le _
    rcases a1 with ⟨a1, a1'⟩ | a1
    · have := hG a1
      omega
    · omega

end CC123
