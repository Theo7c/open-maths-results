import BACK.Main

/-! The complete and the empty graph.

For every `K ≥ 2` and `g` there is a finite tournament in which every order has a backedge clique
on `K + 1` vertices, while every set of at most `g` vertices is a union of `K` transitive sets.

The idea of placing a copy of the previous tournament in every in-neighbourhood on a circle is from
the proof of the first theorem of arXiv:2609.08658v4. The construction here is a variant: labels
keep the copies from sharing arcs, so no rational perturbation and no anchors are needed. -/

namespace BACK

/-- Every order of `T` has a backedge clique on `m` vertices. -/
def Hit {V : Type*} (m : ℕ) (T : Tournament V) : Prop :=
  ∀ σ : LinearOrder V, ∃ f : Fin m → V, ∀ i j, i < j → σ.lt (f i) (f j) ∧ T.arc (f j) (f i)

theorem Hit.not_orderable {V : Type*} {m : ℕ} {T : Tournament V} (h : Hit m T) :
    ¬ Orderable (⊤ : SimpleGraph (Fin m)) T := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, hf⟩ := h σ
  refine hσ ⟨f, fun i j hij => (hf i j hij).1, fun i j => ?_⟩
  simp only [SimpleGraph.top_adj]
  constructor
  · intro hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact Or.inl (hf i j h')
    · exact Or.inr (hf j i h')
  · rintro h' rfl
    exact T.irrefl _ (h'.elim (·.2) (·.2))

/-- `T` with a new vertex `none` that every old vertex points to. -/
def cone {V : Type*} (T : Tournament V) : Tournament (Option V) where
  arc
    | some u, some v => T.arc u v
    | some _, none => True
    | none, _ => False
  irrefl v := by cases v <;> simp [T.irrefl]
  asymm u v := by
    cases u <;> cases v <;> simp
    exact T.asymm _ _
  total u v h := by
    cases u <;> cases v <;> simp at h ⊢
    exact T.total _ _ h

/-- The tournament sits on a line: `K * L + r` places, and arcs shorter than `L` go forward. -/
structure Line {V : Type*} (K L r : ℕ) (T : Tournament V) (φ : V → ℕ) : Prop where
  inj : Function.Injective φ
  lt : ∀ v, φ v < K * L + r
  short : ∀ u v, φ u < φ v → φ v < φ u + L → T.arc u v

section Step

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Lab (V : Type) := Option V → ZMod 3

abbrev Pt (N : ℕ) (V : Type) := ZMod N × Lab V

/-- Offsets of a copy of `cone T`. -/
def off (L : ℕ) (φ : V → ℕ) : Option V → ℕ
  | none => 0
  | some v => L + φ v

def pt (N L : ℕ) (φ : V → ℕ) (i : Option V) : Pt N V := ((off L φ i : ℕ), Pi.single i 1)

theorem single_sidon {ι : Type*} [DecidableEq ι] {a b c d : ι} (hab : a ≠ b)
    (h : (Pi.single a 1 : ι → ZMod 3) - Pi.single b 1 = Pi.single c 1 - Pi.single d 1) :
    a = c ∧ b = d := by
  have h1 := congrFun h a
  have h2 := congrFun h b
  simp only [Pi.sub_apply, Pi.single_apply, ite_eq_left, ite_eq_right hab, ite_eq_right hab.symm] at h1 h2
  constructor
  · by_contra hc
    rw [ite_eq_right hc] at h1
    split_ifs at h1 <;> revert h1 <;> decide
  · by_contra hd
    rw [ite_eq_right hd] at h2
    split_ifs at h2 <;> revert h2 <;> decide

noncomputable def rk (V : Type) [Fintype V] [DecidableEq V] : Lab V ≃ Fin (Fintype.card (Lab V)) :=
  Fintype.equivFin _

/-- `q` is at the same place as `p` with a later label, or at most `L - 1` places after `p`. -/
def Short (N L : ℕ) (p q : Pt N V) : Prop :=
  (p.1 = q.1 ∧ rk V p.2 < rk V q.2) ∨ (p.1 ≠ q.1 ∧ (q.1 - p.1).val < L)

/-- The arc from `p` to `q` is prescribed by some copy of `cone T`. -/
def Presc (N L : ℕ) (T : Tournament V) (φ : V → ℕ) (p q : Pt N V) : Prop :=
  ∃ w i j, p = w + pt N L φ i ∧ q = w + pt N L φ j ∧ (cone T).arc i j

omit [Fintype V] in
theorem Presc.asymm {N L : ℕ} {T : Tournament V} {φ : V → ℕ} {p q : Pt N V}
    (h : Presc N L T φ p q) : ¬ Presc N L T φ q p := by
  rintro ⟨w', i', j', hq', hp', a'⟩
  obtain ⟨w, i, j, hp, hq, a⟩ := h
  have hij : i ≠ j := by rintro rfl; exact (cone T).irrefl _ a
  have e : (Pi.single i 1 : Lab V) - Pi.single j 1 = Pi.single j' 1 - Pi.single i' 1 := by
    have e1 : p.2 - q.2 = (Pi.single i 1 : Lab V) - Pi.single j 1 := by
      rw [hp, hq]; simp [pt]
    have e2 : p.2 - q.2 = (Pi.single j' 1 : Lab V) - Pi.single i' 1 := by
      rw [hp', hq']; simp [pt]
    rw [← e1, e2]
  obtain ⟨rfl, rfl⟩ := single_sidon hij e
  exact (cone T).asymm _ _ a a'

noncomputable def code (N : ℕ) [NeZero N] : Pt N V ≃ Fin (Fintype.card (Pt N V)) :=
  Fintype.equivFin _

theorem val_sub_add {N : ℕ} [NeZero N] {a b : ZMod N} (h : a ≠ b) :
    (a - b).val + (b - a).val = N := by
  have h' : a - b ≠ 0 := sub_ne_zero.2 h
  have : NeZero (a - b) := ⟨h'⟩
  have := ZMod.val_neg_of_ne_zero (a - b)
  rw [neg_sub] at this
  have := ZMod.val_lt (a - b)
  omega

theorem Short.asymm {N L : ℕ} [NeZero N] (hN : 2 * L ≤ N) {p q : Pt N V}
    (h : Short N L p q) : ¬ Short N L q p := by
  rintro (⟨e', h'⟩ | ⟨e', h'⟩) <;> rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · exact lt_asymm h h'
  · exact e e'.symm
  · exact e' e.symm
  · have := val_sub_add e
    omega

/-- The new tournament on `N` places around a circle. -/
noncomputable def big (N L : ℕ) [NeZero N] (hN : 2 * L ≤ N) (T : Tournament V) (φ : V → ℕ) :
    Tournament (Pt N V) where
  arc p q := Short N L p q ∨ (¬ Short N L p q ∧ ¬ Short N L q p ∧
    (Presc N L T φ p q ∨ (¬ Presc N L T φ p q ∧ ¬ Presc N L T φ q p ∧ code N p < code N q)))
  irrefl p := by
    rintro (h | ⟨-, -, h | ⟨-, -, h⟩⟩)
    · exact h.asymm hN h
    · exact h.asymm h
    · exact lt_irrefl _ h
  asymm p q := by
    rintro (h | ⟨h1, h2, h⟩) (h' | ⟨h1', h2', h'⟩)
    · exact h.asymm hN h'
    · exact h2' h
    · exact h2 h'
    · rcases h with h | ⟨h3, h4, h⟩ <;> rcases h' with h' | ⟨h3', h4', h'⟩
      · exact h.asymm h'
      · exact h4' h
      · exact h4 h'
      · exact lt_asymm h h'
  total p q hpq := by
    have := lt_or_gt_of_ne (fun h => hpq ((code (V := V) N).injective h))
    tauto

/-- Every translate of the pattern is a copy of `cone T`. -/
theorem big_arc {N K L r : ℕ} [NeZero N] (hNdef : N = (K + 1) * L + r) (hN : 2 * L ≤ N)
    (hL : 0 < L) {T : Tournament V} {φ : V → ℕ} (H : Line K L r T φ)
    (w : Pt N V) {i j : Option V} (a : (cone T).arc i j) :
    (big N L hN T φ).arc (w + pt _ L φ i) (w + pt _ L φ j) := by
  have hNe : N = K * L + L + r := by rw [hNdef]; ring
  have hlt : ∀ i, off L φ i < N := by
    rintro (_ | v)
    · simp only [off]; omega
    · have := H.lt v; simp only [off]; omega
  have hinj : ∀ i j, off L φ i = off L φ j → i = j := by
    rintro (_ | u) (_ | v) h <;> simp only [off] at h
    · rfl
    · omega
    · omega
    · rw [H.inj (by omega : φ u = φ v)]
  have hij : i ≠ j := by rintro rfl; exact (cone T).irrefl _ a
  have hne : ((off L φ i : ℕ) : ZMod N) ≠ ((off L φ j : ℕ) : ZMod N) := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt i), ZMod.val_natCast_of_lt (hlt j)] at this
    exact hij (hinj _ _ this)
  -- differences of offsets, larger minus smaller
  have hval : ∀ a b : ℕ, b ≤ a → a < N → ((a : ZMod N) - (b : ZMod N)).val = a - b := by
    intro a b h h'
    rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega)]
  have key : L ≤ (((off L φ i : ℕ) : ZMod N) - ((off L φ j : ℕ) : ZMod N)).val := by
    rcases i with _ | u
    · exact a.elim
    rcases j with _ | v
    · rw [hval (off L φ (some u)) (off L φ none) (by simp [off]) (hlt _)]; simp only [off]; omega
    have a' : T.arc u v := a
    have hu := H.lt u
    have hv := H.lt v
    rcases lt_or_ge (φ u) (φ v) with h | h
    · have e := val_sub_add hne
      rw [hval _ _ (by simp only [off]; omega) (hlt (some v))] at e
      simp only [off] at e ⊢
      omega
    · rw [hval _ _ (by simp only [off]; omega) (hlt (some u))]
      simp only [off]
      by_contra hcon
      have huv : φ u ≠ φ v := fun h => hij (by rw [H.inj h])
      exact T.asymm _ _ a' (H.short v u (by omega) (by omega))
  have hns : ¬ Short N L (w + pt N L φ j) (w + pt N L φ i) := by
    rintro (⟨e, -⟩ | ⟨-, e⟩)
    · exact hne (by simpa [pt] using e.symm)
    · have : (w + pt N L φ i).1 - (w + pt N L φ j).1 =
          ((off L φ i : ℕ) : ZMod N) - ((off L φ j : ℕ) : ZMod N) := by simp [pt]
      rw [this] at e
      omega
  by_cases hs : Short N L (w + pt N L φ i) (w + pt N L φ j)
  · exact Or.inl hs
  · exact Or.inr ⟨hs, hns, Or.inl ⟨w, i, j, rfl, rfl, a⟩⟩

theorem big_hit {N K L r : ℕ} [NeZero N] (hNdef : N = (K + 1) * L + r) (hN : 2 * L ≤ N)
    (hL : 0 < L) {T : Tournament V} {φ : V → ℕ} (H : Line K L r T φ) {m : ℕ} (h : Hit m T) :
    Hit (m + 1) (big N L hN T φ) := by
  intro σ
  obtain ⟨x, hx⟩ : ∃ x : Pt N V, ∀ y, σ.le x y := by
    let _ := σ
    exact Finite.exists_min (fun y : Pt N V => y)
  let w := x - pt _ L φ none
  have hw : w + pt _ L φ none = x := sub_add_cancel _ _
  let c : V → Pt N V := fun v => w + pt _ L φ (some v)
  have hc : ∀ u v, T.arc u v → (big N L hN T φ).arc (c u) (c v) := fun u v a =>
    big_arc hNdef hN hL H w (i := some u) (j := some v) a
  have hcx : ∀ v, (big N L hN T φ).arc (c v) x := fun v => by
    have := big_arc hNdef hN hL H w (i := some v) (j := none) trivial
    rwa [hw] at this
  have cinj : Function.Injective c := by
    intro u v huv
    by_contra hne
    rcases T.total u v hne with a | a
    · have := hc _ _ a; rw [huv] at this; exact (big N L hN T φ).irrefl _ this
    · have := hc _ _ a; rw [huv] at this; exact (big N L hN T φ).irrefl _ this
  obtain ⟨f, hf⟩ := h (@LinearOrder.lift' _ _ σ c cinj)
  have hxlt : ∀ v, σ.lt x (c v) := fun v => by
    refine @lt_of_le_of_ne _ σ.toPartialOrder _ _ (hx _) ?_
    intro e
    have := hcx v
    rw [← e] at this
    exact (big N L hN T φ).irrefl _ this
  refine ⟨Fin.cons x (fun i => c (f i)), ?_⟩
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
  · exact absurd hij (lt_irrefl _)
  · simpa using ⟨hxlt (f j), hcx (f j)⟩
  · exact absurd hij (Fin.not_lt_zero _)
  · have := hf i j (Fin.succ_lt_succ_iff.1 hij)
    simpa using ⟨this.1, hc _ _ this.2⟩

/-- Few vertices leave a gap on the circle, and the rest is `K + 1` short intervals. -/
theorem big_local {N K L r : ℕ} [NeZero N] (hNdef : N = (K + 1) * L + r) (hN : 2 * L ≤ N)
    (hL : 0 < L) (T : Tournament V) (φ : V → ℕ) {g : ℕ} (hr : (g + 1) * r ≤ L)
    (W : Finset (Pt N V)) (hW : W.card ≤ g) :
    ((big N L hN T φ).induce (W : Set (Pt N V))).DichromaticLE (K + 1) := by
  classical
  have hLN : L ≤ N := by omega
  -- a free block of `r` places
  obtain ⟨j, hj, hfree⟩ : ∃ j ≤ g, ∀ p ∈ W, ¬ (j * r ≤ p.1.val ∧ p.1.val < (j + 1) * r) := by
    by_contra hcon
    push Not at hcon
    choose! p hp h1 h2 using hcon
    have hinj : Set.InjOn p (Finset.range (g + 1) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a ≤ g := by simpa [Nat.lt_succ_iff] using ha
      have hb' : b ≤ g := by simpa [Nat.lt_succ_iff] using hb
      have a1 := h1 a ha'; have a2 := h2 a ha'
      have b1 := h1 b hb'; have b2 := h2 b hb'
      rw [hab] at a1 a2
      have e1 : a < b + 1 := lt_of_mul_lt_mul_right (a1.trans_lt b2) (Nat.zero_le r)
      have e2 : b < a + 1 := lt_of_mul_lt_mul_right (b1.trans_lt a2) (Nat.zero_le r)
      omega
    have := Finset.card_le_card_of_injOn p
      (fun a ha => hp a (by simpa [Nat.lt_succ_iff] using ha)) hinj
    simp at this
    omega
  have hs : (j + 1) * r ≤ L := (Nat.mul_le_mul_right r (by omega)).trans hr
  have hs' : (j + 1) * r = j * r + r := by ring
  let s : ZMod N := (((j + 1) * r : ℕ) : ZMod N)
  let t : Pt N V → ℕ := fun p => (p.1 - s).val
  have ht : ∀ p ∈ W, t p < (K + 1) * L := by
    intro p hp
    have hf := hfree p hp
    have hpN := ZMod.val_lt p.1
    have hp1 : ((p.1.val : ℕ) : ZMod N) = p.1 := ZMod.natCast_zmod_val _
    rcases le_or_gt ((j + 1) * r) p.1.val with h | h
    · have : t p = p.1.val - (j + 1) * r := by
        change (p.1 - s).val = _
        rw [← hp1, ← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega), hp1]
      have h0 : r ≤ (j + 1) * r := by omega
      omega
    · have hlt : p.1.val < j * r := by
        by_contra h'
        exact hf ⟨by omega, h⟩
      have : t p = p.1.val + N - (j + 1) * r := by
        change (p.1 - s).val = _
        have e : p.1 - s = ((p.1.val + N - (j + 1) * r : ℕ) : ZMod N) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, hp1, ZMod.natCast_self, add_zero]
        rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
  have hdiff : ∀ p q : Pt N V, t p ≤ t q → (q.1 - p.1).val = t q - t p := by
    intro p q h
    have e : q.1 - p.1 = ((t q - t p : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h]
      simp only [t, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt _))]
  have hteq : ∀ p q : Pt N V, t p = t q → p.1 = q.1 := by
    intro p q h
    exact sub_left_injective (ZMod.val_injective N h)
  -- the order inside one interval
  let less : Pt N V → Pt N V → Prop := fun p q => t p < t q ∨ (t p = t q ∧ rk V p.2 < rk V q.2)
  have hless : ∀ p q, less p q → t q < t p + L → (big N L hN T φ).arc p q := by
    rintro p q (h | ⟨h, h'⟩) hq
    · refine Or.inl (Or.inr ⟨fun e => ?_, ?_⟩)
      · have : t p = t q := by simp only [t, e]
        omega
      · rw [hdiff p q h.le]; omega
    · exact Or.inl (Or.inl ⟨hteq _ _ h, h'⟩)
  have htri : ∀ p q, p ≠ q → less p q ∨ less q p := by
    intro p q hpq
    rcases lt_trichotomy (t p) (t q) with h | h | h
    · exact Or.inl (Or.inl h)
    · have : rk V p.2 ≠ rk V q.2 := fun e =>
        hpq (Prod.ext (hteq _ _ h) ((rk V).injective e))
      rcases lt_or_gt_of_ne this with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  have hback : ∀ p q, (big N L hN T φ).arc p q → t p < t q + L → less p q := by
    intro p q a h
    have hpq : p ≠ q := by rintro rfl; exact (big N L hN T φ).irrefl _ a
    refine (htri p q hpq).resolve_right fun h' => ?_
    exact (big N L hN T φ).asymm _ _ a (hless q p h' h)
  refine ⟨fun p => ⟨t p.1 / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht p.1 p.2)⟩, ?_⟩
  intro i u hu v hv x hx huv hvx
  have hnear : ∀ p q : (W : Set (Pt N V)), t p.1 / L = i.val → t q.1 / L = i.val →
      t p.1 < t q.1 + L := by
    intro p q hp hq
    have h1 := Nat.div_add_mod (t p.1) L
    have h2 := Nat.div_add_mod (t q.1) L
    have h3 := Nat.mod_lt (t p.1) hL
    rw [hp] at h1; rw [hq] at h2
    omega
  have hu' : t u.1 / L = i.val := congrArg Fin.val hu
  have hv' : t v.1 / L = i.val := congrArg Fin.val hv
  have hx' : t x.1 / L = i.val := congrArg Fin.val hx
  have l1 := hback _ _ huv (hnear _ _ hu' hv')
  have l2 := hback _ _ hvx (hnear _ _ hv' hx')
  refine hless _ _ ?_ (hnear _ _ hx' hu')
  rcases l1 with l1 | ⟨e1, l1⟩ <;> rcases l2 with l2 | ⟨e2, l2⟩
  · exact Or.inl (l1.trans l2)
  · exact Or.inl (e2 ▸ l1)
  · exact Or.inl (e1 ▸ l2)
  · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩

local notation "κ" => Fintype.card (Lab V)

/-- Cutting the circle open gives a line again. -/
theorem big_line {N K L r : ℕ} [NeZero N] (hNdef : N = (K + 1) * L + r) (hN : 2 * L ≤ N)
    (hL : 0 < L) (T : Tournament V) (φ : V → ℕ) :
    Line (K + 1) ((L - 1) * Fintype.card (Lab V)) ((K + 1 + r) * Fintype.card (Lab V))
      (big N L hN T φ) (fun p => p.1.val * Fintype.card (Lab V) + (rk V p.2).val) := by
  have key : ∀ p q : Pt N V, p.1.val * κ + (rk V p.2).val < q.1.val * κ + (rk V q.2).val →
      p.1.val ≤ q.1.val := by
    intro p q hpq
    by_contra hcon
    have h1 : (q.1.val + 1) * κ ≤ p.1.val * κ := Nat.mul_le_mul_right κ (by omega)
    have h2 := (rk V q.2).isLt
    rw [add_mul, one_mul] at h1
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    have hpq : p.1.val * κ + (rk V p.2).val = q.1.val * κ + (rk V q.2).val := hpq
    have h1 := (rk V p.2).isLt
    have h2 := (rk V q.2).isLt
    have e : p.1.val = q.1.val := by
      rcases lt_trichotomy p.1.val q.1.val with h' | h' | h'
      · have : (p.1.val + 1) * κ ≤ q.1.val * κ := Nat.mul_le_mul_right κ h'
        rw [add_mul, one_mul] at this
        omega
      · exact h'
      · have : (q.1.val + 1) * κ ≤ p.1.val * κ := Nat.mul_le_mul_right κ h'
        rw [add_mul, one_mul] at this
        omega
    rw [e] at hpq
    exact Prod.ext (ZMod.val_injective N e) ((rk V).injective (Fin.ext (by omega)))
  · intro p
    have h1 := (rk V p.2).isLt
    have h2 : (p.1.val + 1) * κ ≤ N * κ := Nat.mul_le_mul_right κ (ZMod.val_lt p.1)
    have h3 : N * κ = (K + 1) * ((L - 1) * κ) + (K + 1 + r) * κ := by
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
      rw [hNdef]; simp only [Nat.add_sub_cancel]; ring
    rw [add_mul, one_mul] at h2
    change p.1.val * κ + (rk V p.2).val < _
    omega
  · intro p q h1 h2
    have h1 : p.1.val * κ + (rk V p.2).val < q.1.val * κ + (rk V q.2).val := h1
    have h2 : q.1.val * κ + (rk V q.2).val < p.1.val * κ + (rk V p.2).val + (L - 1) * κ := h2
    have hle := key p q h1
    have hp := (rk V p.2).isLt
    by_cases e : p.1.val = q.1.val
    · rw [e] at h1
      exact Or.inl (Or.inl ⟨ZMod.val_injective N e, by rw [Fin.lt_def]; omega⟩)
    · refine Or.inl (Or.inr ⟨fun e' => e (by rw [e']), ?_⟩)
      have hsub : (q.1 - p.1).val = q.1.val - p.1.val := ZMod.val_sub hle
      rw [hsub]
      by_contra hcon
      have h3 : (p.1.val + L) * κ ≤ q.1.val * κ := Nat.mul_le_mul_right κ (by omega)
      have h4 : (p.1.val + L) * κ = p.1.val * κ + (L - 1) * κ + κ := by
        obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega

end Step

/-- The induction hypothesis, with `r` as small as we like compared with `L`. -/
def Good (K : ℕ) : Prop :=
  ∀ R : ℕ, ∃ (V : Type) (_ : Fintype V) (T : Tournament V) (φ : V → ℕ) (L r : ℕ),
    0 < L ∧ R * (r + 1) ≤ L ∧ Line K L r T φ ∧ Hit (K + 1) T

theorem C3_hit : Hit 2 C3 := by
  intro σ
  by_contra hcon
  have key : ∀ u v : Fin 3, C3.arc u v → σ.lt u v := by
    intro u v huv
    rcases (@lt_trichotomy _ σ u v) with h1 | h1 | h1
    · exact h1
    · exact absurd (h1 ▸ huv) (C3.irrefl _)
    · refine absurd ⟨![v, u], ?_⟩ hcon
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      exact ⟨h1, huv⟩
  have a := key 0 1 (by simp [C3])
  have b := key 1 2 (by simp [C3])
  have c := key 2 0 (by simp [C3])
  exact @lt_irrefl _ σ.toPreorder _
    (@lt_trans _ σ.toPreorder _ _ _ (@lt_trans _ σ.toPreorder _ _ _ a b) c)

theorem good_one : Good 1 := by
  intro R
  refine ⟨Fin 3, inferInstance, C3, ![0, 1, 2 * R + 2], 2 * R + 2, 1, by omega, by omega,
    ⟨?_, ?_, ?_⟩, C3_hit⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  · intro v
    fin_cases v <;> simp
  · intro u v h1 h2
    fin_cases u <;> fin_cases v <;> simp [C3] at h1 h2 ⊢

theorem good_succ {K : ℕ} (hK : 1 ≤ K) (H : Good K) : Good (K + 1) := by
  classical
  intro R
  obtain ⟨V, _, T, φ, L, r, hL, hR, hline, hhit⟩ := H (R * (K + 2) + 1)
  have hN : 2 * L ≤ (K + 1) * L + r :=
    (Nat.mul_le_mul_right L (by omega : 2 ≤ K + 1)).trans (Nat.le_add_right _ _)
  have : NeZero ((K + 1) * L + r) := ⟨by omega⟩
  have hcard : 0 < Fintype.card (Lab V) := Fintype.card_pos
  have h1 : R * (K + 2 + r) + 1 ≤ L := by
    refine le_trans ?_ hR
    nlinarith [Nat.zero_le (R * K * r), Nat.zero_le (R * r), Nat.zero_le r]
  have h2 : R * (K + 2 + r) ≤ L - 1 := by omega
  by_cases hL1 : L = 1
  · have hR0 : R = 0 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · exact h
      · have := Nat.mul_le_mul h (by omega : 1 ≤ K + 2 + r)
        omega
    subst hR0
    obtain ⟨V, _, T, φ, L, r, hL, hR, hline, hhit⟩ := H 2
    have hN : 2 * L ≤ (K + 1) * L + r :=
      (Nat.mul_le_mul_right L (by omega : 2 ≤ K + 1)).trans (Nat.le_add_right _ _)
    have : NeZero ((K + 1) * L + r) := ⟨by omega⟩
    exact ⟨_, inferInstance, _, _, _, _, Nat.mul_pos (by omega) Fintype.card_pos, by simp,
      big_line rfl hN hL T φ, big_hit rfl hN hL hline hhit⟩
  refine ⟨_, inferInstance, _, _, _, _, Nat.mul_pos (by omega) hcard, ?_,
    big_line rfl hN hL T φ, big_hit rfl hN hL hline hhit⟩
  calc R * ((K + 1 + r) * Fintype.card (Lab V) + 1)
      ≤ R * ((K + 2 + r) * Fintype.card (Lab V)) := by
        refine Nat.mul_le_mul_left R ?_
        nlinarith
    _ = R * (K + 2 + r) * Fintype.card (Lab V) := by ring
    _ ≤ (L - 1) * Fintype.card (Lab V) := Nat.mul_le_mul_right _ h2

theorem good (K : ℕ) (hK : 1 ≤ K) : Good K := by
  induction K, hK using Nat.le_induction with
  | base => exact good_one
  | succ K hK ih => exact good_succ hK ih

/-- The gap for complete graphs: globally bad, locally `(k - 1)`-colourable. -/
theorem gap_top {K : ℕ} (hK : 2 ≤ K) (g : ℕ) :
    ∃ (n : ℕ) (T : Tournament (Fin n)), ¬ Orderable (⊤ : SimpleGraph (Fin (K + 1))) T ∧
      ∀ W : Finset (Fin n), W.card ≤ g → (T.induce (W : Set (Fin n))).DichromaticLE K := by
  classical
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨V, _, T, φ, L, r, hL, hR, hline, hhit⟩ := good K (by omega) (g + 1)
  have hN : 2 * L ≤ (K + 1) * L + r :=
    (Nat.mul_le_mul_right L (by omega : 2 ≤ K + 1)).trans (Nat.le_add_right _ _)
  have : NeZero ((K + 1) * L + r) := ⟨by omega⟩
  have hr : (g + 1) * r ≤ L := (Nat.mul_le_mul_left _ (Nat.le_succ r)).trans hR
  have h1 := (big_hit rfl hN hL hline hhit).not_orderable
  have h2 := fun W => big_local rfl hN hL T φ hr W
  generalize big ((K + 1) * L + r) L hN T φ = S at h1 h2
  let E := Fintype.equivFin (Pt ((K + 1) * L + r) V)
  let T' : Tournament (Fin (Fintype.card (Pt ((K + 1) * L + r) V))) :=
    { arc := fun u v => S.arc (E.symm u) (E.symm v)
      irrefl := fun v => S.irrefl _
      asymm := fun u v => S.asymm _ _
      total := fun u v h => S.total _ _ (fun h' => h (E.symm.injective h')) }
  refine ⟨_, T', fun h => h1 ?_, fun W hW => ?_⟩
  · exact h.comap E E.injective (fun u v => by simp [T'])
  · obtain ⟨c, hc⟩ := h2 (W.map E.symm.toEmbedding) (by simpa using hW)
    refine ⟨fun v => c ⟨E.symm v.1, by simp⟩, ?_⟩
    intro i u hu v hv w hw huv hvw
    exact hc i ⟨E.symm u.1, _⟩ hu ⟨E.symm v.1, _⟩ hv ⟨E.symm w.1, _⟩ hw huv hvw

/-- The case that was cited before. -/
theorem complete_case : CitedCompleteCase := by
  intro k hk
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  intro hfin
  obtain ⟨g, hg⟩ := (hfin.image classSize).bddAbove
  obtain ⟨n, T, h1, h2⟩ := gap_top (by omega : 2 ≤ q) g
  obtain ⟨W, T', h3, h4⟩ := exists_minimal _ T h1
  have h5 : W.card ≤ g := hg ⟨⟦⟨W.card, T'⟩⟧, ⟨⟨W.card, T'⟩, rfl, h4⟩, rfl⟩
  exact h3 (lemma2 _ _ (h2 W h5))

/-- The whole Theorem: every ordered graph `B` on at least three vertices, with no assumption. -/
theorem full : FullStatement := full_of_cited complete_case

#print axioms complete_case
#print axioms full

end BACK
