import CCExt.Relations

/-! # Lemma 3: many disjoint generators of one length give quadratically many lines -/

namespace CCExt

universe u
variable {V : Type u} [MetricSpace V] {ι : Type*} {p : ι → Bool → V} {l : ℝ} {L : Set V}

/-- Both ends of generator `r` are on `E`. -/
def Full (p : ι → Bool → V) (E : Set V) (r : ι) : Prop := ∀ w, p r w ∈ E
/-- Exactly one end of generator `r` is on `E`. -/
def Single (p : ι → Bool → V) (E : Set V) (r : ι) : Prop := ∃ w, p r w ∈ E ∧ p r (!w) ∉ E

lemma mem_line_rot {a b v : V} (h : v ∈ line a b) : b ∈ line a v := by
  rw [mem_line] at *; rw [dist_comm v b]
  rcases h with h | h | h
  · right; left; linarith
  · left; linarith
  · right; right; linarith

lemma Family.gen' (h : Family p l L) (i : ι) (s : Bool) : line (p i s) (p i !s) = L := by
  cases s
  · exact h.gen i
  · rw [line_comm]; exact h.gen i

lemma Family.mem_L (h : Family p l L) (i : ι) (s : Bool) : p i s ∈ L := by
  rw [← h.gen' i s]; exact left_mem _ _

lemma Family.full_left (h : Family p l L) (i j : ι) (s t : Bool) :
    Full p (line (p i s) (p j t)) i := by
  intro w
  by_cases hw : w = s
  · subst hw; exact left_mem _ _
  · have : w = !s := by cases w <;> cases s <;> simp_all
    subst this
    apply mem_line_rot; rw [h.gen' i s]; exact h.mem_L j t

lemma Family.full_right (h : Family p l L) (i j : ι) (s t : Bool) :
    Full p (line (p i s) (p j t)) j := by
  rw [line_comm]; exact h.full_left j i t s

/-- The private line of a pair of indices, from (A) and (B). -/
lemma private_of_AB (h : Family p l L) {i j : ι} {s t s₁ t₁ : Bool}
    (hA : ∀ r, r ≠ i → r ≠ j → Full p (line (p i s₁) (p j t₁)) r →
      Single p (line (p i s) (p j t)) r)
    (hB : ∀ i' j' s' t', i' ≠ j' → i' ≠ i → i' ≠ j →
      line (p i' s') (p j' t') = line (p i s) (p j t) →
      ∀ r, ¬ Single p (line (p i s) (p j t)) r) :
    ∃ E : Set V, (∃ s t, E = line (p i s) (p j t)) ∧
      ∀ i' j' s' t', i' ≠ j' → E = line (p i' s') (p j' t') →
        (i' = i ∨ i' = j) ∧ (j' = i ∨ j' = j) := by
  by_cases hq : ∃ i' j' s' t', i' ≠ j' ∧ i' ≠ i ∧ i' ≠ j ∧
      line (p i' s') (p j' t') = line (p i s) (p j t)
  · obtain ⟨i', j', s', t', h1, h2, h3, h4⟩ := hq
    have hS := hB i' j' s' t' h1 h2 h3 h4
    refine ⟨_, ⟨s₁, t₁, rfl⟩, ?_⟩
    intro a b s' t' _ hE
    constructor
    · by_contra hc; push Not at hc
      exact hS a (hA a hc.1 hc.2 (hE ▸ h.full_left a b s' t'))
    · by_contra hc; push Not at hc
      exact hS b (hA b hc.1 hc.2 (hE ▸ h.full_right a b s' t'))
  · refine ⟨_, ⟨s, t, rfl⟩, ?_⟩
    intro a b s' t' hab hE
    constructor
    · by_contra hc; push Not at hc
      exact hq ⟨a, b, s', t', hab, hc.1, hc.2, hE.symm⟩
    · by_contra hc; push Not at hc
      exact hq ⟨b, a, t', s', hab.symm, hc.1, hc.2, by rw [line_comm]; exact hE.symm⟩

/-- Private lines give the count. -/
lemma count_of_private [Finite V] [Fintype ι] (h : Family p l L)
    (hp : ∀ i j, i ≠ j → ∃ E : Set V, (∃ s t, E = line (p i s) (p j t)) ∧
      ∀ i' j' s' t', i' ≠ j' → E = line (p i' s') (p j' t') →
        (i' = i ∨ i' = j) ∧ (j' = i ∨ j' = j)) :
    Fintype.card ι * (Fintype.card ι - 1) ≤ 2 * (lines V).ncard := by
  classical
  have hp' : ∀ x : ι × ι, x.1 ≠ x.2 → ∃ E : Set V, (∃ s t, E = line (p x.1 s) (p x.2 t)) ∧
      ∀ i' j' s' t', i' ≠ j' → E = line (p i' s') (p j' t') →
        (i' = x.1 ∨ i' = x.2) ∧ (j' = x.1 ∨ j' = x.2) := fun x hx => hp x.1 x.2 hx
  choose! E hE hpriv using hp'
  have hfin : (lines V).Finite := Set.toFinite _
  have h1 := Finset.card_le_mul_card_image (f := E) (Finset.univ : Finset ι).offDiag 2 ?_
  · have h2 : ((Finset.univ : Finset ι).offDiag.image E).card ≤ (lines V).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      apply Finset.card_le_card
      intro M hM
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hM
      have hx := (Finset.mem_offDiag.1 hx).2.2
      obtain ⟨s, t, e⟩ := hE x hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨_, _, h.ne _ _ hx s t, e⟩
    rw [Finset.offDiag_card, Finset.card_univ] at h1
    rw [Nat.mul_sub_one]
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  · intro M hM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hM
    have hx := (Finset.mem_offDiag.1 hx).2.2
    refine (Finset.card_le_card (t := {x, (x.2, x.1)}) ?_).trans Finset.card_le_two
    intro z hz
    obtain ⟨hz, hzE⟩ := Finset.mem_filter.1 hz
    have hz := (Finset.mem_offDiag.1 hz).2.2
    obtain ⟨s, t, e⟩ := hE z hz
    obtain ⟨h1, h2⟩ := hpriv x hx z.1 z.2 s t hz (hzE ▸ e)
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := z
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at *
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

/-! ## All purple -/

section purple

/-- All cross pairs satisfy the complementary-distance identity. -/
def AllP (p : ι → Bool → V) (l : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ s t, dist (p i s) (p j t) + dist (p i s) (p j !t) = l

lemma allP_of (h : ∀ i j, i ≠ j → Rel Purple4 p l i j) : AllP p l := by
  intro i j hij s t
  obtain ⟨h1, h2, h3⟩ := h i j hij
  cases s <;> cases t <;> simp only [Bool.not_true, Bool.not_false] <;> linarith

lemma AllP.flip (h : AllP p l) {i j : ι} (hij : i ≠ j) (s t : Bool) :
    dist (p i s) (p j t) + dist (p i !s) (p j t) = l := by
  have := h j i hij.symm t s
  rwa [dist_comm (p j t), dist_comm (p j t)] at this

def FullP (p : ι → Bool → V) (i : ι) (s : Bool) (j : ι) (t : Bool) (r : ι) : Prop :=
  ∀ w, dist (p i s) (p r w) + dist (p i s) (p j t) = dist (p j t) (p r w) ∨
    dist (p j t) (p r w) + dist (p i s) (p j t) = dist (p i s) (p r w)

def SingP (p : ι → Bool → V) (l : ℝ) (i : ι) (s : Bool) (j : ι) (t : Bool) (r : ι) : Prop :=
  ∀ w, dist (p i s) (p r w) + dist (p j t) (p r w) = dist (p i s) (p j t) ∨
    dist (p i s) (p r w) + dist (p j t) (p r w) = 2 * l - dist (p i s) (p j t)

variable (h : Family p l L) (hP : AllP p l)
include h hP

lemma P_lt {i j : ι} (hij : i ≠ j) (s t : Bool) : dist (p i s) (p j t) < l := by
  have := hP i j hij s t; have := h.dpos hij s !t; linarith

lemma fullP_of {i j r : ι} (hij : i ≠ j) (hi : r ≠ i) (hj : r ≠ j) {s t : Bool}
    (hF : Full p (line (p i s) (p j t)) r) : FullP p i s j t r := by
  intro w
  have h1 := mem_line.1 (hF w)
  have h2 := mem_line.1 (hF !w)
  have e1 := hP i r hi.symm s w
  have e2 := hP j r hj.symm t w
  have := P_lt h hP hij s t
  rcases h1 with h1 | h1 | h1
  · rcases h2 with h2 | h2 | h2
    · exfalso; linarith
    · left; linarith
    · right; linarith
  · right; linarith
  · left; linarith

lemma singP_of {i j r : ι} (hi : r ≠ i) (hj : r ≠ j) {s t : Bool}
    (hF : Single p (line (p i s) (p j t)) r) : SingP p l i s j t r := by
  obtain ⟨w, h1, h2⟩ := hF
  have h1 := mem_line.1 h1
  rw [mem_line] at h2
  have e1 := hP i r hi.symm s w
  have e2 := hP j r hj.symm t w
  have key : dist (p i s) (p r w) + dist (p j t) (p r w) = dist (p i s) (p j t) := by
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inr (Or.inr (by linarith))) h2
    · exact absurd (Or.inr (Or.inl (by linarith))) h2
  intro w'
  by_cases hw : w' = w
  · subst hw; left; exact key
  · have : w' = !w := by cases w <;> cases w' <;> simp_all
    subst this; right; linarith

omit h in
/-- (A) for purple families. -/
lemma purple_A {i j r : ι} (hij : i ≠ j) (hi : r ≠ i) (hj : r ≠ j) {s t : Bool}
    (hlt : ∀ i j, i ≠ j → ∀ s t, dist (p i s) (p j t) < l ∧ 0 < dist (p i s) (p j t))
    (hF : FullP p i s j (!t) r) : Single p (line (p i s) (p j t)) r := by
  have h1 := hF false
  have a1 := hP i r hi.symm s false
  have a2 := hP j r hj.symm t false
  have a3 := hP.flip hj.symm t false
  have a4 := hP.flip hj.symm t true
  have a5 := hP i j hij s t
  have b1 := hlt i r hi.symm s false
  have b2 := hlt j r hj.symm t false
  have b3 := hlt i j hij s t
  simp only [Bool.not_false] at a1 a2
  unfold Single
  simp only [mem_line, C]
  rcases h1 with h1 | h1
  · refine ⟨false, Or.inl ?_, ?_⟩
    · linarith
    · simp only [Bool.not_false]; rintro (e | e | e) <;> linarith
  · refine ⟨true, Or.inl ?_, ?_⟩
    · linarith
    · simp only [Bool.not_true]; rintro (e | e | e) <;> linarith

omit h in
lemma fullP_flip {i j r : ι} (hij : i ≠ j) (hi : r ≠ i) (hj : r ≠ j) {s t : Bool}
    (hF : FullP p i s j t r) : FullP p i (!s) j (!t) r := by
  intro w
  have a1 := hP.flip hi.symm s w
  have a2 := hP.flip hj.symm t w
  have a3 := hP i j hij s t
  have a4 := hP.flip hij s !t
  rcases hF w with h1 | h1
  · right; linarith
  · left; linarith

omit h in
lemma singP_flip {i j r : ι} (hij : i ≠ j) (hi : r ≠ i) (hj : r ≠ j) {s t : Bool}
    (hF : SingP p l i s j t r) : SingP p l i (!s) j (!t) r := by
  intro w
  have a1 := hP.flip hi.symm s w
  have a2 := hP.flip hj.symm t w
  have a3 := hP i j hij s t
  have a4 := hP.flip hij s !t
  rcases hF w with h1 | h1
  · right; linarith
  · left; linarith

lemma purple_B_core {i j i' j' r : ι} {s t s' t' : Bool} (hij : i ≠ j) (hij' : i' ≠ j')
    (hi : i' ≠ i) (hj : i' ≠ j) (r1 : r ≠ i) (r2 : r ≠ j) (r3 : r ≠ i') (r4 : r ≠ j')
    (H2 : j' ≠ i → j' ≠ j → FullP p i s j t j')
    (H3 : j' ≠ i → FullP p i' s' j' t' i) (H4 : j' ≠ j → FullP p i' s' j' t' j)
    (H5 : SingP p l i s j t r) (H6 : SingP p l i' s' j' t' r)
    (H7 : dist (p i' s') (p i s) + dist (p i s) (p j t) = dist (p i' s') (p j t)) : False := by
  have hx := h.dpos hij s t
  have hw := h.dpos hi s' s
  have hlt := P_lt h hP hj s' t
  obtain ⟨w, hr⟩ : ∃ w, dist (p i s) (p r w) + dist (p j t) (p r w) = dist (p i s) (p j t) := by
    rcases H5 false with h1 | h1
    · exact ⟨false, h1⟩
    · have e1 := hP i r r1.symm s false
      have e2 := hP j r r2.symm t false
      exact ⟨true, by simp only [Bool.not_false] at e1 e2; linarith⟩
  have hpr := h.dpos r1.symm s w
  have hqr := h.dpos r2.symm t w
  -- the distance from `p' = p i' s'` to `r`
  have k1 : dist (p i' s') (p r w) = dist (p i' s') (p i s) + dist (p i s) (p r w) := by
    have t1 := dist_triangle (p i' s') (p i s) (p r w)
    have t2 := dist_triangle_right (p i' s') (p j t) (p r w)
    linarith
  have hlt' := P_lt h hP r3.symm s' w
  have S := H6 w
  by_cases c1 : j' = j
  · subst c1
    by_cases c2 : t' = t
    · subst c2
      have := H3 hij.symm s
      rw [dist_comm (p j' t') (p i s)] at this
      rcases this with e | e <;> linarith
    · have : t' = !t := by cases t <;> cases t' <;> simp_all
      subst this
      have e1 := hP i' j' hj s' t
      have e2 := hP.flip r2.symm t w
      rcases S with S | S <;> linarith
  by_cases c3 : j' = i
  · subst c3
    by_cases c2 : t' = s
    · subst c2
      rcases S with S | S <;> linarith
    · have : t' = !s := by cases s <;> cases t' <;> simp_all
      subst this
      have e1 := hP i' j' hi s' s
      have e2 := hP.flip hij s t
      rcases H4 c1 t with e | e <;> linarith
  have g := H2 c3 c1 t'
  have hy := h.dpos (Ne.symm c3) s t'
  have hy' := h.dpos (Ne.symm c1) t t'
  have hly := P_lt h hP (Ne.symm c3) s t'
  rcases g with g | g
  · have k2 : dist (p j' t') (p r w) = dist (p i s) (p j' t') + dist (p i s) (p r w) := by
      have t1 := dist_triangle_left (p j' t') (p r w) (p i s)
      have t2 := dist_triangle_right (p j t) (p j' t') (p r w)
      linarith
    have per := dist_triangle_right (p i' s') (p j' t') (p j !t)
    have e1 := hP i' j hj s' t
    have e2 := hP j' j c1 t' t
    rw [dist_comm (p j' t') (p j t)] at e2
    have t3 := dist_triangle_left (p i' s') (p j' t') (p i s)
    rw [dist_comm (p i s) (p i' s')] at t3
    rcases S with S | S <;> linarith
  · have k2 : dist (p j' t') (p r w) = dist (p j t) (p j' t') + dist (p j t) (p r w) := by
      have t1 := dist_triangle_left (p j' t') (p r w) (p j t)
      have t2 := dist_triangle_right (p i s) (p j' t') (p r w)
      linarith
    have f := H3 c3 s
    rw [dist_comm (p j' t') (p i s)] at f
    rcases S with S | S <;> rcases f with f | f <;> linarith

lemma purple_B {i j i' j' : ι} {s t s' t' : Bool} (hij : i ≠ j) (hij' : i' ≠ j')
    (hi : i' ≠ i) (hj : i' ≠ j) (hE : line (p i' s') (p j' t') = line (p i s) (p j t)) (r : ι) :
    ¬ Single p (line (p i s) (p j t)) r := by
  intro hS
  have notfull : ∀ a, Full p (line (p i s) (p j t)) a → r ≠ a := by
    rintro a ha rfl
    obtain ⟨w, _, h2⟩ := hS
    exact h2 (ha _)
  have r1 := notfull i (h.full_left i j s t)
  have r2 := notfull j (h.full_right i j s t)
  have r3 := notfull i' (hE ▸ h.full_left i' j' s' t')
  have r4 := notfull j' (hE ▸ h.full_right i' j' s' t')
  have H1 := fullP_of h hP hij hi hj (hE ▸ h.full_left i' j' s' t')
  have H2 : j' ≠ i → j' ≠ j → FullP p i s j t j' := fun a b =>
    fullP_of h hP hij a b (hE ▸ h.full_right i' j' s' t')
  have H3 : j' ≠ i → FullP p i' s' j' t' i := fun a =>
    fullP_of h hP hij' hi.symm a.symm (hE ▸ h.full_left i j s t)
  have H4 : j' ≠ j → FullP p i' s' j' t' j := fun a =>
    fullP_of h hP hij' hj.symm a.symm (hE ▸ h.full_right i j s t)
  have H5 := singP_of h hP r1 r2 hS
  have H6 : SingP p l i' s' j' t' r := singP_of h hP r3 r4 (hE ▸ hS)
  rcases H1 s' with e | e
  · refine purple_B_core h hP hij hij' hi hj r1 r2 r3 r4 H2 H3 H4 H5 H6 ?_
    rw [dist_comm (p i' s'), dist_comm (p i' s')]; exact e
  · refine purple_B_core h hP (s' := !s') (t' := !t') hij hij' hi hj r1 r2 r3 r4 H2
      (fun a => fullP_flip hP hij' hi.symm a.symm (H3 a))
      (fun a => fullP_flip hP hij' hj.symm a.symm (H4 a)) H5
      (singP_flip hP hij' r3 r4 H6) ?_
    have e1 := hP i i' hi.symm s s'
    have e2 := hP j i' hj.symm t s'
    rw [dist_comm (p i' !s'), dist_comm (p i' !s')]; linarith

lemma purple_private {i j : ι} (hij : i ≠ j) :
    ∃ E : Set V, (∃ s t, E = line (p i s) (p j t)) ∧
      ∀ i' j' s' t', i' ≠ j' → E = line (p i' s') (p j' t') →
        (i' = i ∨ i' = j) ∧ (j' = i ∨ j' = j) := by
  apply private_of_AB h (s := false) (t := false) (s₁ := false) (t₁ := true)
  · intro r hi hj hF
    exact purple_A hP hij hi hj (fun a b hab s t => ⟨P_lt h hP hab s t, h.dpos hab s t⟩)
      (fullP_of h hP hij hi hj hF)
  · intro i' j' s' t' hij' hi hj hE r
    exact purple_B h hP hij hij' hi hj hE r

end purple

/-! ## All red -/

section red

/-- Near lengths `y` and signs `σ` of an all-red family. -/
structure RedD (p : ι → Bool → V) (l : ℝ) (y : ι → ι → ℝ) (σ : ι → ι → Bool) : Prop where
  d : ∀ i j, i ≠ j → ∀ s t, dist (p i s) (p j t) = if (s ^^ t) = σ i j then y i j else l + y i j
  ysymm : ∀ i j, y i j = y j i
  ssymm : ∀ i j, σ i j = σ j i
  pos : ∀ i j, i ≠ j → 0 < y i j
  le : ∀ i j, i ≠ j → y i j ≤ l

lemma redD_of (h : Family p l L) (hr : ∀ i j, i ≠ j → Rel Red4 p l i j) :
    ∃ y σ, RedD p l y σ := by
  classical
  have hl := h.pos
  refine ⟨fun i j => if i = j then 0 else min (dist (p i false) (p j false)) (dist (p i true) (p j false)),
    fun i j => if i = j then false else
      decide (dist (p i true) (p j false) < dist (p i false) (p j false)), ?_⟩
  constructor
  · intro i j hij s t
    obtain ⟨h1, h2, h3⟩ := hr i j hij
    simp only [hij, ite_false]
    rcases h3 with h3 | h3
    · have e : ¬ (dist (p i true) (p j false) < dist (p i false) (p j false)) := by linarith
      rw [min_eq_left (by linarith)]
      cases s <;> cases t <;> simp [e] <;> linarith
    · have e : (dist (p i true) (p j false) < dist (p i false) (p j false)) := by linarith
      rw [min_eq_right (by linarith)]
      cases s <;> cases t <;> simp [e] <;> linarith
  · intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨h1, h2, h3⟩ := hr i j hij
      simp only [hij, Ne.symm hij, ite_false, dist_comm (p j false), dist_comm (p j true), h2]
  · intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨h1, h2, h3⟩ := hr i j hij
      simp only [hij, Ne.symm hij, ite_false, dist_comm (p j false), dist_comm (p j true), h2]
  · intro i j hij
    simp only [hij, ite_false]
    exact lt_min (h.dpos hij _ _) (h.dpos hij _ _)
  · intro i j hij
    simp only [hij, ite_false]
    obtain ⟨h1, h2, h3⟩ := hr i j hij
    have a1 := h.diam i j false false
    have a2 := h.diam i j true false
    rcases h3 with h3 | h3
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

variable {y : ι → ι → ℝ} {σ : ι → ι → Bool} (hl : 0 < l) (H : RedD p l y σ)

/-- The triple is negative. -/
def Neg3 (σ : ι → ι → Bool) (i j r : ι) : Prop := (σ i j ^^ σ i r ^^ σ j r) = true

include H

lemma neg_swap {i j r : ι} (hn : Neg3 σ i j r) : Neg3 σ j i r := by
  unfold Neg3 at *; rw [H.ssymm j i, ← hn]; cases σ i j <;> cases σ i r <;> cases σ j r <;> rfl

lemma neg_rot {i j r : ι} (hn : Neg3 σ i j r) : Neg3 σ j r i := by
  unfold Neg3 at *; rw [H.ssymm j i, H.ssymm r i, ← hn]
  cases σ i j <;> cases σ i r <;> cases σ j r <;> rfl

lemma neg_ineq {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) (hn : Neg3 σ i j r) :
    l + y j r ≤ y i j + y i r := by
  have t := dist_triangle_left (p j (σ i j)) (p r (σ i r)) (p i false)
  rw [H.d j r hjr, H.d i j hij, H.d i r hir] at t
  unfold Neg3 at hn
  revert hn t
  cases σ i j <;> cases σ i r <;> cases σ j r <;> simp

lemma neg_eq {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) (hn : Neg3 σ i j r) :
    y i j = l ∧ y i r = l ∧ y j r = l := by
  have h1 := neg_ineq H hij hir hjr hn
  have h2 := neg_ineq H hjr hij.symm hir.symm (neg_rot H hn)
  have h3 := neg_ineq H hir.symm hjr.symm hij (neg_rot H (neg_rot H hn))
  have e1 := H.ysymm r i
  have e2 := H.ysymm j i
  have e3 := H.ysymm r j
  have l1 := H.le i j hij
  have l2 := H.le i r hir
  have l3 := H.le j r hjr
  refine ⟨?_, ?_, ?_⟩ <;> linarith

include hl in
lemma y_tri {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) : y i j ≤ y i r + y j r := by
  by_cases hn : Neg3 σ i j r
  · obtain ⟨h1, h2, h3⟩ := neg_eq H hij hir hjr hn
    linarith
  · have t := dist_triangle_right (p i false) (p j (σ i j)) (p r (σ i r))
    rw [H.d j r hjr, H.d i j hij, H.d i r hir] at t
    unfold Neg3 at hn
    revert hn t
    cases σ i j <;> cases σ i r <;> cases σ j r <;> simp

/-- membership in a cross line, in coordinates -/
lemma red_mem {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) (s t w : Bool) :
    p r w ∈ line (p i s) (p j t) ↔
      C (if (s ^^ w) = σ i r then y i r else l + y i r)
        (if (t ^^ w) = σ j r then y j r else l + y j r)
        (if (s ^^ t) = σ i j then y i j else l + y i j) := by
  rw [mem_line, H.d i j hij, H.d i r hir, H.d j r hjr]

include hl in
lemma full_far {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) {s t : Bool}
    (hf : (s ^^ t) ≠ σ i j) (hF : Full p (line (p i s) (p j t)) r) :
    ¬ Neg3 σ i j r ∧ y i j = y i r + y j r := by
  have h1 := hF false
  have h2 := hF true
  rw [red_mem H hij hir hjr] at h1 h2
  have a1 := H.pos i j hij
  have a2 := H.pos i r hir
  have a3 := H.pos j r hjr
  have l1 := H.le i j hij
  have l2 := H.le i r hir
  have l3 := H.le j r hjr
  unfold Neg3
  revert hf h1 h2
  unfold C
  cases s <;> cases t <;> cases σ i j <;> cases σ i r <;> cases σ j r <;> simp <;> grind

include hl in
lemma single_far {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) {s t : Bool}
    (hf : (s ^^ t) ≠ σ i j) (hF : Single p (line (p i s) (p j t)) r) :
    Neg3 σ i j r ∨ y i r = y i j + y j r ∨ y j r = y i j + y i r := by
  obtain ⟨w, h1, h2⟩ := hF
  rw [red_mem H hij hir hjr] at h1 h2
  have a1 := H.pos i j hij
  have a2 := H.pos i r hir
  have a3 := H.pos j r hjr
  have l1 := H.le i j hij
  have l2 := H.le i r hir
  have l3 := H.le j r hjr
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3⟩ := hc
  unfold Neg3 at c1
  revert hf h1 h2 c1
  unfold C
  cases w <;> cases s <;> cases t <;> cases σ i j <;> cases σ i r <;> cases σ j r <;> simp <;> grind

include hl in
lemma single_near {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) {s t : Bool}
    (hf : (s ^^ t) = σ i j) (hF : Single p (line (p i s) (p j t)) r) :
    ¬ Neg3 σ i j r ∧ y i j = y i r + y j r := by
  obtain ⟨w, h1, h2⟩ := hF
  rw [red_mem H hij hir hjr] at h1 h2
  have a1 := H.pos i j hij
  have a2 := H.pos i r hir
  have a3 := H.pos j r hjr
  have l1 := H.le i j hij
  have l2 := H.le i r hir
  have l3 := H.le j r hjr
  have hN := fun hn => neg_eq H hij hir hjr hn
  unfold Neg3 at *
  revert hf h1 h2 hN
  unfold C
  cases w <;> cases s <;> cases t <;> cases σ i j <;> cases σ i r <;> cases σ j r <;> simp <;> grind

include hl in
/-- (A) for red families. -/
lemma red_A {i j r : ι} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) {s t : Bool}
    (hf : (s ^^ t) ≠ σ i j) (hF : Full p (line (p i s) (p j !t)) r) :
    Single p (line (p i s) (p j t)) r := by
  have h1 := hF false
  have h2 := hF true
  rw [red_mem H hij hir hjr] at h1 h2
  have a1 := H.pos i j hij
  have a2 := H.pos i r hir
  have a3 := H.pos j r hjr
  have l1 := H.le i j hij
  have l2 := H.le i r hir
  have l3 := H.le j r hjr
  have hN := fun hn => neg_eq H hij hir hjr hn
  have key : ∃ w, p r w ∈ line (p i s) (p j t) ∧ ¬ p r (!w) ∈ line (p i s) (p j t) := by
    simp only [red_mem H hij hir hjr]
    unfold Neg3 at hN
    revert hf h1 h2 hN
    unfold C
    cases s <;> cases t <;> cases σ i j <;> cases σ i r <;> cases σ j r <;> simp <;> grind
  exact key

/-- (Four): if three of the triples of four indices are positive, so is the fourth. -/
lemma four {i j i' r : ι} (h1 : ¬ Neg3 σ i i' r) (h2 : ¬ Neg3 σ j i' r) (h3 : ¬ Neg3 σ i j i') :
    ¬ Neg3 σ i j r := by
  unfold Neg3 at *
  have := H.ssymm i' r
  revert h1 h2 h3
  cases σ i i' <;> cases σ i r <;> cases σ i' r <;> cases σ j i' <;> cases σ j r <;>
    cases σ i j <;> simp

include hl in
lemma red_B_core (h : Family p l L) {i j i' j' u : ι} {s t s' t' : Bool} (hij : i ≠ j)
    (hij' : i' ≠ j') (hi : i' ≠ i) (hj : i' ≠ j)
    (u1 : u ≠ i) (u2 : u ≠ j) (u3 : u ≠ i') (u4 : u ≠ j')
    (hf : (s ^^ t) ≠ σ i j) (hE : line (p i' s') (p j' t') = line (p i s) (p j t))
    (hS : Single p (line (p i s) (p j t)) u) (hy : y i u = y i j + y j u) : False := by
  have F1 := (full_far hl H hij hi.symm hj.symm hf (hE ▸ h.full_left i' j' s' t')).2
  have F2 : j' ≠ i → j' ≠ j → y i j = y i j' + y j j' := fun a b =>
    (full_far hl H hij a.symm b.symm hf (hE ▸ h.full_right i' j' s' t')).2
  have hiu := H.le i u u1.symm
  have pii' := H.pos i i' hi.symm
  have pji' := H.pos j i' hj.symm
  have pju := H.pos j u u2.symm
  have pij := H.pos i j hij
  have sy1 := H.ysymm i i'
  have sy2 := H.ysymm j i'
  have sy3 := H.ysymm u j
  have sy4 := H.ysymm u i'
  have sy5 := H.ysymm u j'
  have sy6 := H.ysymm j' j
  have sy7 := H.ysymm j' i
  have T1 := y_tri hl H u1.symm hi.symm u3
  have T2 := y_tri hl H u3.symm hj u2
  have E1 : y i' u = y j i' + y j u := by linarith
  have G := hE ▸ hS
  by_cases hn : (s' ^^ t') = σ i' j'
  · -- `ν` near
    have N := (single_near hl H hij' u3.symm u4.symm hn G).2
    by_cases c1 : j' = i
    · subst c1; linarith
    by_cases c2 : j' = j
    · subst c2; linarith
    have F2 := F2 c1 c2
    have T3 := y_tri hl H u1.symm (Ne.symm c1) u4
    have T4 := y_tri hl H u4.symm c2 u2
    have T5 := y_tri hl H hij' hj c2
    linarith
  · -- `ν` far
    have N := single_far hl H hij' u3.symm u4.symm hn G
    have N : y i' u = y i' j' + y j' u ∨ y j' u = y i' j' + y i' u := by
      rcases N with N | N
      · have := (neg_eq H hij' u3.symm u4.symm N).2.1
        linarith
      · exact N
    by_cases c1 : j' = i
    · subst c1
      have K := (full_far hl H hij' hj hij hn (hE ▸ h.full_right j' j s t)).2
      linarith
    by_cases c2 : j' = j
    · subst c2
      have K := (full_far hl H hij' hi hij.symm hn (hE ▸ h.full_left i j' s t)).2
      have := H.ysymm j' i
      linarith
    have F2 := F2 c1 c2
    have T3 := y_tri hl H u1.symm (Ne.symm c1) u4
    have T4 := y_tri hl H u4.symm c2 u2
    have K := (full_far hl H hij' hj c2 hn (hE ▸ h.full_right i j s t)).2
    have q1 := H.pos j' j c2
    rcases N with N | N <;> linarith

include hl in
lemma red_B (h : Family p l L) {i j i' j' : ι} {s t s' t' : Bool} (hij : i ≠ j)
    (hij' : i' ≠ j') (hi : i' ≠ i) (hj : i' ≠ j) (hf : (s ^^ t) ≠ σ i j)
    (hE : line (p i' s') (p j' t') = line (p i s) (p j t)) (u : ι) :
    ¬ Single p (line (p i s) (p j t)) u := by
  intro hS
  have notfull : ∀ a, Full p (line (p i s) (p j t)) a → u ≠ a := by
    rintro a ha rfl
    obtain ⟨w, _, h2⟩ := hS
    exact h2 (ha _)
  have u1 := notfull i (h.full_left i j s t)
  have u2 := notfull j (h.full_right i j s t)
  have u3 := notfull i' (hE ▸ h.full_left i' j' s' t')
  have u4 := notfull j' (hE ▸ h.full_right i' j' s' t')
  obtain ⟨F0, F1⟩ := full_far hl H hij hi.symm hj.symm hf (hE ▸ h.full_left i' j' s' t')
  have pii' := H.pos i i' hi.symm
  have pji' := H.pos j i' hj.symm
  have lij := H.le i j hij
  have hpos : ¬ Neg3 σ i j u := by
    apply four H (i' := i') _ _ F0
    · intro hn
      have := (neg_eq H hi.symm u1.symm u3.symm hn).1; linarith
    · intro hn
      have := (neg_eq H hj.symm u2.symm u3.symm hn).1; linarith
  rcases single_far hl H hij u1.symm u2.symm hf hS with e | e | e
  · exact hpos e
  · exact red_B_core hl H h hij hij' hi hj u1 u2 u3 u4 hf hE hS e
  · refine red_B_core hl H h (s := t) (t := s) hij.symm hij' hj hi u2 u1 u3 u4 ?_ ?_ ?_ ?_
      (s' := s') (t' := t')
    · rw [H.ssymm j i, Bool.xor_comm]; exact hf
    · rw [hE, line_comm]
    · rw [line_comm]; exact hS
    · rw [H.ysymm j i]; exact e

include hl in
lemma red_private (h : Family p l L) {i j : ι} (hij : i ≠ j) :
    ∃ E : Set V, (∃ s t, E = line (p i s) (p j t)) ∧
      ∀ i' j' s' t', i' ≠ j' → E = line (p i' s') (p j' t') →
        (i' = i ∨ i' = j) ∧ (j' = i ∨ j' = j) := by
  have hf : (false ^^ !(σ i j)) ≠ σ i j := by cases σ i j <;> simp
  apply private_of_AB h (s := false) (t := !(σ i j)) (s₁ := false) (t₁ := !!(σ i j))
  · intro r hi hj hF
    exact red_A hl H hij hi.symm hj.symm hf hF
  · intro i' j' s' t' hij' hi hj hE r
    exact red_B hl H h hij hij' hi hj hf hE r

end red

/-- Lemma 3. -/
theorem lemma3 [Finite V] [Fintype ι] (h : Family p l L) {D : Finset ℝ}
    (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) (hQ : 2 * D.card + 2 ≤ Fintype.card ι) :
    Fintype.card ι * (Fintype.card ι - 1) ≤ 2 * (lines V).ncard := by
  apply count_of_private h
  intro i j hij
  rcases uniform h (fun i j hij s t => hD _ _ (h.ne i j hij s t)) hQ with hp | hr
  · exact purple_private h (allP_of hp) hij
  · obtain ⟨y, σ, H⟩ := redD_of h hr
    exact red_private h.pos H h hij

end CCExt
