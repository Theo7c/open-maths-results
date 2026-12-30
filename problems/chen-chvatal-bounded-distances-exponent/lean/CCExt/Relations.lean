import CCExt.Statement

/-! # Lemmas 1 and 2: relations between two generators of the same length -/

namespace CCExt

universe u
variable {V : Type u} [MetricSpace V]

/-- Symmetric form of `Collinear3`: one of three distances is the sum of the other two. -/
def C (x y z : ℝ) : Prop := x + y = z ∨ y + z = x ∨ z + x = y

lemma mem_line {a b v : V} : v ∈ line a b ↔ C (dist a v) (dist b v) (dist a b) := by
  constructor
  · rintro (rfl | rfl | h)
    · left; simp [dist_comm]
    · left; simp
    · rcases h with h | h | h
      · right; left; linarith
      · left; rw [dist_comm b a, dist_comm v a] at h; linarith
      · right; right; rw [dist_comm v a, dist_comm v b] at h; linarith
  · intro h
    right; right
    rcases h with h | h | h
    · right; left; rw [dist_comm b a, dist_comm v a]; linarith
    · left; linarith
    · right; right; rw [dist_comm v a, dist_comm v b]; linarith

lemma left_mem (a b : V) : a ∈ line a b := Or.inl rfl
lemma right_mem (a b : V) : b ∈ line a b := Or.inr (Or.inl rfl)

lemma line_comm (a b : V) : line a b = line b a := by
  ext v; rw [mem_line, mem_line, dist_comm b a]; unfold C
  constructor <;> rintro (h | h | h)
  all_goals first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; linarith)

/-- Four numbers `α = ac, β = bc, γ = ad, δ = bd`. -/
def Purple4 (l α β γ δ : ℝ) : Prop := α = δ ∧ β = γ ∧ α + β = l
def Red4 (l α β γ δ : ℝ) : Prop := α = δ ∧ β = γ ∧ (β = l + α ∨ α = l + β)
def Green4 (l α β γ δ : ℝ) : Prop :=
  (α = δ ∧ ((β = l - α ∧ γ = l + α) ∨ (γ = l - α ∧ β = l + α))) ∨
  (β = γ ∧ ((α = l - β ∧ δ = l + β) ∨ (δ = l - β ∧ α = l + β)))

/-- Lemma 1, as a statement about four numbers. -/
lemma lemma1 {l α β γ δ : ℝ} (hl : 0 < l) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (hd : 0 < δ)
    (ha' : α ≤ 2 * l) (hb' : β ≤ 2 * l) (hc' : γ ≤ 2 * l) (hd' : δ ≤ 2 * l)
    (h1 : C α β l) (h2 : C γ δ l) (h3 : C α γ l) (h4 : C β δ l) :
    Purple4 l α β γ δ ∨ Red4 l α β γ δ ∨ Green4 l α β γ δ := by
  unfold C at h1 h2 h3 h4
  unfold Purple4 Red4 Green4
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
  first
    | (exfalso; linarith)
    | (left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
    | (right; left; refine ⟨?_, ?_, Or.inl ?_⟩ <;> linarith)
    | (right; left; refine ⟨?_, ?_, Or.inr ?_⟩ <;> linarith)
    | (right; right; left; refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩ <;> linarith)
    | (right; right; left; refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩ <;> linarith)
    | (right; right; right; refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩ <;> linarith)
    | (right; right; right; refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩ <;> linarith)

/-- A family of pairwise disjoint generators of one line, all of length `l`, in a set of diameter
at most `2 l`. The two ends of generator `i` are `p i false` and `p i true`. -/
structure Family {ι : Type*} (p : ι → Bool → V) (l : ℝ) (L : Set V) : Prop where
  pos : 0 < l
  len : ∀ i, dist (p i false) (p i true) = l
  gen : ∀ i, line (p i false) (p i true) = L
  ne : ∀ i j, i ≠ j → ∀ s t, p i s ≠ p j t
  diam : ∀ i j s t, dist (p i s) (p j t) ≤ 2 * l

section
variable {ι : Type*} {p : ι → Bool → V} {l : ℝ} {L : Set V}

/-- the four cross distances -/
def Rel (P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (p : ι → Bool → V) (l : ℝ) (i j : ι) : Prop :=
  P l (dist (p i false) (p j false)) (dist (p i true) (p j false))
    (dist (p i false) (p j true)) (dist (p i true) (p j true))

lemma Family.mem (h : Family p l L) (i j : ι) (s : Bool) :
    C (dist (p i false) (p j s)) (dist (p i true) (p j s)) l := by
  have : p j s ∈ line (p i false) (p i true) := by
    rw [h.gen i, ← h.gen j]; cases s
    · exact left_mem _ _
    · exact right_mem _ _
  rw [mem_line, h.len] at this; exact this

lemma Family.dpos (h : Family p l L) {i j : ι} (hij : i ≠ j) (s t : Bool) :
    0 < dist (p i s) (p j t) := dist_pos.2 (h.ne i j hij s t)

lemma Family.trichotomy (h : Family p l L) {i j : ι} (hij : i ≠ j) :
    Rel Purple4 p l i j ∨ Rel Red4 p l i j ∨ Rel Green4 p l i j := by
  have h3 := h.mem j i false
  have h4 := h.mem j i true
  simp only [dist_comm (p j _)] at h3 h4
  exact lemma1 h.pos (h.dpos hij _ _) (h.dpos hij _ _) (h.dpos hij _ _) (h.dpos hij _ _)
    (h.diam ..) (h.diam ..) (h.diam ..) (h.diam ..) (h.mem i j false) (h.mem i j true) h3 h4

lemma purple_symm {i j : ι} (h : Rel Purple4 p l i j) : Rel Purple4 p l j i := by
  unfold Rel Purple4 at *
  simp only [dist_comm (p j _)]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.symm, ?_⟩; linarith

lemma red_symm {i j : ι} (h : Rel Red4 p l i j) : Rel Red4 p l j i := by
  unfold Rel Red4 at *
  simp only [dist_comm (p j _)]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.symm, ?_⟩
  rcases h3 with h3 | h3
  · left; linarith
  · right; linarith

lemma green_symm {i j : ι} (h : Rel Green4 p l i j) : Rel Green4 p l j i := by
  unfold Rel Green4 at *
  simp only [dist_comm (p j _)]
  rcases h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact Or.inl ⟨h1, Or.inr ⟨h2, h3⟩⟩
  · exact Or.inl ⟨h1, Or.inl ⟨h2, h3⟩⟩
  · exact Or.inr ⟨h1.symm, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact Or.inr ⟨h1.symm, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Lemma 2 (i): a generator red to something has no other generator end strictly inside. -/
lemma red_not_between (h : Family p l L) {i j r : ι} (hij : i ≠ j) (hr : Rel Red4 p l i j)
    (s : Bool) (hri : r ≠ i) :
    dist (p i false) (p r s) + dist (p i true) (p r s) ≠ l := by
  intro hv
  have hm := h.mem j r s
  have p1 := h.dpos hij false false
  have p2 := h.dpos hij true false
  have q1 := h.dpos hri.symm false s
  have q2 := h.dpos hri.symm true s
  have t1 := dist_triangle_left (p j false) (p r s) (p i false)
  have t2 := dist_triangle_left (p j false) (p r s) (p i true)
  have t3 := dist_triangle_left (p j true) (p r s) (p i false)
  have t4 := dist_triangle_left (p j true) (p r s) (p i true)
  have u1 := dist_triangle_right (p i false) (p j false) (p r s)
  have u2 := dist_triangle_right (p i true) (p j false) (p r s)
  have u3 := dist_triangle_right (p i false) (p j true) (p r s)
  have u4 := dist_triangle_right (p i true) (p j true) (p r s)
  obtain ⟨e1, e2, e3⟩ := hr
  rcases e3 with e3 | e3 <;> rcases hm with hm | hm | hm <;> linarith

/-- Lemma 2 (ii): if a generator is purple to something, all other generator ends are inside. -/
lemma purple_between (h : Family p l L) {i j r : ι} (hij : i ≠ j) (hr : Rel Purple4 p l i j)
    (s : Bool) (hri : r ≠ i) :
    dist (p i false) (p r s) + dist (p i true) (p r s) = l := by
  have hm := h.mem j r s
  have hi := h.mem i r s
  have p1 := h.dpos hij false false
  have p2 := h.dpos hij true false
  have q1 := h.dpos hri.symm false s
  have q2 := h.dpos hri.symm true s
  have t1 := dist_triangle_left (p j false) (p r s) (p i false)
  have t2 := dist_triangle_left (p j false) (p r s) (p i true)
  have t3 := dist_triangle_left (p j true) (p r s) (p i false)
  have t4 := dist_triangle_left (p j true) (p r s) (p i true)
  have u1 := dist_triangle_right (p i false) (p j false) (p r s)
  have u2 := dist_triangle_right (p i true) (p j false) (p r s)
  have u3 := dist_triangle_right (p i false) (p j true) (p r s)
  have u4 := dist_triangle_right (p i true) (p j true) (p r s)
  have w1 := dist_triangle (p i false) (p j false) (p r s)
  have w2 := dist_triangle (p i true) (p j false) (p r s)
  have w3 := dist_triangle (p i false) (p j true) (p r s)
  have w4 := dist_triangle (p i true) (p j true) (p r s)
  obtain ⟨e1, e2, e3⟩ := hr
  rcases hi with hi | hi | hi
  · exact hi
  all_goals exfalso; rcases hm with hm | hm | hm <;> linarith

/-- A green relation puts one end inside and the other outside. -/
lemma green_inside (h : Family p l L) {i j : ι} (hij : i ≠ j) (hr : Rel Green4 p l i j) :
    (∃ s, dist (p i false) (p j s) + dist (p i true) (p j s) = l) ∧
    (∃ s, dist (p i false) (p j s) + dist (p i true) (p j s) ≠ l) := by
  have p1 := h.dpos hij false false
  have p2 := h.dpos hij true false
  have p3 := h.dpos hij false true
  have p4 := h.dpos hij true true
  rcases hr with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact ⟨⟨false, by linarith⟩, ⟨true, fun e => by linarith⟩⟩
  · exact ⟨⟨true, by linarith⟩, ⟨false, fun e => by linarith⟩⟩
  · exact ⟨⟨false, by linarith⟩, ⟨true, fun e => by linarith⟩⟩
  · exact ⟨⟨true, by linarith⟩, ⟨false, fun e => by linarith⟩⟩

lemma purple_inside (h : Family p l L) {i j : ι} (hr : Rel Purple4 p l i j) :
    dist (p i false) (p j false) + dist (p i true) (p j false) = l := hr.2.2

lemma green_all (h : Family p l L) {i j r : ι} (hij : i ≠ j) (hr : Rel Green4 p l i j)
    (hri : r ≠ i) : Rel Green4 p l i r := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := green_inside h hij hr
  rcases h.trichotomy hri.symm with h1 | h1 | h1
  · exact absurd (purple_between h hri.symm h1 t hij.symm) ht
  · exact absurd hs (red_not_between h hri.symm h1 s hij.symm)
  · exact h1

/-- Normal form of a green relation. -/
lemma green_normal {i j : ι} (hr : Rel Green4 p l i j) :
    ∃ τ s : Bool, dist (p i τ) (p j s) = dist (p i !τ) (p j !s) ∧
      dist (p i !τ) (p j s) = l - dist (p i τ) (p j s) ∧
      dist (p i τ) (p j !s) = l + dist (p i τ) (p j s) := by
  rcases hr with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact ⟨false, false, h1, h2, h3⟩
  · exact ⟨true, true, h1.symm, by simp only [Bool.not_true]; linarith,
      by simp only [Bool.not_true]; linarith⟩
  · exact ⟨true, false, h1, h2, h3⟩
  · exact ⟨false, true, h1.symm, by simp only [Bool.not_false, Bool.not_true] at *; linarith,
      by simp only [Bool.not_false, Bool.not_true] at *; linarith⟩

/-- Lemma 2 (iii): no green relation in a large family. -/
lemma no_green [Fintype ι] (h : Family p l L) {D : Finset ℝ}
    (hD : ∀ i j, i ≠ j → ∀ s t, dist (p i s) (p j t) ∈ D)
    (hQ : 2 * D.card + 2 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    ¬ Rel Green4 p l i j := by
  classical
  intro hr
  have hall : ∀ r, r ≠ i → Rel Green4 p l i r := fun r hri => green_all h hij hr hri
  choose! τ s hn using fun r (hri : r ≠ i) => green_normal (hall r hri)
  let f : ι → Bool × ℝ := fun r => (τ r, dist (p i (τ r)) (p r (s r)))
  have hmaps : ∀ r ∈ Finset.univ.erase i, f r ∈ (Finset.univ : Finset Bool) ×ˢ D := by
    intro r hri
    have hri := Finset.ne_of_mem_erase hri
    simp only [Finset.mem_product, Finset.mem_univ, true_and, f]
    exact hD _ _ hri.symm _ _
  have hcard : ((Finset.univ : Finset Bool) ×ˢ D).card < (Finset.univ.erase i).card := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_univ, Fintype.card_bool]; omega
  obtain ⟨a, ha, b, hb, hab, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have ha := Finset.ne_of_mem_erase ha
  have hb := Finset.ne_of_mem_erase hb
  simp only [f, Prod.mk.injEq] at hf
  obtain ⟨hτ, hy⟩ := hf
  obtain ⟨a1, a2, a3⟩ := hn a ha
  obtain ⟨b1, b2, b3⟩ := hn b hb
  rw [← hτ] at b1 b2 b3 hy
  -- the distance from the inner end of `a` to the outer end of `b` equals `l`
  have t1 := dist_triangle (p i (τ a)) (p a (s a)) (p b !(s b))
  have t2 := dist_triangle_left (p a (s a)) (p b !(s b)) (p i !(τ a))
  have key : dist (p a (s a)) (p b !(s b)) = l := by linarith
  have hg : Rel Green4 p l a b := green_all h ha (green_symm (hall a ha)) hab.symm
  have p1 := h.dpos hab false false
  have p2 := h.dpos hab true false
  have p3 := h.dpos hab false true
  have p4 := h.dpos hab true true
  generalize s a = x at key
  generalize (!(s b)) = y at key
  rcases hg with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;>
    cases x <;> cases y <;> linarith

/-- Lemma 2: types do not mix. -/
lemma uniform [Fintype ι] (h : Family p l L) {D : Finset ℝ}
    (hD : ∀ i j, i ≠ j → ∀ s t, dist (p i s) (p j t) ∈ D)
    (hQ : 2 * D.card + 2 ≤ Fintype.card ι) :
    (∀ i j, i ≠ j → Rel Purple4 p l i j) ∨ (∀ i j, i ≠ j → Rel Red4 p l i j) := by
  by_cases hex : ∃ i j, i ≠ j ∧ Rel Purple4 p l i j
  · left
    obtain ⟨i, j, hij, hp⟩ := hex
    have step : ∀ a b, a ≠ b → Rel Purple4 p l a b → ∀ c, c ≠ a → Rel Purple4 p l a c := by
      intro a b hab hP c hca
      rcases h.trichotomy hca.symm with h1 | h1 | h1
      · exact h1
      · exact absurd (purple_between h hab hP false hca)
          (red_not_between h hca.symm h1 false hca)
      · exact absurd h1 (no_green h hD hQ hca.symm)
    intro a b hab
    by_cases hai : a = i
    · subst hai; exact step a j hij hp b hab.symm
    · exact step a i hai (purple_symm (step i j hij hp a hai)) b hab.symm
  · right
    intro a b hab
    rcases h.trichotomy hab with h1 | h1 | h1
    · exact absurd ⟨a, b, hab, h1⟩ hex
    · exact h1
    · exact absurd h1 (no_green h hD hQ hab)

end

end CCExt
