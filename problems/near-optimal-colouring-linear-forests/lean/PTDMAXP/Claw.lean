import PTDMAXP.Nine

/-! # A graph with an induced claw is not allowed: line graphs of `K_{d,d}` with a subdivided edge -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX

/-- The edges of `K_{d+1,d+1}` with the edge `(0,0)` subdivided: `some (0,0)` and `none` are the two
halves. `row x` is the end of `x` on the first side, or the new vertex (`none`). -/
abbrev EV (d : ℕ) := Option (Fin (d + 1) × Fin (d + 1))

def row {d : ℕ} : EV d → Option (Fin (d + 1))
  | some (i, _) => some i
  | none => none

def col {d : ℕ} : EV d → Option (Fin (d + 1))
  | some (i, j) => if i = 0 ∧ j = 0 then none else some j
  | none => some 0

/-- The two ends of an edge. The new vertex is `inr none`. -/
def fstEnd {d : ℕ} (x : EV d) : Fin (d + 1) ⊕ Option (Fin (d + 1)) :=
  match row x with | some i => .inl i | none => .inr none
def sndEnd {d : ℕ} (x : EV d) : Fin (d + 1) ⊕ Option (Fin (d + 1)) := .inr (col x)

/-- `u` is an end of `x`. -/
def Inc {d : ℕ} (x : EV d) (u : Fin (d + 1) ⊕ Option (Fin (d + 1))) : Prop :=
  u = fstEnd x ∨ u = sndEnd x

/-- The line graph. -/
def LD (d : ℕ) : SimpleGraph (EV d) where
  Adj x y := x ≠ y ∧ ∃ u, Inc x u ∧ Inc y u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {d : ℕ}

theorem ends_ne (x : EV d) : fstEnd x ≠ sndEnd x := by
  rcases x with _ | ⟨i, j⟩ <;> simp [fstEnd, sndEnd, row, col]

/-- Two different ends determine the edge. -/
theorem inc_ext {x y : EV d} {u v : Fin (d + 1) ⊕ Option (Fin (d + 1))} (huv : u ≠ v)
    (h1 : Inc x u) (h2 : Inc x v) (h3 : Inc y u) (h4 : Inc y v) : x = y := by
  have : (fstEnd x = fstEnd y ∧ sndEnd x = sndEnd y) ∨
      (fstEnd x = sndEnd y ∧ sndEnd x = fstEnd y) := by
    unfold Inc at *
    grind
  rcases x with _ | ⟨i, j⟩ <;> rcases y with _ | ⟨i', j'⟩ <;>
    simp only [fstEnd, sndEnd, row, col] at this <;> grind

/-- No triangle. -/
theorem no_triangle {x y z : EV d} {u v w : Fin (d + 1) ⊕ Option (Fin (d + 1))}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : Inc x u) (h2 : Inc x v) (h3 : Inc y u) (h4 : Inc y w) (h5 : Inc z v) (h6 : Inc z w) :
    False := by
  -- colour: first side 0, second side 1, new vertex 2; the new vertex sees only the two ends of (0,0)
  have key : ∀ (x : EV d) u v, u ≠ v → Inc x u → Inc x v →
      (∃ i j, ¬ (i = 0 ∧ j = 0) ∧ ((u = .inl i ∧ v = .inr (some j)) ∨
        (v = .inl i ∧ u = .inr (some j)))) ∨
      (u = .inr none ∧ (v = .inl 0 ∨ v = .inr (some 0))) ∨
      (v = .inr none ∧ (u = .inl 0 ∨ u = .inr (some 0))) := by
    intro x u v huv h1 h2
    rcases x with _ | ⟨i, j⟩
    · simp only [Inc, fstEnd, sndEnd, row, col] at h1 h2
      grind
    · by_cases h : i = 0 ∧ j = 0
      · simp only [Inc, fstEnd, sndEnd, row, col, h, and_self, ite_true] at h1 h2
        grind
      · simp only [Inc, fstEnd, sndEnd, row, col, h, ite_false] at h1 h2
        left
        refine ⟨i, j, h, ?_⟩
        grind
  have k1 := key x u v huv h1 h2
  have k2 := key y u w huw h3 h4
  have k3 := key z v w hvw h5 h6
  rcases u with u | _ | u <;> rcases v with v | _ | v <;> rcases w with w | _ | w <;>
    simp at k1 k2 k3 huv huw hvw <;> grind

/-- The claw. -/
theorem claw_free (c x y z : EV d) (hx : (LD d).Adj c x) (hy : (LD d).Adj c y)
    (hz : (LD d).Adj c z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (LD d).Adj x y ∨ (LD d).Adj x z ∨ (LD d).Adj y z := by
  obtain ⟨-, u, hu, hu'⟩ := hx
  obtain ⟨-, v, hv, hv'⟩ := hy
  obtain ⟨-, w, hw, hw'⟩ := hz
  have : u = v ∨ u = w ∨ v = w := by unfold Inc at hu hv hw; grind
  rcases this with rfl | rfl | rfl
  · exact .inl ⟨hxy, u, hu', hv'⟩
  · exact .inr (.inl ⟨hxz, u, hu', hw'⟩)
  · exact .inr (.inr ⟨hyz, v, hv', hw'⟩)

theorem diamond_free_LD : IndFree PTDMAX.diamond (LD d) := by
  rintro ⟨f⟩
  have hd : ∀ i j, (LD d).Adj (f i) (f j) ↔ PTDMAX.diamond.Adj i j := fun i j => f.map_rel_iff
  have n01 : ¬ (LD d).Adj (f 0) (f 1) := by rw [hd]; simp [PTDMAX.diamond]
  have a02 : (LD d).Adj (f 0) (f 2) := by rw [hd]; simp [PTDMAX.diamond]
  have a03 : (LD d).Adj (f 0) (f 3) := by rw [hd]; simp [PTDMAX.diamond]
  have a12 : (LD d).Adj (f 1) (f 2) := by rw [hd]; simp [PTDMAX.diamond]
  have a13 : (LD d).Adj (f 1) (f 3) := by rw [hd]; simp [PTDMAX.diamond]
  have a23 : (LD d).Adj (f 2) (f 3) := by rw [hd]; simp [PTDMAX.diamond]
  have ne01 : f 0 ≠ f 1 := fun h => by have := f.injective h; simp at this
  have no : ∀ u, Inc (f 0) u → ¬ Inc (f 1) u := fun u h h' => n01 ⟨ne01, u, h, h'⟩
  obtain ⟨n23, v, v2, v3⟩ := a23
  obtain ⟨-, p, p0, p2⟩ := a02
  obtain ⟨-, q, q0, q3⟩ := a03
  obtain ⟨-, p', p1', p2'⟩ := a12
  obtain ⟨-, q', q1', q3'⟩ := a13
  have pick : ∀ g : EV d, (∀ p q, Inc g p → Inc (f 2) p → Inc g q → Inc (f 3) q →
      ¬ Inc g v → False) := by
    intro g p q gp p2 gq q3 hv
    have pv : p ≠ v := fun e => hv (e ▸ gp)
    have qv : q ≠ v := fun e => hv (e ▸ gq)
    by_cases hpq : p = q
    · subst hpq; exact n23 (inc_ext pv p2 v2 q3 v3)
    · exact no_triangle hpq pv qv gp gq p2 v2 q3 v3
  by_cases h : Inc (f 0) v
  · exact pick (f 1) p' q' p1' p2' q1' q3' (no v h)
  · exact pick (f 0) p q p0 p2 q0 q3 h

/-- At most `d + 1` edges at a vertex. -/
theorem deg_le (hd : 1 ≤ d) (Q : Finset (EV d)) (u) (h : ∀ x ∈ Q, Inc x u) : #Q ≤ d + 1 := by
  classical
  -- injective key: the other coordinate
  rcases u with i | _ | j
  · have : Set.InjOn (fun x : EV d => match x with | some (_, j) => j | none => 0) Q := by
      intro x hx y hy hxy
      have h1 := h x hx
      have h2 := h y hy
      rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨a', b'⟩ <;>
        simp_all [Inc, fstEnd, sndEnd, row, col]
    have := card_le_card_of_injOn _ (fun x _ => mem_univ _) this
    simpa using this
  · have : Q ⊆ {none, some (0, 0)} := by
      intro x hx
      have h1 := h x hx
      rcases x with _ | ⟨a, b⟩
      · simp
      · simp only [Inc, fstEnd, sndEnd, row, col] at h1
        split_ifs at h1 <;> simp_all
    have h1 := (card_le_card this).trans card_le_two
    omega
  · have : Set.InjOn (fun x : EV d => match x with | some (i, _) => i | none => 0) Q := by
      intro x hx y hy hxy
      have h1 := h x hx
      have h2 := h y hy
      rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨a', b'⟩ <;>
        simp only [Inc, fstEnd, sndEnd, row, col] at h1 h2 hxy ⊢ <;> grind
    have := card_le_card_of_injOn _ (fun x _ => mem_univ _) this
    simpa using this

theorem clique_le (hd : 2 ≤ d) (Q : Finset (EV d)) (hQ : (LD d).IsClique (Q : Set (EV d))) :
    #Q ≤ d + 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  have two : ∀ x u, Inc x u → u = fstEnd x ∨ u = sndEnd (d := d) x := fun _ _ h => h
  have mt : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ u, Inc x u ∧ Inc y u := fun x hx y hy h => (hQ hx hy h).2
  by_cases h1 : ∀ x ∈ Q, Inc x (fstEnd e)
  · exact deg_le (by omega) Q _ h1
  by_cases h2 : ∀ x ∈ Q, Inc x (sndEnd e)
  · exact deg_le (by omega) Q _ h2
  exfalso
  push Not at h1 h2
  obtain ⟨f, hf, hf1⟩ := h1
  obtain ⟨g, hg, hg1⟩ := h2
  have e1 : Inc e (fstEnd e) := .inl rfl
  have e2 : Inc e (sndEnd e) := .inr rfl
  have hef : e ≠ f := fun h => hf1 (h ▸ e1)
  have heg : e ≠ g := fun h => hg1 (h ▸ e2)
  obtain ⟨u, u1, u2⟩ := mt e he f hf hef
  obtain ⟨v, v1, v2⟩ := mt e he g hg heg
  have hu : u = sndEnd e := (two _ _ u1).resolve_left fun h => hf1 (h ▸ u2)
  have hv : v = fstEnd e := (two _ _ v1).resolve_right fun h => hg1 (h ▸ v2)
  subst hu
  subst hv
  have hfg : f ≠ g := fun h => hf1 (h ▸ v2)
  obtain ⟨w, w1, w2⟩ := mt f hf g hg hfg
  exact no_triangle (ends_ne e) (fun h => hf1 (h ▸ w1)) (fun h => hg1 (h ▸ w2)) e1 e2 v2 w2 u2 w1

theorem not_col (d : ℕ) : ¬ (LD d).Colorable (d + 1) := by
  classical
  rintro ⟨c⟩
  -- a colour class has pairwise disjoint pairs of ends
  have hcl : ∀ k, #(univ.filter fun x => c x = k) ≤ d + 1 := by
    intro k
    let S := univ.filter fun x : EV d => c x = k
    have dis : ∀ x ∈ S, ∀ y ∈ S, ∀ u, Inc x u → Inc y u → x = y := by
      intro x hx y hy u h1 h2
      by_contra hne
      exact c.valid (show (LD d).Adj x y from ⟨hne, u, h1, h2⟩)
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    have h1 : #(S.image fstEnd) = #S := card_image_of_injOn fun x hx y hy h =>
      dis x hx y hy (fstEnd x) (.inl rfl) (.inl h)
    have h2 : #(S.image sndEnd) = #S := card_image_of_injOn fun x hx y hy h =>
      dis x hx y hy (sndEnd x) (.inr rfl) (.inr h)
    have h3 : Disjoint (S.image fstEnd) (S.image sndEnd) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      obtain ⟨y, hy, h⟩ := mem_image.1 hu'
      obtain rfl := dis x hx y hy (fstEnd x) (.inl rfl) (.inr h.symm)
      exact ends_ne x h.symm
    have h4 := card_le_univ (S.image fstEnd ∪ S.image sndEnd)
    rw [card_union_of_disjoint h3, h1, h2] at h4
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at h4
    change #S ≤ _
    omega
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (EV d))) (t := univ) (f := c)
    fun _ _ => mem_coe.2 (mem_univ _)
  have h2 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (d + 1)))) => hcl k
  rw [← h1] at h2
  simp at h2

/-- An induced claw in `H` excludes near optimal colourability. -/
theorem not_noc_of_claw {W : Type} {H : SimpleGraph W} {c x y z : W} (hx : H.Adj c x)
    (hy : H.Adj c y) (hz : H.Adj c z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nxy : ¬ H.Adj x y) (nxz : ¬ H.Adj x z) (nyz : ¬ H.Adj y z) {n : ℕ} (hn : 4 ≤ n) :
    ¬ NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G := by
  classical
  rintro ⟨k, hk⟩
  let d := k + 2
  have h := hk (EV d) (LD d) ⟨?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := (LD d).exists_isNClique_cliqueNum
    have h1 := clique_le (by omega) Q hQ.1
    rw [hQ.2] at h1
    have h2 : (LD d).chromaticNumber ≤ ((d + 1 : ℕ) : ℕ∞) :=
      h.trans (by exact_mod_cast max_le (by omega) h1)
    exact not_col d (chromaticNumber_le_iff_colorable.1 h2)
  · rintro ⟨f⟩
    have hd : ∀ i j, (LD d).Adj (f i) (f j) ↔ H.Adj i j := fun i j => f.map_rel_iff
    have := claw_free (f c) (f x) (f y) (f z) ((hd _ _).2 hx) ((hd _ _).2 hy) ((hd _ _).2 hz)
      (f.injective.ne hxy) (f.injective.ne hxz) (f.injective.ne hyz)
    simp only [hd] at this
    tauto
  · exact fun h => diamond_free_LD ((diamond_isIndContained hn).trans h)

end PTDMAXP
