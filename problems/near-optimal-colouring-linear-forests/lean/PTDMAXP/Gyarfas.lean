import PTDMAXP.Path

/-! # Colourings of vertex sets, and Gyárfás's theorem for `P_t`-free graphs -/

namespace PTD
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `G[X]` is `n`-colourable. -/
def Col (G : SimpleGraph V) (X : Finset V) (n : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ X, c v < n) ∧ ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → c u ≠ c v

theorem Col.empty (n : ℕ) : Col G ∅ n := ⟨fun _ => 0, by simp, by simp⟩

theorem Col.mono {X Y : Finset V} {m n : ℕ} (h : Col G X m) (hY : Y ⊆ X) (hmn : m ≤ n) :
    Col G Y n := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun v hv => (h1 v (hY hv)).trans_le hmn, fun u hu v hv => h2 u (hY hu) v (hY hv)⟩

theorem Col.union_anti {A B : Finset V} {n : ℕ} (hAB : Anti G A B) (hA : Col G A n)
    (hB : Col G B n) : Col G (A ∪ B) n := by
  obtain ⟨c, c1, c2⟩ := hA
  obtain ⟨d, d1, d2⟩ := hB
  have hnot : ∀ b ∈ B, b ∉ A := fun b hb ha => (hAB b ha b hb).1 rfl
  refine ⟨fun v => if v ∈ A then c v else d v, ?_, ?_⟩
  · intro v hv
    rcases mem_union.1 hv with h | h
    · simpa [h] using c1 v h
    · simpa [hnot v h] using d1 v h
  · intro u hu v hv huv
    rcases mem_union.1 hu with h | h <;> rcases mem_union.1 hv with h' | h'
    · simpa [h, h'] using c2 u h v h' huv
    · exact absurd huv (hAB u h v h').2
    · exact absurd huv.symm (hAB v h' u h).2
    · simpa [hnot u h, hnot v h'] using d2 u h v h' huv

theorem Col.union {A B : Finset V} {m n : ℕ} (hA : Col G A m) (hB : Col G B n) :
    Col G (A ∪ B) (m + n) := by
  obtain ⟨c, c1, c2⟩ := hA
  obtain ⟨d, d1, d2⟩ := hB
  refine ⟨fun v => if v ∈ A then c v else m + d v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ A
    · have := c1 v h; simp only [h, ite_true]; omega
    · have := d1 v ((mem_union.1 hv).resolve_left h); simp only [h, ite_false]; omega
  · intro u hu v hv huv
    by_cases h : u ∈ A <;> by_cases h' : v ∈ A <;> simp only [h, h', ite_true, ite_false]
    · exact c2 u h v h' huv
    · have := c1 u h; omega
    · have := c1 v h'; omega
    · have := d2 u ((mem_union.1 hu).resolve_left h) v ((mem_union.1 hv).resolve_left h') huv
      omega

theorem Col.singleton (v : V) : Col G {v} 1 :=
  ⟨fun _ => 0, by simp, by simp⟩

/-- **Gyárfás.** In a graph without induced `P_t`, a set with all cliques of size at most `w`
is `t ^ w`-colourable. -/
theorem gyarfas {t : ℕ} (ht : 1 ≤ t) (hpath : ∀ p, ¬ IndPath G p t) (w : ℕ) :
    ∀ X : Finset V, (∀ Q ⊆ X, G.IsClique (Q : Set V) → #Q ≤ w) → Col G X (t ^ w) := by
  induction w with
  | zero =>
    intro X hX
    have : X = ∅ := by
      by_contra h
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h
      have := hX {x} (by simpa using hx) (by simp)
      simp at this
    subst this
    exact Col.empty _
  | succ w ih =>
    intro X hX
    by_contra hcon
    have hs : 1 ≤ t ^ w := Nat.one_le_pow _ _ ht
    obtain ⟨j, -, C, hC, p, hp, hpC, h1, h2⟩ := lemma3 ht hpath (fun j Y => Col G Y (j * t ^ w))
      (fun j => Col.empty _) (fun j A B h hA hB => hA.union_anti h hB)
      (fun j Y v h => ((h.union (Col.singleton v)).mono
        (fun x hx => by by_cases e : x = v <;> simp [e, hx]) (by rw [Nat.succ_mul]; omega)))
      (X := X) (by rwa [pow_succ, mul_comm] at hcon)
    apply h1
    have h3 : Col G (C.filter fun v => G.Adj p v) (t ^ w) := by
      apply ih
      intro Q hQ hcl
      have hpQ : p ∉ Q := fun h => hpC (mem_filter.1 (hQ h)).1
      have := hX (insert p Q) (insert_subset hp ((hQ.trans (filter_subset _ _)).trans hC)) (by
        rw [coe_insert, isClique_insert]
        exact ⟨hcl, fun b hb _ => (mem_filter.1 (hQ hb)).2⟩)
      rw [card_insert_of_notMem hpQ] at this
      omega
    refine (h2.union h3).mono (fun x hx => ?_) (by rw [Nat.succ_mul])
    by_cases e : G.Adj p x <;> simp [del, hx, e]

end PTD
