import BACK.Defs

/-! Section 2: Lemma 1 and Lemma 2, plus heredity of orderability. -/

namespace BACK

variable {V V' : Type*}

theorem Orderable.comap {k : ℕ} {B : SimpleGraph (Fin k)} {T : Tournament V} {T' : Tournament V'}
    (f : V' → V) (hf : Function.Injective f) (h : ∀ u v, T'.arc u v ↔ T.arc (f u) (f v))
    (hT : Orderable B T) : Orderable B T' := by
  obtain ⟨σ, hσ⟩ := hT
  let σ' : LinearOrder V' := LinearOrder.lift' f hf
  have hlt : ∀ u v, σ'.lt u v ↔ σ.lt (f u) (f v) := fun u v => Iff.rfl
  refine ⟨σ', fun ⟨e, h1, h2⟩ => hσ ⟨f ∘ e, fun i j hij => (hlt _ _).1 (h1 i j hij), fun i j => ?_⟩⟩
  rw [h2]
  simp only [Tournament.backedge, h, hlt, Function.comp]

/-- Lemma 1, for a monotone map into the `q` parts (`k = q + 1`). -/
theorem lemma1 {q : ℕ} (B : SimpleGraph (Fin (q + 1))) (p : Fin (q + 1) → Fin q)
    (mono : ∀ i j, i < j → p i ≤ p j)
    (hS : ∀ i j : Fin (q + 1), i < j → p i = p j →
      B.Adj (p i).castSucc (p i).succ → ¬ B.Adj i j)
    (hK : ∀ i j : Fin (q + 1), i < j → p i = p j →
      ¬ B.Adj (p i).castSucc (p i).succ → B.Adj i j) : False := by
  have key : ∀ n (hn : n < q + 1), n ≤ (p ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have hlt : (⟨n, by omega⟩ : Fin (q + 1)) < ⟨n + 1, hn⟩ := by simp [Fin.lt_def]
      have h2 : (p ⟨n, by omega⟩).val ≤ (p ⟨n + 1, hn⟩).val := mono _ _ hlt
      by_contra hcon
      have e1 : (p ⟨n, by omega⟩).val = n := by omega
      have e : p ⟨n, by omega⟩ = p ⟨n + 1, hn⟩ := Fin.ext (by omega)
      have c1 : (p ⟨n, by omega⟩).castSucc = (⟨n, by omega⟩ : Fin (q + 1)) := Fin.ext (by simp [e1])
      have c2 : (p ⟨n, by omega⟩).succ = (⟨n + 1, hn⟩ : Fin (q + 1)) := Fin.ext (by simp [e1])
      have a := hS _ _ hlt e
      have b := hK _ _ hlt e
      rw [c1, c2] at a b
      by_cases hB : B.Adj (⟨n, by omega⟩ : Fin (q + 1)) ⟨n + 1, hn⟩
      · exact a hB hB
      · exact hB (b hB)
  have := key q (by omega)
  have := (p ⟨q, by omega⟩).isLt
  omega

/-- Lemma 2. -/
theorem lemma2 {q : ℕ} (B : SimpleGraph (Fin (q + 1))) (T : Tournament V)
    (h : T.DichromaticLE q) : Orderable B T := by
  classical
  obtain ⟨c, hc⟩ := h
  let w : Fin q → Prop := fun i => B.Adj i.castSucc i.succ
  let r : V → V → Prop := fun u v =>
    c u < c v ∨ (c u = c v ∧ ((w (c u) ∧ T.arc u v) ∨ (¬ w (c u) ∧ T.arc v u)))
  have tr : ∀ a b d, r a b → r b d → r a d := by
    rintro a b d (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · refine Or.inr ⟨e1.trans e2, ?_⟩
      rw [← e1] at h2
      rcases h1 with ⟨w1, h1⟩ | ⟨w1, h1⟩ <;> rcases h2 with ⟨w2, h2⟩ | ⟨w2, h2⟩
      · exact Or.inl ⟨w1, hc (c a) a rfl b e1.symm d (e1.trans e2).symm h1 h2⟩
      · exact absurd w1 w2
      · exact absurd w2 w1
      · exact Or.inr ⟨w1, hc (c a) d (e1.trans e2).symm b e1.symm a rfl h2 h1⟩
  have irr : ∀ a, ¬ r a a := by
    rintro a (h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩)
    · exact lt_irrefl _ h
    · exact T.irrefl _ h
    · exact T.irrefl _ h
  have tot : ∀ a b, r a b ∨ a = b ∨ r b a := by
    intro a b
    by_cases hab : a = b
    · exact Or.inr (Or.inl hab)
    rcases lt_trichotomy (c a) (c b) with h | h | h
    · exact Or.inl (Or.inl h)
    · by_cases hw : w (c a)
      · rcases T.total a b hab with h' | h'
        · exact Or.inl (Or.inr ⟨h, Or.inl ⟨hw, h'⟩⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl ⟨h ▸ hw, h'⟩⟩))
      · rcases T.total a b hab with h' | h'
        · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h ▸ hw, h'⟩⟩))
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hw, h'⟩⟩)
    · exact Or.inr (Or.inr (Or.inl h))
  let σ : LinearOrder V :=
    { le := fun a b => a = b ∨ r a b
      lt := r
      le_refl := fun a => Or.inl rfl
      le_trans := by
        rintro a b d (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (tr _ _ _ h1 h2)
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · exact irr _ h
          · exact irr _ (tr _ _ _ h h')
        · rintro ⟨rfl | h, h'⟩
          · exact absurd (Or.inl rfl) h'
          · exact h
      le_antisymm := by
        rintro a b (rfl | h) (h' | h')
        · rfl
        · rfl
        · exact h'.symm
        · exact absurd (tr _ _ _ h h') (irr _)
      le_total := by
        intro a b
        rcases tot a b with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr h)
      toDecidableLE := Classical.decRel _ }
  refine ⟨σ, ?_⟩
  rintro ⟨f, h1, h2⟩
  have h1' : ∀ i j, i < j → r (f i) (f j) := h1
  have h2' : ∀ i j, i < j → (B.Adj i j ↔ T.arc (f j) (f i)) := by
    intro i j hij
    rw [h2]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd (tr _ _ _ (h1' i j hij) h) (irr _)
    · exact fun h => Or.inl ⟨h1 i j hij, h⟩
  refine lemma1 B (fun i => c (f i)) ?_ ?_ ?_
  · intro i j hij
    rcases h1' i j hij with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  · intro i j hij e hw hB
    rcases h1' i j hij with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd e h.ne
    · exact T.asymm _ _ h ((h2' i j hij).1 hB)
    · exact h hw
  · intro i j hij e hw
    rcases h1' i j hij with h | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact absurd e h.ne
    · exact absurd h hw
    · exact (h2' i j hij).2 h

end BACK
