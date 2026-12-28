import CSUBDIR.Iso

/-! The third family: `S` simple with several rows and columns, `C = ℕ²`. -/
open Cardinal
namespace CSUBDIR
universe v
variable {S : Type v} [Semigroup S]

theorem nat2_torsionfree (x : Multiplicative (ℕ × ℕ)) (n : ℕ) (hn : n ≠ 0) (h : x ^ n = 1) :
    x = 1 := by
  have h' : n • x.toAdd = 0 := h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
    mul_eq_zero, hn, false_or] at h1 h2
  exact congrArg Multiplicative.ofAdd (Prod.ext h1 h2 : x.toAdd = 0)

instance nat2_countable : Countable (Multiplicative (ℕ × ℕ)) :=
  inferInstanceAs (Countable (ℕ × ℕ))

instance nat2_fg : Monoid.FG (Multiplicative (ℕ × ℕ)) := inferInstance

/-- `S` simple with at least two rows and two columns, `C = ℕ²`. -/
theorem simple_continuum [Finite S] (hS : Simple S) (e : S) (he : e * e = e)
    (hR : ∃ s, ¬ ∃ w, s = e * w) (hC : ∃ s, ¬ ∃ w, s = w * e) :
    #(SP (Multiplicative (ℕ × ℕ)) S) = 𝔠 ∧ #(Classes (Multiplicative (ℕ × ℕ)) S) = 𝔠 := by
  let R : S → Prop := fun s => ∃ w, s = e * w
  let C : S → Prop := fun s => ∃ w, s = w * e
  have hRm : ∀ s t, R (s * t) ↔ R s := by
    intro s t
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := hS.right s t
      exact ⟨w * z, by rw [← mul_assoc, ← hw, hz]⟩
    · rintro ⟨w, rfl⟩; exact ⟨w * t, mul_assoc _ _ _⟩
  have hCm : ∀ s t, C (s * t) ↔ C t := by
    intro s t
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := hS.left t s
      exact ⟨z * w, by rw [mul_assoc, ← hw, ← mul_assoc, hz]⟩
    · rintro ⟨w, rfl⟩; exact ⟨s * w, (mul_assoc _ _ _).symm⟩
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hC
  have hRab : ¬ R (a * b) := fun h => ha ((hRm _ _).1 h)
  have hCab : ¬ C (a * b) := fun h => hb ((hCm _ _).1 h)
  let X : Set ℕ → SP (Multiplicative (ℕ × ℕ)) S := fun A =>
    ⟨{ carrier := {p | 2 ≤ p.1.toAdd.1 ∨ (p.1.toAdd.1 = 1 ∧ p.1.toAdd.2 ∈ A) ∨
          (1 ≤ p.1.toAdd.1 ∧ (R p.2 ∨ C p.2)) ∨ (R p.2 ∧ C p.2)}
       mul_mem' := by
        rintro ⟨a, s⟩ ⟨b, t⟩ h h'
        simp only [Set.mem_ofPred_eq, Prod.mk_mul_mk, toAdd_mul, Prod.fst_add, hRm, hCm] at h h' ⊢
        have h1 : 1 ≤ a.toAdd.1 ∨ (R s ∧ C s) := by
          rcases h with h | h | h | h
          exacts [Or.inl (by omega), Or.inl h.1.ge, Or.inl h.1, Or.inr h]
        have h2 : 1 ≤ b.toAdd.1 ∨ (R t ∧ C t) := by
          rcases h' with h | h | h | h
          exacts [Or.inl (by omega), Or.inl h.1.ge, Or.inl h.1, Or.inr h]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr h2.2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl h1.1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.1, h2.2⟩)) },
     ⟨fun c => ⟨e, Or.inr (Or.inr (Or.inr ⟨⟨e, he.symm⟩, ⟨e, he.symm⟩⟩))⟩,
      fun s => ⟨Multiplicative.ofAdd (2, 0), Or.inl le_rfl⟩⟩⟩
  refine continuum_of_family nat2_torsionfree (MonoidHom.id _) X e he
    (fun A m s => Or.inr (Or.inr (Or.inr ⟨⟨s * e, mul_assoc _ _ _⟩, ⟨e * s, rfl⟩⟩))) ?_
  intro A B hAB n hn
  by_contra hnB
  let d : Multiplicative (ℕ × ℕ) := Multiplicative.ofAdd (1, n)
  refine absurd (hAB d) (N_lt ?_ ?_ (q := (d, a * b)) ?_ rfl ?_).ne'
  · exact (Set.finite_singleton d).subset fun m hm => hm
  · rintro ⟨m, s⟩ hp hm
    have hm' : m = d := hm
    subst hm'
    rcases hp with h | h | h | h
    · exact absurd h (by change ¬ (2 ≤ 1); omega)
    · exact absurd h.2 hnB
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl ⟨rfl, hn⟩)
  · rintro (h | h | h | h)
    · exact absurd h (by change ¬ (2 ≤ 1); omega)
    · exact hnB h.2
    · exact h.2.elim hRab hCab
    · exact hRab h.1

end CSUBDIR
