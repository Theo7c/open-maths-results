import CSUBDIR.Iso

/-! The family for `S` not regular. -/
open Cardinal
namespace CSUBDIR
universe u v
variable {M : Type u} {S : Type v} {D : Type} [CommMonoid M] [Semigroup S] [CommMonoid D]

/-- `S` not regular; `y` is an additive coordinate on `D`. -/
theorem not_regular_continuum [Finite S] [Countable M] [Monoid.FG M] [Countable D] [IsCancelMul D]
    (hT : ∀ (x : D) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1)
    (θ : M →* D) (hθ : Function.Surjective θ) (hfin : ∀ d, {m | θ m = d}.Finite)
    (y : D → ℤ) (hy1 : y 1 = 0) (hy : ∀ n : ℕ, ∃ d, y d = n + 1) (hS : ¬ Regular S) :
    #(SP M S) = 𝔠 ∧ #(Classes M S) = 𝔠 := by
  obtain ⟨I, J, hI, hJ, hne, ⟨k₀, hk₀, hk₀'⟩, hJJ⟩ := exists_ideals_of_not_regular hS
  obtain ⟨e, heI, he⟩ := exists_idem_mem hI hne
  let X : Set ℕ → SP M S := fun A =>
    ⟨{ carrier := {p | p.2 ∈ I ∨ (p.2 ∈ J ∧ ∃ n ∈ A, y (θ p.1) = (n : ℤ) + 1) ∨ θ p.1 = 1}
       mul_mem' := by
        rintro ⟨a, s⟩ ⟨b, t⟩ h h'
        simp only [Set.mem_ofPred_eq, Prod.mk_mul_mk, map_mul] at h h' ⊢
        rcases h with h | h | h
        · exact Or.inl (hI s h t).2
        · rcases h' with h' | h' | h'
          · exact Or.inl (hI t h' s).1
          · exact Or.inl (hJJ s h.1 t h'.1)
          · rw [h', mul_one]; exact Or.inr (Or.inl ⟨(hJ s h.1 t).2, h.2⟩)
        · rcases h' with h' | h' | h'
          · exact Or.inl (hI t h' s).1
          · rw [h, one_mul]; exact Or.inr (Or.inl ⟨(hJ t h'.1 s).1, h'.2⟩)
          · rw [h, h', one_mul]; exact Or.inr (Or.inr rfl) },
     ⟨fun c => ⟨e, Or.inl heI⟩, fun s => ⟨1, Or.inr (Or.inr (map_one θ))⟩⟩⟩
  refine continuum_of_family hT θ X e he (fun A m s => Or.inl (hI _ (hI e heI s).2 e).2) ?_
  intro A B hAB n hn
  by_contra hnB
  obtain ⟨d, hd⟩ := hy n
  obtain ⟨m, hm⟩ := hθ d
  have key : ∀ m' s, θ m' = d → (m', s) ∈ (X B).1 → s ∈ I := by
    rintro m' s hm' (h | ⟨-, k, hk, h⟩ | h)
    · exact h
    · simp only [hm', hd] at h
      exact absurd (by rwa [show n = k by exact_mod_cast (add_right_cancel h)]) hnB
    · simp only [hm'] at h
      rw [h, hy1] at hd; omega
  refine absurd (hAB d) (N_lt (hfin d) ?_ (q := (m, k₀)) ?_ hm fun h => hk₀' (key m k₀ hm h)).ne'
  · rintro ⟨m', s⟩ hp hm'
    exact Or.inl (key m' s hm' hp)
  · exact Or.inr (Or.inl ⟨hk₀, n, hn, by simp only [hm, hd]⟩)

end CSUBDIR
