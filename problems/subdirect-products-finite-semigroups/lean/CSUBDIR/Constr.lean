import CSUBDIR.Iso

/-! The family for `S` not simple. -/
open Cardinal
namespace CSUBDIR
universe u v
variable {M : Type u} {S : Type v} {D : Type} [CommMonoid M] [Semigroup S] [CommMonoid D]

/-- `S` not simple; `x, y` are two additive coordinates on `D`. -/
theorem not_simple_continuum [Finite S] [Countable M] [Monoid.FG M] [Countable D] [IsCancelMul D]
    (hT : ∀ (x : D) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1)
    (θ : M →* D) (hθ : Function.Surjective θ) (hfin : ∀ d, {m | θ m = d}.Finite)
    (x y : D → ℤ) (hx : ∀ a b, x (a * b) = x a + x b)
    (hxy : ∀ n : ℕ, ∃ d, x d = 1 ∧ y d = n) (hS : ¬ Simple S) :
    #(SP M S) = 𝔠 ∧ #(Classes M S) = 𝔠 := by
  unfold Simple at hS; push Not at hS
  obtain ⟨I, hne, hI, hI'⟩ := hS
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∉ I := by
    by_contra h; push Not at h; exact hI' (Set.eq_univ_of_forall h)
  obtain ⟨e, heI, he⟩ := exists_idem_mem hI hne
  let X : Set ℕ → SP M S := fun A =>
    ⟨{ carrier := {p | p.2 ∈ I ∨ 2 ≤ x (θ p.1) ∨ (x (θ p.1) = 1 ∧ ∃ n ∈ A, y (θ p.1) = (n : ℤ))}
       mul_mem' := by
        rintro ⟨a, s⟩ ⟨b, t⟩ h h'
        simp only [Set.mem_ofPred_eq, Prod.mk_mul_mk, map_mul, hx] at h h' ⊢
        rcases h with h | h
        · exact Or.inl (hI s h t).2
        rcases h' with h' | h'
        · exact Or.inl (hI t h' s).1
        right; left
        have h1 : 1 ≤ x (θ a) := by rcases h with h | h; exacts [by omega, h.1.ge]
        have h2 : 1 ≤ x (θ b) := by rcases h' with h | h; exacts [by omega, h.1.ge]
        omega },
     by
      refine ⟨fun c => ⟨e, Or.inl heI⟩, fun s => ?_⟩
      obtain ⟨d, hd, -⟩ := hxy 0
      obtain ⟨m, hm⟩ := hθ (d * d)
      exact ⟨m, Or.inr (Or.inl (by simp only [hm, hx, hd]; norm_num))⟩⟩
  refine continuum_of_family hT θ X e he (fun A m s => Or.inl (hI _ (hI e heI s).2 e).2) ?_
  intro A B hAB n hn
  by_contra hnB
  obtain ⟨d, hd1, hd2⟩ := hxy n
  obtain ⟨m, hm⟩ := hθ d
  have hnot : ∀ s, s ∉ I → (m, s) ∉ (X B).1 := by
    rintro s hs (h | h | ⟨-, k, hk, h⟩)
    · exact hs h
    · simp only [hm, hd1] at h; omega
    · simp only [hm, hd2] at h
      exact hnB (by rwa [show n = k by exact_mod_cast h])
  refine absurd (hAB d) (N_lt (hfin d) ?_ (q := (m, s₀)) ?_ hm (hnot s₀ hs₀)).ne'
  · rintro ⟨m', s⟩ hp hm'
    rcases hp with h | h | ⟨-, k, hk, h⟩
    · exact Or.inl h
    · simp only at hm' h; rw [hm', hd1] at h; omega
    · simp only at hm' h; rw [hm', hd2] at h
      exact absurd (by rwa [show n = k by exact_mod_cast h]) hnB
  · exact Or.inr (Or.inr ⟨by simp only [hm, hd1], n, hn, by simp only [hm, hd2]⟩)

end CSUBDIR
