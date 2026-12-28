import CSUBDIR.Constr
import CSUBDIR.ConstrRegular
import CSUBDIR.ConstrSimple
import CSUBDIR.Groups
import CSUBDIR.Count
import CSUBDIR.Rank
import CSUBDIR.Checks

/-! Theorem A, Theorem B and the answer to Question 1. -/
open Cardinal
namespace CSUBDIR
universe u v

instance countable_mul_pi (r : ℕ) : Countable (Multiplicative (Fin r → ℤ)) :=
  inferInstanceAs (Countable (Fin r → ℤ))

theorem fg_countable (G : Type u) [CommGroup G] [Group.FG G] : Countable G := by
  obtain ⟨θ, -, h⟩ := exists_theta G
  have : (Set.univ : Set G) = ⋃ d, {g | θ g = d} := by ext g; simp
  exact Set.countable_univ_iff.1 (this ▸ Set.countable_iUnion fun d => (h d).countable)

theorem torsionfree_pi (r : ℕ) (x : Multiplicative (Fin r → ℤ)) (n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  have h' : n • x.toAdd = 0 := h
  have : x.toAdd = 0 := by
    rcases smul_eq_zero.1 h' with h | h
    · exact absurd h hn
    · exact h
  exact this

theorem not_countable_of_eq {α : Type u} (h : #α = 𝔠) : ¬ Countable α := fun hc =>
  absurd (mk_le_aleph0_iff.2 hc) (by rw [h]; exact not_le.2 aleph0_lt_continuum)

theorem rank_one (S : Type v) [Semigroup S] [Finite S] (G : Type u) [CommGroup G] [Group.FG G]
    (hr : Module.finrank ℤ (Additive G) = 1) :
    (Countable (SP G S) ↔ Regular S) ∧ (Countable (Classes G S) ↔ Regular S) ∧
      (¬ Regular S → #(SP G S) = 𝔠 ∧ #(Classes G S) = 𝔠) := by
  have := fg_countable G
  obtain ⟨θ, hθ, hfin⟩ := exists_theta G
  let i : Fin (Module.finrank ℤ (Additive G)) := ⟨0, by omega⟩
  have hi : ∀ j, j = i := fun j => Fin.ext (by have := j.2; change j.1 = 0; omega)
  have h1 : Regular S → Countable (SP G S) := by
    intro hS
    let ev : Multiplicative (Fin (Module.finrank ℤ (Additive G)) → ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ) i)
    refine regular_countable hS G (ev.comp θ) ((hfin 1).subset ?_)
    intro g hg
    have hg' : (θ g).toAdd i = 0 := hg
    have : (θ g).toAdd = 0 := by funext j; rw [hi j]; exact hg'
    exact this
  have h2 : ¬ Regular S → #(SP G S) = 𝔠 ∧ #(Classes G S) = 𝔠 := by
    intro hS
    exact not_regular_continuum (torsionfree_pi _) θ hθ hfin (fun d => d.toAdd i) rfl
      (fun n => ⟨Multiplicative.ofAdd fun _ => (n : ℤ) + 1, rfl⟩) hS
  refine ⟨⟨fun h => ?_, h1⟩, ⟨fun h => ?_, fun h => ?_⟩, h2⟩
  · by_contra hS; exact not_countable_of_eq (h2 hS).1 h
  · by_contra hS; exact not_countable_of_eq (h2 hS).2 h
  · have := h1 h; exact Quotient.countable

theorem rank_two (S : Type v) [Semigroup S] [Finite S] (G : Type u) [CommGroup G] [Group.FG G]
    (hr : 2 ≤ Module.finrank ℤ (Additive G)) (hS : ¬ Simple S) :
    #(SP G S) = 𝔠 ∧ #(Classes G S) = 𝔠 := by
  have := fg_countable G
  obtain ⟨θ, hθ, hfin⟩ := exists_theta G
  let i : Fin (Module.finrank ℤ (Additive G)) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℤ (Additive G)) := ⟨1, by omega⟩
  refine not_simple_continuum (torsionfree_pi _) θ hθ hfin (fun d => d.toAdd i)
    (fun d => d.toAdd j) (fun a b => rfl)
    (fun n => ⟨Multiplicative.ofAdd fun k => if k = i then 1 else (n : ℤ), ?_, ?_⟩) hS
  · simp
  · have : j ≠ i := by simp [i, j, Fin.ext_iff]
    simp [this]

theorem finrank_int2 : Module.finrank ℤ (Additive (Multiplicative (ℤ × ℤ))) = 2 := by
  have : Module.finrank ℤ (ℤ × ℤ) = 2 := by simp
  exact this

theorem theoremA : TheoremA.{u, v} := by
  intro S _ _
  refine ⟨fun G _ _ => ⟨?_, rank_one S G, rank_two S G⟩, ⟨fun h => ?_, fun hS G _ _ => ?_⟩⟩
  · rintro (hr | hS)
    · obtain ⟨θ, -, hfin⟩ := exists_theta G
      have : Finite G := by
        refine Set.finite_univ_iff.1 ((hfin 1).subset fun g _ => ?_)
        have : (θ g).toAdd = 0 := by funext j; exact absurd j.2 (by omega)
        exact this
      exact Finite.of_injective (fun P : SP G S => (P.1 : Set (G × S))) fun P Q h =>
        Subtype.ext (SetLike.coe_injective h)
    · exact simple_finite hS G
  · by_contra hS
    exact not_countable_of_eq (rank_two S (Multiplicative (ℤ × ℤ)) finrank_int2.ge hS).1 (h _)
  · have := simple_finite hS G; infer_instance

/-- (1) ⇒ (2) of Theorem B with `C` in any universe. -/
theorem countable_of_group {S : Type v} [Semigroup S] [Finite S]
    (h : IsLeftGroup S ∨ IsRightGroup S) (C : Type u) [CommSemigroup C] (hC : SemigroupFG C) :
    Countable (SP C S) := by
  obtain ⟨n, hn, hid⟩ := exists_pow_idem (W := WithOne S)
  have hg : ∀ t : S, ∃ g : S, (t : WithOne S) ^ n = g ∧ g * g = g := by
    intro t
    obtain ⟨g, hg⟩ := pow_coe' t hn
    have := hid (t : WithOne S)
    rw [hg] at this
    exact ⟨g, hg, by exact_mod_cast this⟩
  refine countable_of_absorb hC hn (h.imp (fun h s t => ?_) (fun h s t => ?_))
  · obtain ⟨g, h1, h2⟩ := hg t
    rw [h1]; exact_mod_cast h.mul_idem g h2 s
  · obtain ⟨g, h1, h2⟩ := hg t
    rw [h1]; exact_mod_cast h.idem_mul g h2 s

theorem theoremB : TheoremB.{v} := by
  intro S _ _ _
  tfae_have 1 → 2 := fun h C _ hC => countable_of_group h C hC
  tfae_have 2 → 3 := fun h C _ hC => by have := h C hC; exact Quotient.countable
  tfae_have 3 → 4 := fun h =>
    (mk_le_aleph0_iff.2 (h _ fg_nat2)).trans_lt aleph0_lt_continuum
  tfae_have 4 → 1 := by
    intro h
    by_cases hS : Simple S
    · obtain ⟨e, -, he⟩ := exists_idem_mem (S := S) (I := Set.univ)
        (fun _ _ _ => ⟨trivial, trivial⟩) Set.univ_nonempty
      by_cases hR : ∃ s, ¬ ∃ w, s = e * w
      · by_cases hC : ∃ s, ¬ ∃ w, s = w * e
        · exact absurd (simple_continuum hS e he hR hC).2 h.ne
        · push Not at hC; exact Or.inl (isLeftGroup_of_simple hS e he hC)
      · push Not at hR; exact Or.inr (isRightGroup_of_simple hS e he hR)
    · refine absurd (not_simple_continuum nat2_torsionfree
        (MonoidHom.id (Multiplicative (ℕ × ℕ))) Function.surjective_id
        (fun d => (Set.finite_singleton d).subset fun m hm => hm)
        (fun d => (d.toAdd.1 : ℤ)) (fun d => (d.toAdd.2 : ℤ)) (fun a b => ?_)
        (fun n => ⟨Multiplicative.ofAdd (1, n), rfl, rfl⟩) hS).2 h.ne
      simp
  tfae_finish

theorem regular_fin2 : Regular (Fin 2) := by unfold Regular; decide

theorem not_simple_fin2 : ¬ Simple (Fin 2) := by
  intro h
  have := h {0} ⟨0, rfl⟩ (by
    intro x hx s; simp only [Set.mem_singleton_iff] at *; subst hx; simp)
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := this ▸ Set.mem_univ _
  simp at h1

theorem question1No : Question1No := by
  obtain ⟨h1, h2⟩ :=
    rank_two (Fin 2) (Multiplicative (ℤ × ℤ)) finrank_int2.ge not_simple_fin2
  exact ⟨fun h => not_countable_of_eq h1 (h _ regular_fin2 _),
    fun h => not_countable_of_eq h2 (h _ regular_fin2 _), regular_fin2, h1, h2⟩

end CSUBDIR

#print axioms CSUBDIR.question1No
#print axioms CSUBDIR.theoremB
#print axioms CSUBDIR.countable_of_group
#print axioms CSUBDIR.theoremA
