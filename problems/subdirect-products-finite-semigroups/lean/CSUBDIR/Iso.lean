import CSUBDIR.Basic

/-! Lemma 1 (what an isomorphism does to first coordinates) and the counting argument. -/
open Cardinal
namespace CSUBDIR
universe u v
variable {M : Type u} {S : Type v} {D : Type} [CommMonoid M] [Semigroup S] [CommMonoid D]

/-- First coordinates transform by a homomorphism `ψ`. -/
theorem lemma1 [Finite S] [IsCancelMul D] (hT : ∀ (x : D) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1)
    (θ : M →* D) {P P' : Subsemigroup (M × S)} (e : S) (he : e * e = e)
    (hP : ∀ m s, (m, e * s * e) ∈ P) (f : P ≃* P') :
    ∃ ψ : M →* D, ∀ p : P, θ (f p).1.1 = ψ p.1.1 := by
  let χ : P → D := fun p => θ (f p).1.1
  have hχ : ∀ p q, χ (p * q) = χ p * χ q := by intro p q; simp [χ]
  have hee : ∀ m, (m, e) ∈ P := fun m => by simpa [he] using hP m e
  have h1 : χ ⟨(1, e), hee 1⟩ = 1 := by
    have := hχ ⟨(1, e), hee 1⟩ ⟨(1, e), hee 1⟩
    rw [show (⟨(1, e), hee 1⟩ * ⟨(1, e), hee 1⟩ : P) = ⟨(1, e), hee 1⟩ from
      Subtype.ext (by simp [he])] at this
    exact (mul_left_cancel (a := χ ⟨(1, e), hee 1⟩) (by rw [mul_one]; exact this)).symm
  let ψ : M →* D :=
    { toFun := fun m => χ ⟨(m, e), hee m⟩
      map_one' := h1
      map_mul' := fun a b => by
        rw [← hχ]; congr 1; exact Subtype.ext (by simp [he]) }
  let ρ : S → D := fun s => χ ⟨(1, e * s * e), hP 1 s⟩
  have hρpow : ∀ s (k : ℕ), ∃ t, ρ s ^ (k + 1) = ρ t := by
    intro s k
    induction k with
    | zero => exact ⟨s, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t * e * s, ?_⟩
      rw [pow_succ, ht, ← hχ]
      congr 1
      refine Subtype.ext (Prod.ext (by simp) ?_)
      change e * t * e * (e * s * e) = e * (t * e * s) * e
      calc e * t * e * (e * s * e) = e * t * (e * e) * s * e := by simp only [mul_assoc]
        _ = _ := by rw [he]; simp only [mul_assoc]
  have hρ : ∀ s, ρ s = 1 := by
    intro s
    choose g hg using hρpow s
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite g
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm h.symm (by omega)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h2 : ρ s ^ (a + 1) = ρ s ^ (a + p + 1 + 1) := by rw [hg, hg, h]
    refine hT _ (p + 1) (by omega) ?_
    refine (mul_left_cancel (a := ρ s ^ (a + 1)) ?_).symm
    rw [← pow_add, mul_one, h2]; congr 1; ring
  refine ⟨ψ, fun p => ?_⟩
  obtain ⟨⟨c, s⟩, hp⟩ := p
  have e1 : (⟨(1, e), hee 1⟩ * ⟨(c, s), hp⟩ * ⟨(1, e), hee 1⟩ : P) =
      ⟨(c, e), hee c⟩ * ⟨(1, e * s * e), hP 1 s⟩ := by
    refine Subtype.ext (Prod.ext (by simp) ?_)
    change e * s * e = e * (e * s * e)
    simp only [← mul_assoc, he]
  have e2 := congrArg χ e1
  rw [hχ, hχ, hχ, h1, one_mul, mul_one] at e2
  have e3 : χ ⟨(1, e * s * e), hP 1 s⟩ = 1 := hρ s
  rw [e3, mul_one] at e2
  exact e2

/-- Number of elements of `P` over `d`. -/
noncomputable def N (φ : M →* D) (P : Subsemigroup (M × S)) (d : D) : ℕ :=
  {p : M × S | p ∈ P ∧ φ p.1 = d}.ncard

theorem N_iso {θ ψ : M →* D} {P P' : Subsemigroup (M × S)} (f : P ≃* P')
    (h : ∀ p : P, θ (f p).1.1 = ψ p.1.1) (d : D) : N θ P' d = N ψ P d := by
  symm
  refine Set.ncard_congr (fun p hp => (f ⟨p, hp.1⟩).1) ?_ ?_ ?_
  · intro p hp; exact ⟨(f ⟨p, hp.1⟩).2, by rw [h]; exact hp.2⟩
  · intro p q hp hq hpq
    exact congrArg Subtype.val (f.injective (Subtype.ext hpq))
  · intro q hq
    refine ⟨(f.symm ⟨q, hq.1⟩).1, ⟨(f.symm ⟨q, hq.1⟩).2, ?_⟩, by simp⟩
    rw [← h]; simpa using hq.2

theorem N_lt [Finite S] {θ : M →* D} {P Q : Subsemigroup (M × S)} {d : D}
    (hfin : {m | θ m = d}.Finite) (hsub : ∀ p ∈ P, θ p.1 = d → p ∈ Q)
    {q : M × S} (hq : q ∈ Q) (hqd : θ q.1 = d) (hqP : q ∉ P) : N θ P d < N θ Q d := by
  refine Set.ncard_lt_ncard ⟨fun p hp => ⟨hsub p hp.1 hp.2, hp.2⟩, fun h => hqP (h ⟨hq, hqd⟩).1⟩ ?_
  exact (hfin.prod (Set.finite_univ (α := S))).subset fun p hp => ⟨hp.2, trivial⟩

theorem countable_hom {M : Type u} [CommMonoid M] [Monoid.FG M] [Countable D] :
    Countable (M →* D) := by
  obtain ⟨T, hT, hfin⟩ := (Monoid.fg_iff (M := M)).1 inferInstance
  have := hfin.to_subtype
  refine Function.Injective.countable (f := fun (f : M →* D) (t : T) => f t) ?_
  intro f g h
  exact MonoidHom.eq_of_eqOn_denseM hT fun x hx => congrFun h ⟨x, hx⟩

theorem mk_SP_le [Countable M] [Finite S] : #(SP M S) ≤ 𝔠 := by
  have h1 : #(SP M S) ≤ #(Set (M × S)) :=
    mk_le_of_injective (f := fun P => (P.1 : Set (M × S))) fun P Q h =>
      Subtype.ext (SetLike.coe_injective h)
  refine h1.trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

/-- A family separated by `N` gives continuum many isomorphism types. -/
theorem continuum_of_family [Finite S] [Countable M] [Monoid.FG M] [Countable D] [IsCancelMul D]
    (hT : ∀ (x : D) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1)
    (θ : M →* D) (X : Set ℕ → SP M S) (e : S) (he : e * e = e)
    (hP : ∀ A m s, (m, e * s * e) ∈ (X A).1)
    (hinj : ∀ A B, (∀ d, N θ (X A).1 d = N θ (X B).1 d) → A ⊆ B) :
    #(SP M S) = 𝔠 ∧ #(Classes M S) = 𝔠 := by
  let g : Set ℕ → Classes M S := fun A => Quotient.mk _ (X A)
  have hrep : ∀ A, ∃ ψ : M →* D, ∀ d,
      N θ (X A).1 d = N ψ (X (Function.invFun g (g A))).1 d := by
    intro A
    have h1 : g (Function.invFun g (g A)) = g A := Function.invFun_eq ⟨A, rfl⟩
    obtain ⟨f⟩ : Nonempty ((X (Function.invFun g (g A))).1 ≃* (X A).1) := Quotient.exact h1
    obtain ⟨ψ, hψ⟩ := lemma1 hT θ e he (hP _) f
    exact ⟨ψ, N_iso f hψ⟩
  choose ψ hψ using hrep
  have hi : Function.Injective (fun A => (g A, ψ A)) := by
    intro A B h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    have : ∀ d, N θ (X A).1 d = N θ (X B).1 d := fun d => by rw [hψ A, hψ B, h1, h2]
    exact Set.Subset.antisymm (hinj A B this) (hinj B A fun d => (this d).symm)
  have : Countable (M →* D) := countable_hom
  have hle := lift_mk_le_lift_mk_of_injective hi
  have hge : 𝔠 ≤ #(Classes M S) := by
    by_contra hlt
    push Not at hlt
    have h3 : #(Classes M S × (M →* D)) < 𝔠 := by
      rw [mk_prod]
      refine mul_lt_of_lt aleph0_le_continuum ?_ ?_
      · simpa using hlt
      · refine lt_of_le_of_lt ?_ aleph0_lt_continuum
        simpa using (mk_le_aleph0 (α := M →* D))
    rw [mk_set, mk_nat, two_power_aleph0] at hle
    simp only [lift_continuum, lift_id', lift_uzero] at hle
    exact absurd h3 (not_lt.2 (by simpa using hle))
  exact ⟨le_antisymm mk_SP_le (hge.trans mk_quotient_le),
    le_antisymm (mk_quotient_le.trans mk_SP_le) hge⟩

end CSUBDIR
