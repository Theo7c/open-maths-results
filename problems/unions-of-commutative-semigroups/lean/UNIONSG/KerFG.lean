import UNIONSG.Redei
import UNIONSG.Dickson

/-! # Part A, core: a kernel congruence is finitely generated

`M` is a monoid with maps `β i : N i →* M` from finitely generated commutative monoids, and
`π : M →* W` is such that the images of the `N i` cover the image of `π`. -/

namespace UNIONSG
universe u v

/-- Finitely many pairs of `ker π` force the property `P` of congruences. -/
def Forced {M : Type u} {W : Type v} [Monoid M] [Monoid W] (π : M →* W) (P : Con M → Prop) : Prop :=
  ∃ K : Finset (M × M), (∀ p ∈ K, π p.1 = π p.2) ∧ ∀ ρ : Con M, (∀ p ∈ K, ρ p.1 p.2) → P ρ

section
variable {M : Type u} {W : Type v} [Monoid M] [Monoid W] {π : M →* W}

theorem Forced.pair {a b : M} (h : π a = π b) : Forced π fun ρ => ρ a b :=
  ⟨{(a, b)}, by simpa using h, fun ρ hρ => hρ (a, b) (by simp)⟩

theorem Forced.mono {P Q : Con M → Prop} (h : Forced π P) (hPQ : ∀ ρ, P ρ → Q ρ) : Forced π Q :=
  let ⟨K, h1, h2⟩ := h; ⟨K, h1, fun ρ hρ => hPQ ρ (h2 ρ hρ)⟩

theorem Forced.all {ι : Type*} (s : Finset ι) {P : ι → Con M → Prop}
    (h : ∀ i ∈ s, Forced π (P i)) : Forced π fun ρ => ∀ i ∈ s, P i ρ := by
  classical
  choose! K h1 h2 using h
  refine ⟨s.biUnion K, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.1 hp
    exact h1 i hi p hp
  · intro ρ hρ i hi
    exact h2 i hi ρ fun p hp => hρ p (Finset.mem_biUnion.2 ⟨i, hi, hp⟩)

theorem Forced.and {P Q : Con M → Prop} (hP : Forced π P) (hQ : Forced π Q) :
    Forced π fun ρ => P ρ ∧ Q ρ := by
  classical
  obtain ⟨K, h1, h2⟩ := hP
  obtain ⟨L, h3, h4⟩ := hQ
  refine ⟨K ∪ L, ?_, fun ρ hρ => ⟨h2 ρ fun p hp => hρ p (Finset.mem_union_left _ hp),
    h4 ρ fun p hp => hρ p (Finset.mem_union_right _ hp)⟩⟩
  intro p hp
  rcases Finset.mem_union.1 hp with hp | hp
  · exact h1 p hp
  · exact h3 p hp

variable {A B : Type u} [CommMonoid A] [CommMonoid B] (α : A →* M) (β : B →* M)

/-- The congruence `c d b ~ c' d b'` on `A × B`. -/
def sandwich (ρ : Con M) (d : M) : Con (A × B) where
  r p q := ρ (α p.1 * d * β p.2) (α q.1 * d * β q.2)
  iseqv := ⟨fun _ => ρ.refl _, fun h => ρ.symm h, fun h h' => ρ.trans h h'⟩
  mul' := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ ⟨p, q⟩ ⟨p', q'⟩ h h'
    have e : ∀ (c p : A) (b q : B), α (c * p) * d * β (b * q) = α p * (α c * d * β b) * β q := by
      intro c p b q
      rw [mul_comm c p, map_mul, map_mul]; simp only [mul_assoc]
    have e' : ∀ (c p : A) (b q : B), α (c * p) * d * β (b * q) = α c * (α p * d * β q) * β b := by
      intro c p b q
      rw [mul_comm b q, map_mul, map_mul]; simp only [mul_assoc]
    change ρ (α (c * p) * d * β (b * q)) (α (c' * p') * d * β (b' * q'))
    refine ρ.trans (y := α (c' * p) * d * β (b' * q)) ?_ ?_
    · rw [e, e]; exact ρ.mul (ρ.mul (ρ.refl _) h) (ρ.refl _)
    · rw [e', e']; exact ρ.mul (ρ.mul (ρ.refl _) h') (ρ.refl _)

variable [Monoid.FG A] [Monoid.FG B]

theorem transfer (d : M) : Forced π fun ρ => ∀ (c c' : A) (b b' : B),
    π (α c * d * β b) = π (α c' * d * β b') → ρ (α c * d * β b) (α c' * d * β b') := by
  classical
  obtain ⟨r, hr⟩ := redei (sandwich α β (Con.ker π) d)
  refine ⟨r.image fun p => (α p.1.1 * d * β p.1.2, α p.2.1 * d * β p.2.2), ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨p, p'⟩, hp, rfl⟩ := Finset.mem_image.1 hq
    have : sandwich α β (Con.ker π) d p p' := hr ▸ ConGen.Rel.of _ _ hp
    exact this
  · intro ρ hρ c c' b b' h
    have h1 : conGen (fun a b => (a, b) ∈ r) ≤ sandwich α β ρ d :=
      Con.conGen_le.2 fun p p' hp => hρ _ (Finset.mem_image.2 ⟨(p, p'), hp, rfl⟩)
    have h2 : sandwich α β (Con.ker π) d (c, b) (c', b') := h
    rw [← hr] at h2
    exact h1 h2

theorem forced_mul (t : M) : Forced π fun ρ => ∀ (a : A) (b : B),
    π (α a * t) = π (β b) → ρ (α a * t) (β b) := by
  obtain ⟨F, hF, hF'⟩ := wqo_basis (dickson_comm (N := A × B)) {p | π (α p.1 * t) = π (β p.2)}
  refine (Forced.all F (P := fun p ρ => ρ (α p.1 * t) (β p.2) ∧ ∀ (c c' : A) (b b' : B),
    π (α c * β p.2 * β b) = π (α c' * β p.2 * β b') →
      ρ (α c * β p.2 * β b) (α c' * β p.2 * β b'))
    fun p hp => (Forced.pair (hF p hp)).and (transfer α β (β p.2))).mono ?_
  intro ρ hρ a b hab
  obtain ⟨⟨g, d⟩, hgd, ⟨c, b'⟩, hc⟩ := hF' (a, b) hab
  obtain ⟨rfl, rfl⟩ : a = g * c ∧ b = d * b' := by simpa using hc
  obtain ⟨h1, h2⟩ := hρ _ hgd
  have h3 : π (α g * t) = π (β d) := hF _ hgd
  have e : α (g * c) * t = α c * (α g * t) := by rw [mul_comm g c, map_mul, mul_assoc]
  have h4 := h2 c 1 1 b' (by
    simp only [map_one, mul_one, one_mul]
    rw [← map_mul β, ← hab, e, map_mul, map_mul, h3])
  simp only [map_one, mul_one, one_mul, ← map_mul β] at h4
  rw [e]
  exact ρ.trans (ρ.mul (ρ.refl _) h1) h4

end

/-- **Part A, core.** -/
theorem ker_fg {M : Type u} {W : Type v} [Monoid M] [Monoid W] (π : M →* W)
    {n : ℕ} (N : Fin n → Type u) [∀ i, CommMonoid (N i)] [∀ i, Monoid.FG (N i)]
    (β : ∀ i, N i →* M) (X : Finset M) (hX : Submonoid.closure (X : Set M) = ⊤)
    (hπ : ∀ w, ∃ i b, π (β i b) = π w) : ConFG (Con.ker π) := by
  classical
  obtain ⟨K, hK, hK'⟩ := Forced.all (π := π) (Finset.univ : Finset (Fin n)) fun i _ =>
    Forced.all (Finset.univ : Finset (Fin n)) fun k _ =>
      Forced.all (insert 1 X) fun t _ => forced_mul (π := π) (β i) (β k) t
  refine ⟨K, ?_⟩
  have hle : conGen (fun a b => (a, b) ∈ K) ≤ Con.ker π := Con.conGen_le.2 fun a b h => hK _ h
  have key := hK' (conGen fun a b => (a, b) ∈ K) fun p hp => ConGen.Rel.of _ _ hp
  generalize conGen (fun a b => (a, b) ∈ K) = ρ at hle key ⊢
  have hnf : ∀ w, ∃ i b, ρ w (β i b) := by
    intro w
    have hw : w ∈ Submonoid.closure (X : Set M) := hX ▸ Submonoid.mem_top w
    induction hw using Submonoid.closure_induction_right with
    | one =>
      obtain ⟨i, -, -⟩ := hπ 1
      exact ⟨i, 1, (map_one (β i)).symm ▸ ρ.refl 1⟩
    | mul_right x hx y hy ih =>
      obtain ⟨i, b, hb⟩ := ih
      obtain ⟨k, b', hb'⟩ := hπ (β i b * y)
      exact ⟨k, b', ρ.trans (ρ.mul hb (ρ.refl _))
        (key i (by simp) k (by simp) y (Finset.mem_insert_of_mem hy) b b' hb'.symm)⟩
  refine le_antisymm hle fun u v huv => ?_
  obtain ⟨i, a, ha⟩ := hnf u
  obtain ⟨k, b, hb⟩ := hnf v
  have hab : π (β i a) = π (β k b) := (hle ha).symm.trans (Eq.trans huv (hle hb))
  have := key i (by simp) k (by simp) 1 (by simp) a b (by rwa [mul_one])
  rw [mul_one] at this
  exact ρ.trans ha (ρ.trans this (ρ.symm hb))

end UNIONSG
