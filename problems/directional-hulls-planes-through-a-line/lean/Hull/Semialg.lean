/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Defs
import Hull.Local

/-!
# Closure properties of semialgebraic sets given by polynomials of degree at most two
-/

namespace ThreePlanes

open MvPolynomial

/-- `g` is given by a polynomial of total degree at most `d`. -/
def PolyD (d : ℕ) (g : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ d ∧ ∀ v, eval v P = g v

theorem PolyD.mono {d e : ℕ} (h : d ≤ e) {g : (Fin 3 → ℝ) → ℝ} : PolyD d g → PolyD e g :=
  fun ⟨P, h1, h2⟩ => ⟨P, h1.trans h, h2⟩

theorem polyD_const (d : ℕ) (c : ℝ) : PolyD d fun _ => c :=
  ⟨C c, by simp, fun v => by simp⟩

theorem PolyD.add {d : ℕ} {f g : (Fin 3 → ℝ) → ℝ} : PolyD d f → PolyD d g →
    PolyD d fun v => f v + g v :=
  fun ⟨P, h1, h2⟩ ⟨R, h3, h4⟩ =>
    ⟨P + R, (totalDegree_add _ _).trans (max_le h1 h3), fun v => by rw [map_add, h2, h4]⟩

theorem PolyD.mul {d e : ℕ} {f g : (Fin 3 → ℝ) → ℝ} : PolyD d f → PolyD e g →
    PolyD (d + e) fun v => f v * g v :=
  fun ⟨P, h1, h2⟩ ⟨R, h3, h4⟩ =>
    ⟨P * R, (totalDegree_mul _ _).trans (add_le_add h1 h3), fun v => by rw [map_mul, h2, h4]⟩

theorem PolyD.smul {d : ℕ} {g : (Fin 3 → ℝ) → ℝ} (h : PolyD d g) (c : ℝ) :
    PolyD d fun v => c * g v := by
  simpa using (polyD_const 0 c).mul h

theorem PolyD.sub {d : ℕ} {f g : (Fin 3 → ℝ) → ℝ} (h : PolyD d f) (h' : PolyD d g) :
    PolyD d fun v => f v - g v := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem polyD_linear (l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : PolyD 1 l := by
  have hX : ∀ i : Fin 3, PolyD 1 fun v => l (Pi.single i 1) * v i := fun i =>
    PolyD.smul ⟨X i, by simp, fun v => by simp⟩ _
  have h := ((hX 0).add (hX 1)).add (hX 2)
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨P, h1, fun v => ?_⟩
  rw [h2, LinearMap.pi_apply_eq_sum_univ l v, Fin.sum_univ_three]
  simp only [smul_eq_mul]
  have e : ∀ i : Fin 3, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    intro i; funext j; simp [Pi.single_apply, eq_comm]
  simp only [e]
  ring

theorem polyD_qd {x y : (Fin 3 → ℝ) → ℝ} (hx : PolyD 1 x) (hy : PolyD 1 y) (c : Fin 6 → ℝ) :
    PolyD 2 fun v => qd c (x v, y v) := by
  have x2 := hx.mono (show 1 ≤ 2 by norm_num)
  have y2 := hy.mono (show 1 ≤ 2 by norm_num)
  have h := ((((polyD_const 2 (c 0)).add (x2.smul (c 1))).add (y2.smul (c 2))).add
    ((hx.mul hx).smul (c 3))).add (((hy.mul hy).smul (c 4)).add ((hx.mul hy).smul (c 5)))
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨P, h1, fun v => ?_⟩
  rw [h2]
  simp only [qd]
  ring

variable {d : ℕ}

theorem sa_iUnion {κ : Type} [Finite κ] {S : κ → Set (Fin 3 → ℝ)}
    (h : ∀ k, SemialgebraicOfDegree d (S k)) : SemialgebraicOfDegree d (⋃ k, S k) := by
  choose ι hι p₀ p₁ h0 h1 h2 using h
  refine ⟨Σ k, ι k, inferInstance, fun i => p₀ i.1 i.2, fun i => p₁ i.1 i.2,
    fun i => h0 i.1 i.2, fun i => h1 i.1 i.2, ?_⟩
  rw [Set.iUnion_sigma]
  exact Set.iUnion_congr h2

theorem sa_inter {S T : Set (Fin 3 → ℝ)} :
    SemialgebraicOfDegree d S → SemialgebraicOfDegree d T → SemialgebraicOfDegree d (S ∩ T) := by
  classical
  rintro ⟨ι, hι, p₀, p₁, h0, h1, rfl⟩ ⟨κ, hκ, q₀, q₁, k0, k1, rfl⟩
  refine ⟨ι × κ, inferInstance, fun i => p₀ i.1 ∪ q₀ i.2, fun i => p₁ i.1 ∪ q₁ i.2, ?_, ?_, ?_⟩
  · intro i p hp
    exact (Finset.mem_union.1 hp).elim (h0 _ _) (k0 _ _)
  · intro i p hp
    exact (Finset.mem_union.1 hp).elim (h1 _ _) (k1 _ _)
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨i, a, b⟩, ⟨j, a', b'⟩⟩
      exact ⟨(i, j), fun p hp => hp.elim (a p) (a' p), fun p hp => hp.elim (b p) (b' p)⟩
    · rintro ⟨⟨i, j⟩, a, b⟩
      exact ⟨⟨i, fun p hp => a p (.inl hp), fun p hp => b p (.inl hp)⟩,
        ⟨j, fun p hp => a p (.inr hp), fun p hp => b p (.inr hp)⟩⟩

theorem sa_univ : SemialgebraicOfDegree d Set.univ :=
  ⟨Unit, inferInstance, fun _ => ∅, fun _ => ∅, by simp, by simp,
    by ext v; simp⟩

theorem sa_zero {g : (Fin 3 → ℝ) → ℝ} (h : PolyD d g) : SemialgebraicOfDegree d {v | g v = 0} := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨Unit, inferInstance, fun _ => {P}, fun _ => ∅, by simpa using h1, by simp, ?_⟩
  ext v; simp [h2]

theorem sa_pos {g : (Fin 3 → ℝ) → ℝ} (h : PolyD d g) : SemialgebraicOfDegree d {v | 0 < g v} := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨Unit, inferInstance, fun _ => ∅, fun _ => {P}, by simp, by simpa using h1, ?_⟩
  ext v; simp [h2]

theorem sa_nonneg {g : (Fin 3 → ℝ) → ℝ} (h : PolyD d g) :
    SemialgebraicOfDegree d {v | 0 ≤ g v} := by
  have : {v | 0 ≤ g v} = ⋃ b : Bool, if b then {v | g v = 0} else {v | 0 < g v} := by
    ext v
    simp only [Set.mem_iUnion, Bool.exists_bool, Bool.false_eq_true, ite_false, ite_true,
      Set.mem_ofPred_eq]
    rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]
  rw [this]
  refine sa_iUnion fun b => ?_
  cases b
  · simpa using sa_pos h
  · simpa using sa_zero h

theorem sa_iInter {κ : Type} [Finite κ] {S : κ → Set (Fin 3 → ℝ)}
    (h : ∀ k, SemialgebraicOfDegree d (S k)) : SemialgebraicOfDegree d (⋂ k, S k) := by
  classical
  have := Fintype.ofFinite κ
  have key : ∀ s : Finset κ, SemialgebraicOfDegree d (⋂ k ∈ s, S k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using sa_univ
    | insert a s _ ih => rw [Finset.set_biInter_insert]; exact sa_inter (h a) ih
  simpa using key Finset.univ

end ThreePlanes
