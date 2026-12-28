import Mathlib

/-! # DENSQ2: definitions and statements -/

namespace DENSQ2
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

section General
/-! `ι` indexes the nonzero primes, `G i` is the completed local ring `D_p`. -/
variable {ι : Type*} (G : ι → Type*) [∀ i, CommRing (G i)] [∀ i, TopologicalSpace (G i)]
  {D : Type*} [CommRing D] [∀ i, Algebra D (G i)] {n : ℕ}

/-- `D^^n`, written as `prod_p (D_p^n)`. -/
abbrev Hat (n : ℕ) := ∀ i, Fin n → G i

/-- The diagonal map `D^n → D^^n`. -/
def emb (x : Fin n → D) : Hat G n := fun i m => algebraMap D (G i) (x m)

/-- `X^`: closure of `X` in `D^^n`. -/
def hat (X : Set (Fin n → D)) : Set (Hat G n) := closure (emb G '' X)

/-- `X(p)`: closure of the image of `X` in `D_p^n`. -/
def loc (X : Set (Fin n → D)) (i : ι) : Set (Fin n → G i) :=
  closure ((fun (x : Fin n → D) m => algebraMap D (G i) (x m)) '' X)

/-- `X = X^ ∩ D^n`. -/
def IsClosedIn (X : Set (Fin n → D)) : Prop := X = emb G ⁻¹' hat G X

/-- `X^ = prod_p X(p)` and every `X(p)` is open. -/
def OpenlyEulerian (X : Set (Fin n → D)) : Prop :=
  hat G X = univ.pi (loc G X) ∧ ∀ i, IsOpen (loc G X i)

/-- Haar measure on `D^^n` (Borel sigma-algebra) with total mass 1. -/
noncomputable def haar [∀ i, IsTopologicalRing (G i)] [∀ i, CompactSpace (G i)]
    (S : Set (Hat G n)) : ℝ≥0∞ :=
  letI : MeasurableSpace (Hat G n) := borel _
  haveI : BorelSpace (Hat G n) := ⟨rfl⟩
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Hat G n)) S

/-- `c + b D^n`. -/
def coset (c : Fin n → D) (b : Ideal D) : Set (Fin n → D) := {x | ∀ m, x m - c m ∈ b}

/-- Theorem 1(a) for the ring `D` with completions `G`, in dimension `n`. -/
def Theorem1a (D : Type*) [CommRing D] [∀ i, Algebra D (G i)]
    [∀ i, IsTopologicalRing (G i)] [∀ i, CompactSpace (G i)] (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℕ → Set (Fin n → D),
    (∀ j c (b : Ideal D), b ≠ ⊥ → ¬ coset c b ⊆ E j) →
    ∃ X : Set (Fin n → D), IsClosedIn G X ∧ OpenlyEulerian G X ∧
      ENNReal.ofReal (1 - ε) ≤ haar G (hat G X) ∧
      ∃ (J : Set ℕ) (k : ℕ → Fin n → D), X = k '' J ∧ ∀ j ∈ J, k j ∉ E j

end General

/-! ## The integers -/

instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- The local rings `Z_p`. -/
abbrev Zp (p : Nat.Primes) := ℤ_[p]

/-- `X ∩ rB` for `X ⊆ Z^n`, `B ⊆ R^n`. -/
def inBox {n : ℕ} (X : Set (Fin n → ℤ)) (B : Set (Fin n → ℝ)) (r : ℚ) : Set (Fin n → ℤ) :=
  {x ∈ X | ∃ b ∈ B, ∀ m, (x m : ℝ) = r * b m}

/-- `|r| → ∞` for rational `r`. -/
def rInf : Filter ℚ := comap (fun r => |r|) atTop

/-- (B1): `|Z^n ∩ rB| = (c + o(1)) |r|^n` with `c > 0`. -/
def B1 {n : ℕ} (B : Set (Fin n → ℝ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r : ℚ => ((inBox univ B r).ncard : ℝ) / |(r : ℝ)| ^ n) rInf (𝓝 c)

/-- `X` has asymptotic density `d` with respect to `B`. -/
def HasDensity {n : ℕ} (X : Set (Fin n → ℤ)) (B : Set (Fin n → ℝ)) (d : ℝ) : Prop :=
  Tendsto (fun r : ℚ => ((inBox X B r).ncard : ℝ) / (inBox univ B r).ncard) rInf (𝓝 d)

/-- Theorem 1(b) for `D = Z`. The same `X` works for every bounded `B`. -/
def Theorem1bZ (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : Set (Fin n → ℤ),
    IsClosedIn Zp X ∧ OpenlyEulerian Zp X ∧ ENNReal.ofReal (1 - ε) ≤ haar Zp (hat Zp X) ∧
    ∀ B : Set (Fin n → ℝ), Bornology.IsBounded B →
      (∃ C : ℝ, ∀ r : ℚ, 1 ≤ |r| → (inBox X B r).Finite ∧
        ((inBox X B r).ncard : ℝ) ≤ C * (1 + Real.log |(r : ℝ)|)) ∧
      (B1 B → HasDensity X B 0)

/-- `X ⊆ Z` as a subset of `Z^1`. -/
def one (X : Set ℤ) : Set (Fin 1 → ℤ) := {x | x 0 ∈ X}

/-- Upper asymptotic density in `Z`, counting in `[-T, T]`. -/
noncomputable def upperDensity (Y : Set ℤ) : ℝ :=
  limsup (fun T : ℕ => ((Y ∩ Icc (-(T : ℤ)) T).ncard : ℝ) / (2 * T + 1)) atTop

/-- Theorem 2. -/
def Theorem2 : Prop :=
  ∀ (A : Set ℤ) (ε : ℝ), 0 < ε → ε < 1 → ∃ X : Set ℤ,
    IsClosedIn Zp (one X) ∧ OpenlyEulerian Zp (one X) ∧
    ENNReal.ofReal (1 - ε) ≤ haar Zp (hat Zp (one X)) ∧
    upperDensity (symmDiff X A) ≤ ε

/-! ## Sanity checks -/

example : haar Zp (univ : Set (Hat Zp 2)) = 1 := by
  let _ : MeasurableSpace (Hat Zp 2) := borel _
  have : BorelSpace (Hat Zp 2) := ⟨rfl⟩
  exact Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Hat Zp 2)))

example : (![5, 7] : Fin 2 → ℤ) ∈ coset ![1, 1] (Ideal.span {2}) := by
  intro m; fin_cases m <;> simp [Ideal.mem_span_singleton]

example : (![5, 6] : Fin 2 → ℤ) ∉ coset ![1, 1] (Ideal.span {2}) := by
  intro h; have := h 1; simp [Ideal.mem_span_singleton] at this

/-- One point is closed in `Z`. -/
example : IsClosedIn Zp ({0} : Set (Fin 1 → ℤ)) := by
  ext x
  simp only [hat, image_singleton, closure_singleton, mem_preimage, mem_singleton_iff]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  ext m
  have := congrFun (congrFun h ⟨2, Nat.prime_two⟩) m
  simpa [emb] using this

/-- The full lattice in `[-1,1]`, scaled by 1, has the three points `-1, 0, 1`. -/
example : inBox (univ : Set (Fin 1 → ℤ)) {b | |b 0| ≤ 1} 1 = {![-1], ![0], ![1]} := by
  ext x
  simp only [inBox, mem_ofPred_eq, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    have h0 := h 0
    simp only [Rat.cast_one, one_mul] at h0
    rw [← h0] at hb
    have : |x 0| ≤ 1 := by exact_mod_cast hb
    have h3 : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 := by rw [abs_le] at this; omega
    rcases h3 with h | h | h
    · left; ext i; fin_cases i; simpa using h
    · right; left; ext i; fin_cases i; simpa using h
    · right; right; ext i; fin_cases i; simpa using h
  · intro h
    refine ⟨fun m => x m, ?_, by simp⟩
    rcases h with h | h | h <;> simp [h]

end DENSQ2
