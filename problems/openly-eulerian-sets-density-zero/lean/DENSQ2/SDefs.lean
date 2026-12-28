import DENSQ2.Dedekind
import DENSQ2.SRing

/-! # Statement of Theorem 1(b) for S-integers of a number field -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain NumberField
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- `F_S = prod_{v ∈ S} F_v`, archimedean places included. -/
abbrev FS := (∀ w : InfinitePlace K, w.Completion) × (∀ v : S, v.1.adicCompletion K)

/-- The diagonal map `F → F_S`. -/
noncomputable def toFS (x : K) : FS K S :=
  (fun w => algebraMap K w.Completion x, fun v => algebraMap K (v.1.adicCompletion K) x)

/-- Normalised absolute value at the places in `S`: squared modulus at complex places. -/
noncomputable def pabs : InfinitePlace K ⊕ S → K → ℝ
  | .inl w, x => w x ^ w.mult
  | .inr v, x => HeightOneSpectrum.adicAbv K v.1 x

/-- `N(r) = prod_{v ∈ S} |r|_v`. -/
noncomputable def NS (r : K) : ℝ := ∏ v, pabs K S v r

/-- `min_v |r|_v → ∞`. -/
noncomputable def rInfS : Filter K := ⨅ v, comap (pabs K S v) atTop

variable {K S} {n : ℕ}

/-- `X ∩ rB`. -/
def inBoxS (X : Set (Fin n → OS K S)) (B : Set (Fin n → FS K S)) (r : K) :
    Set (Fin n → OS K S) :=
  {x ∈ X | ∃ b ∈ B, ∀ m, toFS K S (x m) = toFS K S r * b m}

/-- (B1). -/
def B1S (B : Set (Fin n → FS K S)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r : K => ((inBoxS univ B r).ncard : ℝ) / NS K S r ^ n) (rInfS K S) (𝓝 c)

/-- Asymptotic density `d` with respect to `B`. -/
def HasDensityS (X : Set (Fin n → OS K S)) (B : Set (Fin n → FS K S)) (d : ℝ) : Prop :=
  Tendsto (fun r : K => ((inBoxS X B r).ncard : ℝ) / (inBoxS univ B r).ncard) (rInfS K S) (𝓝 d)

variable (K S) (n)

/-- Theorem 1(b) for the ring of `S`-integers of the number field `K`. That this ring satisfies
the assumptions of Theorem 1(a) is proved in `SRing`. -/
def Theorem1bS : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : Set (Fin n → OS K S),
    IsClosedIn (Dp (OS K S) K) X ∧ OpenlyEulerian (Dp (OS K S) K) X ∧
    ENNReal.ofReal (1 - ε) ≤ haar (Dp (OS K S) K) (hat (Dp (OS K S) K) X) ∧
    ∀ B : Set (Fin n → FS K S), Bornology.IsBounded B →
      (∃ C : ℝ, ∀ r : K, 1 ≤ NS K S r → (inBoxS X B r).Finite ∧
        ((inBoxS X B r).ncard : ℝ) ≤ C * (1 + Real.log (NS K S r))) ∧
      (B1S B → HasDensityS X B 0)

end DENSQ2
