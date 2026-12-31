import DENSQ2.Dedekind

/-! # Statement of Theorem 1(b) for S-integers of a global function field

`F` is a finite extension of `k(X)`, with `k` a finite field (Mathlib's `FunctionField k F`).
There are no archimedean places, so `S` is any finite nonempty set of places. -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain
open scoped ENNReal RatFunc

/-- A place of the field `F`: a discrete valuation ring with fraction field `F` and finite residue
field. In a global function field these are all the valuation rings other than `F` itself, see
`place_of_ne_top`. -/
@[ext] structure Place (F : Type*) [Field F] where
  /-- The valuation ring `{x : |x|_v ≤ 1}`. -/
  ring : ValuationSubring F
  dvr : IsDiscreteValuationRing ring
  finite_residue : Finite (IsLocalRing.ResidueField ring)

variable {F : Type*} [Field F]

instance (v : Place F) : IsDiscreteValuationRing v.ring := v.dvr
instance (v : Place F) : Finite (IsLocalRing.ResidueField v.ring) := v.finite_residue

/-- The number of elements of the residue field. -/
noncomputable def Place.q (v : Place F) : ℕ := Nat.card (IsLocalRing.ResidueField v.ring)

lemma Place.one_lt_q (v : Place F) : (1 : NNReal) < (v.q : NNReal) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card (IsLocalRing.ResidueField v.ring))

/-- The normalised absolute value `|x|_v = q_v ^ (-ord_v x)`. -/
noncomputable def Place.abv (v : Place F) : AbsoluteValue F ℝ :=
  (IsDiscreteValuationRing.maximalIdeal v.ring).adicAbv v.one_lt_q

variable (S : Finset (Place F))

/-- The ring of `S`-integers: `|x|_v ≤ 1` at every place outside `S`. -/
def OF : Subring F where
  carrier := {x | ∀ v : Place F, v ∉ S → x ∈ v.ring}
  zero_mem' := fun v _ => v.ring.zero_mem
  one_mem' := fun v _ => v.ring.one_mem
  add_mem' := fun ha hb v hv => v.ring.add_mem _ _ (ha v hv) (hb v hv)
  mul_mem' := fun ha hb v hv => v.ring.mul_mem _ _ (ha v hv) (hb v hv)
  neg_mem' := fun ha v hv => v.ring.neg_mem _ (ha v hv)

/-- `F_S = prod_{v ∈ S} F_v`, with the completions `F_v` normed by `|·|_v`. -/
abbrev FSF := ∀ v : S, (v : Place F).abv.Completion

/-- The diagonal map `F → F_S`. -/
noncomputable def toFSF (x : F) : FSF S := fun v => algebraMap (WithAbs (v : Place F).abv) _ (WithAbs.toAbs _ x)

/-- `N(r) = prod_{v ∈ S} |r|_v`. -/
noncomputable def NF (r : F) : ℝ := ∏ v : S, (v : Place F).abv r

/-- `min_v |r|_v → ∞`. -/
noncomputable def rInfF : Filter F := ⨅ v : S, comap (v : Place F).abv atTop

variable {S} {n : ℕ}

/-- `X ∩ rB`. -/
def inBoxF (X : Set (Fin n → OF S)) (B : Set (Fin n → FSF S)) (r : F) : Set (Fin n → OF S) :=
  {x ∈ X | ∃ b ∈ B, ∀ m, toFSF S (x m) = toFSF S r * b m}

/-- (B1). -/
def B1F (B : Set (Fin n → FSF S)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r : F => ((inBoxF univ B r).ncard : ℝ) / NF S r ^ n) (rInfF S) (𝓝 c)

/-- Asymptotic density `d` with respect to `B`. -/
def HasDensityF (X : Set (Fin n → OF S)) (B : Set (Fin n → FSF S)) (d : ℝ) : Prop :=
  Tendsto (fun r : F => ((inBoxF X B r).ncard : ℝ) / (inBoxF univ B r).ncard) (rInfF S) (𝓝 d)

variable (S) (n)

/-- Theorem 1(b) for the ring of `S`-integers of `F`. The ring hypotheses are proved for
global function fields and nonempty `S` in `FRing`. -/
def Theorem1bF [IsDedekindDomain (OF S)] [IsFractionRing (OF S) F]
    [Ring.HasFiniteQuotients (OF S)] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : Set (Fin n → OF S),
    IsClosedIn (Dp (OF S) F) X ∧ OpenlyEulerian (Dp (OF S) F) X ∧
    ENNReal.ofReal (1 - ε) ≤ haar (Dp (OF S) F) (hat (Dp (OF S) F) X) ∧
    ∀ B : Set (Fin n → FSF S), Bornology.IsBounded B →
      (∃ C : ℝ, ∀ r : F, 1 ≤ NF S r → (inBoxF X B r).Finite ∧
        ((inBoxF X B r).ncard : ℝ) ≤ C * (1 + Real.log (NF S r))) ∧
      (B1F B → HasDensityF X B 0)

end DENSQ2
