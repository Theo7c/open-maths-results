import BERGQ16.WWords

/-! # One new level: arguments, outputs and their components
`V = (ℕ × List Bool × X × K) →₀ M`: a copy of `M` for each level `n`, word `q`, letter `b` of `B` and index. -/
namespace BERGQ16.W
open Finsupp
open scoped Classical
universe u
variable {k M B X K J Λ : Type u} [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B]

/-- Exchange the two kinds of full word. -/
def sw : List Bool → List Bool
  | a :: b :: r => a :: (!b) :: r
  | r => r

@[simp] theorem sw_sw (u : List Bool) : sw (sw u) = u := by
  rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [sw]
@[simp] theorem sw_length (u : List Bool) : (sw u).length = u.length := by
  rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [sw]

/-- The code with a first letter telling the two kinds apart. -/
def code2 (code : Λ → List Bool) (x : Λ × Bool) : List Bool := x.2 :: code x.1

/-- Full words of kind `i`. -/
def IsL (code : Λ → List Bool) (i : Bool) (u : List Bool) : Prop := ∃ y a, u = leaf (code2 code) (y, i) a

theorem sw_leaf (code : Λ → List Bool) (y : Λ) (i : Bool) (a : ℕ) :
    sw (leaf (code2 code) (y, i) a) = leaf (code2 code) (y, !i) a := by simp [leaf, rest, code2, sw]

theorem isL_sw (code : Λ → List Bool) (i : Bool) (u : List Bool) : IsL code i (sw u) ↔ IsL code (!i) u := by
  constructor
  · rintro ⟨y, a, h⟩
    exact ⟨y, a, by rw [← sw_sw u, h, sw_leaf]⟩
  · rintro ⟨y, a, rfl⟩
    exact ⟨y, a, by rw [sw_leaf, Bool.not_not]⟩

theorem isL_excl (code : Λ → List Bool) (u : List Bool) (h : IsL code true u) : ¬ IsL code false u := by
  rintro ⟨z, b, h'⟩
  obtain ⟨y, a, rfl⟩ := h
  simp [leaf, rest, code2] at h'

variable (M X K) in
/-- The big space. -/
abbrev Big := (ℕ × List Bool × X × K) →₀ M

/-- An operator of `M` acting on every copy. -/
noncomputable def LL (f : Module.End k M) : Module.End k (Big M X K) := Finsupp.mapRange.linearMap f
@[simp] theorem LL_apply (f : Module.End k M) (v : Big M X K) (i) : LL f v i = f (v i) := by simp [LL]
@[simp] theorem LL_single (f : Module.End k M) (i) (m : M) :
    LL f (single i m : Big M X K) = single i (f m) := by simp [LL]

/-- Data of one step: the operators `s, t`, the vector `m₀`, the new level `n`, the basis `c` of a complement,
and free parameters `T` in the outputs at full words. -/
structure Lay (k M B X K J Λ : Type u) [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B] where
  bB : Module.Basis (Option X) k B
  x₀ : X
  s : Module.End k M
  t : Module.End k M
  m₀ : M
  code : Λ → List Bool
  n : ℕ
  ι : J → K
  c : J → Big M X K
  T : List Bool → X → J → Big M X K

namespace Lay
variable (L : Lay k M B X K J Λ)

/-- The letters. -/
def lt (a : Bool) : Module.End k M := if a then L.t else L.s

noncomputable def arg : List Bool → J → Big M X K
  | [], j => L.c j
  | a :: q, j => single (L.n, q, L.x₀, L.ι j) (L.lt a L.m₀)

noncomputable def node (u : List Bool) (b : X) (j : J) : Big M X K := single (L.n, u, b, L.ι j) L.m₀

noncomputable def out (u : List Bool) (b : X) (j : J) : Big M X K :=
  if IsL L.code false u then L.T u b j - single (L.n, sw u, b, L.ι j) (L.t L.m₀) else L.node u b j

/-- The free `B`-module on the arguments. -/
abbrev Src (_ : Lay k M B X K J Λ) := (List Bool × J) →₀ B

noncomputable def Φ : L.Src →ₗ[k] Big M X K :=
  Finsupp.lsum k fun w => L.bB.constr k fun o => o.elim (L.arg w.1 w.2) fun b => L.out w.1 b w.2

theorem Φ_none (u : List Bool) (j : J) : L.Φ (single (u, j) (L.bB none)) = L.arg u j := by simp [Φ]
theorem Φ_some (u : List Bool) (j : J) (b : X) : L.Φ (single (u, j) (L.bB (some b))) = L.out u b j := by
  simp [Φ]

/-- The part of `Φ` coming from the parameters `T`. -/
noncomputable def Tp : L.Src →ₗ[k] Big M X K :=
  Finsupp.lsum k fun w => L.bB.constr k fun o => o.elim 0 fun b =>
    if IsL L.code false w.1 then L.T w.1 b w.2 else 0

theorem Tp_none (u : List Bool) (j : J) : L.Tp (single (u, j) (L.bB none)) = 0 := by simp [Tp]
theorem Tp_some (u : List Bool) (j : J) (b : X) : L.Tp (single (u, j) (L.bB (some b))) =
    if IsL L.code false u then L.T u b j else 0 := by simp [Tp]

/-- Coordinates in the source. -/
noncomputable def co (u : List Bool) (j : J) (o : Option X) : L.Src →ₗ[k] k :=
  L.bB.coord o ∘ₗ Finsupp.lapply (u, j)
theorem co_apply (u : List Bool) (j : J) (o : Option X) (φ : L.Src) :
    L.co u j o φ = L.bB.repr (φ (u, j)) o := rfl
theorem co_single (u u' : List Bool) (j j' : J) (o o' : Option X) :
    L.co u j o (single (u', j') (L.bB o')) = if u = u' ∧ j = j' ∧ o = o' then 1 else 0 := by
  rw [co_apply, Finsupp.single_apply]
  by_cases h : u = u' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    simp [Finsupp.single_apply, eq_comm]
  · rw [ite_eq_right (by rw [Prod.mk.injEq]; tauto), ite_eq_right (by tauto)]; simp

theorem ext_src {N : Type*} [AddCommGroup N] [Module k N] {f g : L.Src →ₗ[k] N}
    (h : ∀ u j o, f (single (u, j) (L.bB o)) = g (single (u, j) (L.bB o))) : f = g := by
  refine Finsupp.lhom_ext' fun w => L.bB.ext fun o => ?_
  exact h w.1 w.2 o

variable (hι : Function.Injective L.ι) (hc : ∀ j i, i.1 = L.n → L.c j i = 0)
include hι hc

/-- The components at the new level. -/
theorem comp (q : List Bool) (b : X) (j : J) (φ : L.Src) : L.Φ φ (L.n, q, b, L.ι j) =
    (if IsL L.code false q then 0 else L.co q j (some b) φ • L.m₀) +
    (if b = L.x₀ then L.co (false :: q) j none φ • L.s L.m₀ + L.co (true :: q) j none φ • L.t L.m₀ else 0) -
    (if IsL L.code true q then L.co (sw q) j (some b) φ • L.t L.m₀ else 0) + L.Tp φ (L.n, q, b, L.ι j) := by
  let R : L.Src →ₗ[k] M :=
    (if IsL L.code false q then 0 else (L.co q j (some b)).smulRight L.m₀) +
    (if b = L.x₀ then (L.co (false :: q) j none).smulRight (L.s L.m₀) +
      (L.co (true :: q) j none).smulRight (L.t L.m₀) else 0) -
    (if IsL L.code true q then (L.co (sw q) j (some b)).smulRight (L.t L.m₀) else 0) +
    Finsupp.lapply (L.n, q, b, L.ι j) ∘ₗ L.Tp
  have key : Finsupp.lapply (L.n, q, b, L.ι j) ∘ₗ L.Φ = R := by
    refine L.ext_src fun u j' o => ?_
    rcases o with _ | b'
    · simp only [LinearMap.comp_apply, Φ_none, R, LinearMap.add_apply, LinearMap.sub_apply, Tp_none, map_zero,
        add_zero]
      rcases u with _ | ⟨a, u⟩
      · have : L.c j' (L.n, q, b, L.ι j) = 0 := hc _ _ rfl
        split_ifs <;> simp [arg, co_single, this]
      · by_cases h : u = q ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := h
          cases a <;> split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
            simp_all [arg, co_single, lt, eq_comm]
        · have h' : ¬ ((L.n, u, L.x₀, L.ι j') = (L.n, q, b, L.ι j)) := by
            simp only [Prod.mk.injEq, hι.eq_iff]; tauto
          have h1 : ∀ a', ¬ (a' :: q = a :: u ∧ j = j' ∧ (none : Option X) = none) := by
            simp only [List.cons.injEq]; tauto
          simp only [arg, Finsupp.lapply_apply, Finsupp.single_apply, ite_eq_right h']
          split_ifs <;> simp [co_single] <;> grind
    · simp only [LinearMap.comp_apply, Φ_some, R, LinearMap.add_apply, LinearMap.sub_apply, Tp_some, out]
      have e : ∀ u', ((L.n, u', b', L.ι j') = (L.n, q, b, L.ι j)) ↔ (q = u' ∧ j = j' ∧ b = b') := by
        intro u'; simp only [Prod.mk.injEq, hι.eq_iff]
        constructor
        · rintro ⟨-, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨trivial, rfl, rfl, rfl⟩
      have e2 : (if b = L.x₀ then (L.co (false :: q) j none).smulRight (L.s L.m₀) +
          (L.co (true :: q) j none).smulRight (L.t L.m₀) else 0) (single (u, j') (L.bB (some b'))) = 0 := by
        split_ifs <;> simp [co_single]
      rw [e2, add_zero]
      by_cases hu : IsL L.code false u
      · rw [ite_eq_left hu, ite_eq_left hu]
        have hz : (if IsL L.code false q then 0 else (L.co q j (some b)).smulRight L.m₀)
            (single (u, j') (L.bB (some b'))) = 0 := by
          split_ifs with h
          · rfl
          · have : ¬ (q = u ∧ j = j' ∧ some b = some b') := by rintro ⟨rfl, -⟩; exact h hu
            simp only [LinearMap.smulRight_apply, co_single, ite_eq_right this, zero_smul]
        rw [hz, map_sub, zero_sub, sub_eq_neg_add]
        congr 2
        rw [Finsupp.lapply_apply, Finsupp.single_apply]
        by_cases h : q = sw u ∧ j = j' ∧ b = b'
        · rw [ite_eq_left ((e _).2 h)]
          have : IsL L.code true q := by rw [h.1, isL_sw]; exact hu
          rw [ite_eq_left this]
          simp [co_single, h.1, h.2.1, h.2.2]
        · rw [ite_eq_right (fun h' => h ((e _).1 h'))]
          split_ifs
          · have : ¬ (sw q = u ∧ j = j' ∧ some b = some b') := by
              rintro ⟨rfl, h2, h3⟩; exact h ⟨(sw_sw q).symm, h2, Option.some_inj.1 h3⟩
            simp only [LinearMap.smulRight_apply, co_single, ite_eq_right this, zero_smul]
          · rfl
      · rw [ite_eq_right hu, ite_eq_right hu, map_zero, add_zero]
        have hz : (if IsL L.code true q then (L.co (sw q) j (some b)).smulRight (L.t L.m₀) else 0)
            (single (u, j') (L.bB (some b'))) = 0 := by
          split_ifs with h
          · have : ¬ (sw q = u ∧ j = j' ∧ some b = some b') := by
              rintro ⟨rfl, -⟩; exact hu ((isL_sw _ _ _).2 h)
            simp only [LinearMap.smulRight_apply, co_single, ite_eq_right this, zero_smul]
          · rfl
        rw [hz, sub_zero, node, Finsupp.lapply_apply, Finsupp.single_apply]
        by_cases h : q = u ∧ j = j' ∧ b = b'
        · rw [ite_eq_left ((e _).2 h), ite_eq_right (by rw [h.1]; exact hu)]
          simp [co_single, h.1, h.2.1, h.2.2]
        · rw [ite_eq_right (fun h' => h ((e _).1 h'))]
          split_ifs
          · rfl
          · have : ¬ (q = u ∧ j = j' ∧ some b = some b') := by simpa using h
            simp only [LinearMap.smulRight_apply, co_single, ite_eq_right this, zero_smul]
  have := LinearMap.congr_fun key φ
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply] at this
  rw [this]
  simp only [R, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lapply_apply]
  split_ifs <;> simp

end Lay
end BERGQ16.W
