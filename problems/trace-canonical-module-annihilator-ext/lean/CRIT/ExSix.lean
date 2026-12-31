import CRIT.Layers

/-! Example E6: a six-dimensional normal domain where part (1) fails. -/

open IsLocalRing Pointwise RingTheory.Sequence MvPowerSeries

universe u

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TRACE216

/-- exponent vector in seven variables `s, t, y₁, y₂, y₃, y₄, u` -/
noncomputable def x7 (a b c d e f g : ℕ) : Ex 7 := Finsupp.equivFunOnFinite.symm ![a, b, c, d, e, f, g]
@[simp] lemma x7_0 (a b c d e f g : ℕ) : x7 a b c d e f g 0 = a := rfl
@[simp] lemma x7_1 (a b c d e f g : ℕ) : x7 a b c d e f g 1 = b := rfl
@[simp] lemma x7_2 (a b c d e f g : ℕ) : x7 a b c d e f g 2 = c := rfl
@[simp] lemma x7_3 (a b c d e f g : ℕ) : x7 a b c d e f g 3 = d := rfl
@[simp] lemma x7_4 (a b c d e f g : ℕ) : x7 a b c d e f g 4 = e := rfl
@[simp] lemma x7_5 (a b c d e f g : ℕ) : x7 a b c d e f g 5 = f := rfl
@[simp] lemma x7_6 (a b c d e f g : ℕ) : x7 a b c d e f g 6 = g := rfl
lemma fa7 {P : Fin 7 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i => by fin_cases i <;> assumption⟩
lemma ext7 {e f : Ex 7} : e = f ↔ e 0 = f 0 ∧ e 1 = f 1 ∧ e 2 = f 2 ∧ e 3 = f 3 ∧ e 4 = f 4 ∧
    e 5 = f 5 ∧ e 6 = f 6 := by
  rw [DFunLike.ext_iff, fa7]
lemma le7 {e f : Ex 7} : e ≤ f ↔ e 0 ≤ f 0 ∧ e 1 ≤ f 1 ∧ e 2 ≤ f 2 ∧ e 3 ≤ f 3 ∧ e 4 ≤ f 4 ∧
    e 5 ≤ f 5 ∧ e 6 ≤ f 6 := by
  rw [Finsupp.le_def, fa7]

namespace E6

/-- monomials of weight 0, where `s, t` have weight 1 and the `yᵢ` have weight -1 -/
def S : AddSubmonoid (Ex 7) where
  carrier := {e | e 0 + e 1 = e 2 + e 3 + e 4 + e 5}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega

/-- monomials of weight 2 -/
def A : Set (Ex 7) := {e | e 0 + e 1 = e 2 + e 3 + e 4 + e 5 + 2}

lemma mS {e : Ex 7} : e ∈ S ↔ e 0 + e 1 = e 2 + e 3 + e 4 + e 5 := Iff.rfl
lemma mS' {e : Ex 7} : e ∈ (S : Set (Ex 7)) ↔ e 0 + e 1 = e 2 + e 3 + e 4 + e 5 := Iff.rfl
lemma mA {e : Ex 7} : e ∈ A ↔ e 0 + e 1 = e 2 + e 3 + e 4 + e 5 + 2 := Iff.rfl

lemma hA : Stab S A := by
  intro s hs a ha
  simp only [mS, mA, Finsupp.add_apply] at *; omega
lemma gS : ∀ s ∈ S, ∀ e, e + s ∈ S → e ∈ S := by
  intro s hs e he
  simp only [mS, Finsupp.add_apply] at *; omega

variable (k : Type u) [Field k]

/-- the completion of `k[X_{2×4}]/I₂[u]` at the origin, as the ring of weight-0 series -/
abbrev R : Type u := RS k S
/-- its canonical module: the series of weight 2 -/
abbrev W : Type u := VA k hA

instance noethW : IsNoetherian (R k) (W k) := noeth_graded hA fun a ha e => by
  simp only [mS, mA, Finsupp.add_apply] at *; omega
instance noethS : IsNoetherian (R k) (VA k (stab_self S)) := noeth_graded _ fun a ha e => by
  simp only [mS', mS, Finsupp.add_apply] at *; omega
instance : IsNoetherianRing (R k) := noeth_ring_of
instance : Module.Finite (R k) (W k) := inferInstance
instance normal : IsIntegrallyClosed (R k) := normal_RS gS

/-! ### the parameters -/
noncomputable def sy1 : Ex 7 := x7 1 0 1 0 0 0 0
noncomputable def sy2 : Ex 7 := x7 1 0 0 1 0 0 0
noncomputable def sy3 : Ex 7 := x7 1 0 0 0 1 0 0
noncomputable def sy4 : Ex 7 := x7 1 0 0 0 0 1 0
noncomputable def ty1 : Ex 7 := x7 0 1 1 0 0 0 0
noncomputable def ty2 : Ex 7 := x7 0 1 0 1 0 0 0
noncomputable def ty3 : Ex 7 := x7 0 1 0 0 1 0 0
noncomputable def ty4 : Ex 7 := x7 0 1 0 0 0 1 0
noncomputable def uu : Ex 7 := x7 0 0 0 0 0 0 1

/-- `t y₄, s y₄ + t y₃, s y₃ + t y₂, s y₂ + t y₁, s y₁, u` -/
noncomputable def θ : List (R k) :=
  [mon k S ty4, mon k S sy4 + mon k S ty3, mon k S sy3 + mon k S ty2, mon k S sy2 + mon k S ty1,
    mon k S sy1, mon k S uu]

/-- the last four parameters -/
noncomputable def c3 : PS k 7 := monomial sy4 1 + monomial ty3 1
noncomputable def c2 : PS k 7 := monomial sy3 1 + monomial ty2 1
noncomputable def c1 : PS k 7 := monomial sy2 1 + monomial ty1 1

lemma θ_val : (θ k).map Subtype.val = [monomial ty4 1, c3 k, c2 k, c1 k, monomial sy1 1, monomial uu 1] := by
  simp only [θ, List.map_cons, List.map_nil, c3, c2, c1]
  rw [← mon_coe (k := k) (S := S) (m := ty4) rfl, ← mon_coe (k := k) (S := S) (m := sy4) rfl,
    ← mon_coe (k := k) (S := S) (m := ty3) rfl, ← mon_coe (k := k) (S := S) (m := sy3) rfl,
    ← mon_coe (k := k) (S := S) (m := ty2) rfl, ← mon_coe (k := k) (S := S) (m := sy2) rfl,
    ← mon_coe (k := k) (S := S) (m := ty1) rfl, ← mon_coe (k := k) (S := S) (m := sy1) rfl,
    ← mon_coe (k := k) (S := S) (m := uu) rfl]
  rfl

section steps
variable {k} {X B F : Set (Ex 7)} {rs : List (PS k 7)}

lemma step1 (B' : Set (Ex 7)) (v : Ex 7) (hv : ∀ a ∈ X, v + a ∈ B → a ∈ B)
    (hB : ∀ e, e ∈ B' ↔ e ∈ B ∨ (v ≤ e ∧ e - v ∈ X)) (h : Good X B' rs F) :
    Good X B (monomial v 1 :: rs) F := by
  have hB : B' = adj X B v := Set.ext hB
  subst hB
  have := Good.cons (rs := rs) (F := F) v (0 : PS k 7) (fun e he => absurd (map_zero _) he) hv h
  rwa [add_zero] at this

lemma step2 (B' : Set (Ex 7)) (v w : Ex 7) (hw : ∀ a ∈ X, w + a ∈ B) (hv : ∀ a ∈ X, v + a ∈ B → a ∈ B)
    (hB : ∀ e, e ∈ B' ↔ e ∈ B ∨ (v ≤ e ∧ e - v ∈ X)) (h : Good X B' rs F) :
    Good X B ((monomial v 1 + monomial w 1) :: rs) F := by
  classical
  have hB : B' = adj X B v := Set.ext hB
  subst hB
  refine Good.cons v _ (fun e he a ha => ?_) hv h
  rw [coeff_monomial] at he
  split_ifs at he with h1
  · rw [h1]; exact hw a ha
  · exact absurd rfl he

lemma step2' (B' : Set (Ex 7)) (v w : Ex 7) (hw : ∀ a ∈ X, w + a ∈ B) (hv : ∀ a ∈ X, v + a ∈ B → a ∈ B)
    (hB : ∀ e, e ∈ B' ↔ e ∈ B ∨ (v ≤ e ∧ e - v ∈ X)) (h : Good X B' rs F) :
    Good X B ((monomial w 1 + monomial v 1) :: rs) F := by
  rw [add_comm]; exact step2 B' v w hw hv hB h
end steps

lemma hS3 : ∀ r ∈ [c3 k, c2 k, c1 k, monomial sy1 1, monomial uu 1], ∀ e, coeff e r ≠ 0 → e ∈ S := by
  intro r hr
  have h := θ_val k
  have : r ∈ (θ k).map Subtype.val := by rw [h]; exact List.mem_cons_of_mem _ hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 this
  exact x.2
lemma hS2 : ∀ r ∈ [c2 k, c1 k, monomial sy1 1, monomial uu 1], ∀ e, coeff e r ≠ 0 → e ∈ S :=
  fun r hr => hS3 k r (List.mem_cons_of_mem _ hr)
lemma hS1 : ∀ r ∈ [c1 k, monomial sy1 1, monomial uu 1], ∀ e, coeff e r ≠ 0 → e ∈ S :=
  fun r hr => hS2 k r (List.mem_cons_of_mem _ hr)

/-! ### layers of the two modules, given by exponent sets -/
noncomputable def ss : Ex 7 := x7 2 0 0 0 0 0 0
noncomputable def st : Ex 7 := x7 1 1 0 0 0 0 0
noncomputable def tt : Ex 7 := x7 0 2 0 0 0 0 0
noncomputable def top : Ex 7 := x7 1 2 0 1 0 0 0

def C1 : Set (Ex 7) := {e | e ∈ S ∧ (1 ≤ e 5)}
def B1 : Set (Ex 7) := {e | e ∈ S ∧ (1 ≤ e 1 ∧ 1 ≤ e 5)}
def C2 : Set (Ex 7) := {e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4)}
def B2 : Set (Ex 7) := {e | e ∈ S ∧ (1 ≤ e 5 ∨ (1 ≤ e 1 ∧ 1 ≤ e 4))}
def C3 : Set (Ex 7) := {e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3)}
def B3 : Set (Ex 7) := {e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ (1 ≤ e 1 ∧ 1 ≤ e 3))}
def E1 : Set (Ex 7) := {e | e ∈ A ∧ (1 ≤ e 1)}
def D1 : Set (Ex 7) := {e | e ∈ A ∧ (1 ≤ e 1 ∧ 1 ≤ e 5)}
def E2 : Set (Ex 7) := {e | e ∈ A ∧ (2 ≤ e 1 ∨ (1 ≤ e 1 ∧ 1 ≤ e 5))}
def D2 : Set (Ex 7) := {e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ 1 ≤ e 4))}
def E3 : Set (Ex 7) := {e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ 1 ≤ e 3)))}
def D3 : Set (Ex 7) := {e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ 1 ≤ e 4) ∨ (3 ≤ e 1 ∧ 1 ≤ e 3))}

macro "cmb" : tactic => `(tactic| (
  simp only [B1, B2, B3, C1, C2, C3, D1, D2, D3, E1, E2, E3, ss, st, tt, top, Set.mem_ofPred_eq, mS', mS, mA, le7, Finsupp.add_apply, Finsupp.tsub_apply, Set.mem_empty_iff_false, false_or,
    sy1, sy2, sy3, sy4, ty1, ty2, ty3, ty4, uu, ext7, x7_0, x7_1, x7_2, x7_3, x7_4, x7_5, x7_6,
    Set.mem_singleton_iff, Finsupp.coe_zero, Pi.zero_apply] at *
  omega))

lemma leafS1 : Good (k := k) C1 B1 [c3 k, c2 k, c1 k, monomial sy1 1, monomial uu 1] {sy4} := by
  refine step2 ({e | e ∈ S ∧ (1 ≤ e 5 ∧ (1 ≤ e 1 ∨ 2 ≤ e 5))}) sy4 ty3 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step2 ({e | e ∈ S ∧ (1 ≤ e 5 ∧ (1 ≤ e 1 ∨ 2 ≤ e 5 ∨ 1 ≤ e 4))}) sy3 ty2 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step2 ({e | e ∈ S ∧ (1 ≤ e 5 ∧ (1 ≤ e 1 ∨ 2 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3))}) sy2 ty1 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∧ (1 ≤ e 1 ∨ 2 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2))}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∧ (1 ≤ e 1 ∨ 2 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6))}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafS2 : Good (k := k) C2 B2 [c2 k, c1 k, monomial sy1 1, monomial uu 1] {sy3} := by
  refine step2 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ (1 ≤ e 4 ∧ (1 ≤ e 1 ∨ 2 ≤ e 4)))}) sy3 ty2 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step2 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ (1 ≤ e 4 ∧ (1 ≤ e 1 ∨ 2 ≤ e 4 ∨ 1 ≤ e 3)))}) sy2 ty1 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ (1 ≤ e 4 ∧ (1 ≤ e 1 ∨ 2 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2)))}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ (1 ≤ e 4 ∧ (1 ≤ e 1 ∨ 2 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)))}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafS3 : Good (k := k) C3 B3 [c1 k, monomial sy1 1, monomial uu 1] {sy2} := by
  refine step2 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ (1 ≤ e 3 ∧ (1 ≤ e 1 ∨ 2 ≤ e 3)))}) sy2 ty1 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ (1 ≤ e 3 ∧ (1 ≤ e 1 ∨ 2 ≤ e 3 ∨ 1 ≤ e 2)))}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ (1 ≤ e 3 ∧ (1 ≤ e 1 ∨ 2 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)))}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafS4 : Good (k := k) S C3 [c1 k, monomial sy1 1, monomial uu 1] {0} := by
  refine step2' ({e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ (1 ≤ e 1 ∧ 1 ≤ e 2))}) ty1 sy2 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2)}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ S ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafA1 : Good (k := k) A E1 [c3 k, c2 k, c1 k, monomial sy1 1, monomial uu 1] {ss} := by
  refine step2 ({e | e ∈ A ∧ (1 ≤ e 1 ∨ 1 ≤ e 5)}) sy4 ty3 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step2 ({e | e ∈ A ∧ (1 ≤ e 1 ∨ 1 ≤ e 5 ∨ 1 ≤ e 4)}) sy3 ty2 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step2 ({e | e ∈ A ∧ (1 ≤ e 1 ∨ 1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3)}) sy2 ty1 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ (1 ≤ e 1 ∨ 1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2)}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ (1 ≤ e 1 ∨ 1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafA2 : Good (k := k) E1 E2 [c2 k, c1 k, monomial sy1 1, monomial uu 1] {st} := by
  refine step2 ({e | e ∈ A ∧ (2 ≤ e 1 ∨ (1 ≤ e 1 ∧ (1 ≤ e 5 ∨ 1 ≤ e 4)))}) sy3 ty2 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step2 ({e | e ∈ A ∧ (2 ≤ e 1 ∨ (1 ≤ e 1 ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3)))}) sy2 ty1 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ (2 ≤ e 1 ∨ (1 ≤ e 1 ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2)))}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ (2 ≤ e 1 ∨ (1 ≤ e 1 ∧ (1 ≤ e 5 ∨ 1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)))}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafA3 : Good (k := k) E2 E3 [c1 k, monomial sy1 1, monomial uu 1] {tt} := by
  refine step2' ({e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ 1 ≤ e 3 ∨ (3 ≤ e 1 ∧ 1 ≤ e 2))))}) ty1 sy2 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2)))}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ 1 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)))}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma leafA4 : Good (k := k) E3 D3 [c1 k, monomial sy1 1, monomial uu 1] {top} := by
  refine step2 ({e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ (1 ≤ e 3 ∧ (3 ≤ e 1 ∨ 2 ≤ e 3)))))}) sy2 ty1 (fun a ha => by cmb) (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ (1 ≤ e 3 ∧ (3 ≤ e 1 ∨ 2 ≤ e 3 ∨ 1 ≤ e 2)))))}) sy1 (fun a ha h => by cmb) (fun e => by cmb) ?_
  refine step1 ({e | e ∈ A ∧ ((1 ≤ e 1 ∧ 1 ≤ e 5) ∨ (2 ≤ e 1 ∧ (1 ≤ e 4 ∨ (1 ≤ e 3 ∧ (3 ≤ e 1 ∨ 2 ≤ e 3 ∨ 1 ≤ e 2 ∨ 1 ≤ e 6)))))}) uu (fun a ha h => by cmb) (fun e => by cmb) ?_
  exact Good.nil fun e he => or_iff_not_imp_left.2 fun h => by cmb

lemma sC1 : Stab S C1 := fun x hx y hy => by cmb
lemma sB1 : Stab S B1 := fun x hx y hy => by cmb
lemma sC2 : Stab S C2 := fun x hx y hy => by cmb
lemma sB2 : Stab S B2 := fun x hx y hy => by cmb
lemma sC3 : Stab S C3 := fun x hx y hy => by cmb
lemma sB3 : Stab S B3 := fun x hx y hy => by cmb
lemma sE1 : Stab S E1 := fun x hx y hy => by cmb
lemma sD1 : Stab S D1 := fun x hx y hy => by cmb
lemma sE2 : Stab S E2 := fun x hx y hy => by cmb
lemma sD2 : Stab S D2 := fun x hx y hy => by cmb
lemma sE3 : Stab S E3 := fun x hx y hy => by cmb
lemma sD3 : Stab S D3 := fun x hx y hy => by cmb

theorem goodS : Good (k := k) S ∅ ((θ k).map Subtype.val) {e | e = 0 ∨ e = sy4 ∨ e = sy3 ∨ e = sy2} := by
  rw [θ_val]
  refine step1 B1 ty4 (fun a ha h => h.elim) (fun e => by cmb)
    (Good.split (S := S) C1 (hS3 k) (stab_self S) sC1 sB1 ?_ ?_
    (step2' B2 ty3 sy4 ?_ ?_ ?_ (Good.split (S := S) C2 (hS2 k) (stab_self S) sC2 sB2 ?_ ?_
      (step2' B3 ty2 sy3 ?_ ?_ ?_ (Good.split (S := S) C3 (hS1 k) (stab_self S) sC3 sB3 ?_ ?_
        (leafS4 k) (leafS3 k) (F := {e | e = 0 ∨ e = sy2}) ?_))
      (leafS2 k) (F := {e | e = 0 ∨ e = sy3 ∨ e = sy2}) ?_))
    (leafS1 k) ?_)
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha h; cmb
  · intro a; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha h; cmb
  · intro a; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro e; simp; try tauto
  · intro e; simp; try tauto
  · intro e; simp; try tauto

theorem goodA : Good (k := k) A ∅ ((θ k).map Subtype.val) {e | e = ss ∨ e = st ∨ e = tt ∨ e = top} := by
  rw [θ_val]
  refine step1 D1 ty4 (fun a ha h => h.elim) (fun e => by cmb)
    (Good.split (S := S) E1 (hS3 k) hA sE1 sD1 ?_ ?_ (leafA1 k)
    (step2' D2 ty3 sy4 ?_ ?_ ?_ (Good.split (S := S) E2 (hS2 k) sE1 sE2 sD2 ?_ ?_ (leafA2 k)
      (step2' D3 ty2 sy3 ?_ ?_ ?_ (Good.split (S := S) E3 (hS1 k) sE2 sE3 sD3 ?_ ?_
        (leafA3 k) (leafA4 k) (F := {e | e = tt ∨ e = top}) ?_)) (F := {e | e = st ∨ e = tt ∨ e = top}) ?_)) ?_)
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha h; cmb
  · intro a; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro a ha h; cmb
  · intro a; cmb
  · intro a ha; cmb
  · intro a ha; cmb
  · intro e; simp
  · intro e; simp
  · intro e; simp

end E6
end TRACE216
