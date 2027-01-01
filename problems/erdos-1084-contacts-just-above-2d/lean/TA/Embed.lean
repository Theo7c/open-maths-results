/- Section 8.2 of contact-theorem.md: a spacelike hyperplane of an explicit Lorentzian space is
Euclidean of the required dimension. -/
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open Finset

namespace TA

/-- A rank one modification of the norm. -/
lemma shrink {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : V) {l : ℝ}
    (hl : l * ‖n‖ ^ 2 ≤ 1) :
    ∃ φ : V → V, ∀ x y, ‖φ x - φ y‖ ^ 2 = ‖x - y‖ ^ 2 - l * (inner ℝ (x - y) n) ^ 2 := by
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = 1 - l * ‖n‖ ^ 2 :=
    ⟨√(1 - l * ‖n‖ ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have h1 : (1 + q) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = l / (1 + q) := ⟨_, rfl⟩
  have hk1 : k * (1 + q) = l := by rw [hk]; field_simp
  have hk2 : k * ‖n‖ ^ 2 = 1 - q := by
    have : (1 + q) * (k * ‖n‖ ^ 2) = (1 + q) * (1 - q) := by
      linear_combination ‖n‖ ^ 2 * hk1 + hq
    exact mul_left_cancel₀ h1 this
  refine ⟨fun x => x - (k * inner ℝ x n) • n, fun x y => ?_⟩
  have e : x - (k * inner ℝ x n) • n - (y - (k * inner ℝ y n) • n) =
      (x - y) - (k * inner ℝ (x - y) n) • n := by
    rw [inner_sub_left, mul_sub, sub_smul]; abel
  rw [e, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  linear_combination (k * (inner ℝ (x - y) n) ^ 2) * hk2 - (inner ℝ (x - y) n) ^ 2 * hk1

variable {Q : Type} [Fintype Q] [DecidableEq Q]

structure Pol (s : ℝ) (A : Q → Q → ℝ) : Prop where
  pos : 0 < s
  card : (Fintype.card Q : ℝ) = s ^ 4 + s ^ 2 + 1
  symm : ∀ p q, A p q = A q p
  row : ∀ p, ∑ q, A p q = s ^ 2 + 1
  square : ∀ p p', ∑ q, A p q * A q p' = (if p = p' then s ^ 2 else 0) + 1
  tr : ∑ p, A p p = s ^ 3 + 1

/-- The negative eigenspace. -/
def Neg (s : ℝ) (A : Q → Q → ℝ) : Submodule ℝ (Q → ℝ) where
  carrier := {x | ∀ p, ∑ q, A p q * x q = -s * x p}
  zero_mem' := fun p => by simp
  add_mem' := fun {x y} hx hy p => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hx p, hy p]
  smul_mem' := fun a x hx p => by
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hx p
    rw [Finset.sum_congr rfl fun q _ => show A p q * (a * x q) = a * (A p q * x q) by ring,
      ← Finset.mul_sum, this]
    ring

/-- The Lorentzian space, as pairs `(x, t)` with `A x = t 1 - s x`. -/
def Lor (s : ℝ) (A : Q → Q → ℝ) : Submodule ℝ ((Q → ℝ) × ℝ) where
  carrier := {x | (∀ p, ∑ q, A p q * x.1 q = x.2 - s * x.1 p) ∧
    ∑ p, x.1 p = (s ^ 2 - s + 1) * x.2}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    refine ⟨fun p => ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hx.1 p, hy.1 p]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      rw [hx.2, hy.2]; ring
  smul_mem' := fun a x hx => by
    refine ⟨fun p => ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun q _ => show A p q * (a * x.1 q) = a * (A p q * x.1 q) by ring,
        ← Finset.mul_sum, hx.1 p]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, hx.2]; ring

/-- The form. -/
noncomputable def B (s : ℝ) (x y : (Q → ℝ) × ℝ) : ℝ := (∑ p, x.1 p * y.1 p - x.2 * y.2) / (2 * s)

omit [DecidableEq Q] in
lemma B_symm (s : ℝ) (x y : (Q → ℝ) × ℝ) : B s x y = B s y x := by
  unfold B; simp only [mul_comm]
omit [DecidableEq Q] in
lemma B_add (s : ℝ) (x y z : (Q → ℝ) × ℝ) : B s (x + y) z = B s x z + B s y z := by
  unfold B; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring
omit [DecidableEq Q] in
lemma B_smul (s a : ℝ) (x z : (Q → ℝ) × ℝ) : B s (a • x) z = a * B s x z := by
  unfold B
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring
omit [DecidableEq Q] in
lemma B_sub (s : ℝ) (x y z : (Q → ℝ) × ℝ) : B s (x - y) z = B s x z - B s y z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, B_add, B_smul]; ring
omit [DecidableEq Q] in
lemma B_add' (s : ℝ) (x y z : (Q → ℝ) × ℝ) : B s z (x + y) = B s z x + B s z y := by
  rw [B_symm, B_add, B_symm s x, B_symm s y]
omit [DecidableEq Q] in
lemma B_smul' (s a : ℝ) (x z : (Q → ℝ) × ℝ) : B s z (a • x) = a * B s z x := by
  rw [B_symm, B_smul, B_symm s x]
omit [DecidableEq Q] in
lemma B_sub' (s : ℝ) (x y z : (Q → ℝ) × ℝ) : B s z (x - y) = B s z x - B s z y := by
  rw [B_symm, B_sub, B_symm s x, B_symm s y]

variable {s : ℝ} {A : Q → Q → ℝ}

lemma neg_sum (hA : Pol s A) {x : Q → ℝ} (hx : x ∈ Neg s A) : ∑ p, x p = 0 := by
  have h1 : ∑ p, ∑ q, A p q * x q = ∑ p, -s * x p := Finset.sum_congr rfl fun p _ => hx p
  rw [Finset.sum_comm, ← Finset.mul_sum] at h1
  have h2 : ∀ q, ∑ p, A p q * x q = (s ^ 2 + 1) * x q := fun q => by
    rw [← Finset.sum_mul, ← hA.row q, Finset.sum_congr rfl fun p _ => hA.symm p q]
  rw [Finset.sum_congr rfl fun q _ => h2 q, ← Finset.mul_sum] at h1
  have h3 : (s ^ 2 + s + 1) * ∑ p, x p = 0 := by linear_combination h1
  have := hA.pos
  exact (mul_eq_zero.1 h3).resolve_left (by positivity)

/-- Projection to the negative eigenspace. -/
noncomputable def Pm (s : ℝ) (A : Q → Q → ℝ) : Matrix Q Q ℝ :=
  Matrix.of fun p q => ((if p = q then s else 0) - A p q + (s ^ 2 + s + 1)⁻¹) / (2 * s)

lemma Pm_apply (x : Q → ℝ) (p : Q) : Matrix.toLin' (Pm s A) x p =
    (s * x p - ∑ q, A p q * x q + (s ^ 2 + s + 1)⁻¹ * ∑ q, x q) / (2 * s) := by
  rw [Matrix.toLin'_apply]
  unfold Matrix.mulVec dotProduct Pm
  simp only [Matrix.of_apply]
  rw [Finset.sum_congr rfl fun q _ => show
    ((if p = q then s else 0) - A p q + (s ^ 2 + s + 1)⁻¹) / (2 * s) * x q =
      ((if p = q then s * x q else 0) - A p q * x q + (s ^ 2 + s + 1)⁻¹ * x q) / (2 * s) by
        split_ifs <;> ring]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma finrank_neg (hA : Pol s A) : (Module.finrank ℝ (Neg s A) : ℝ) = (s ^ 4 + s) / 2 := by
  have hs := hA.pos
  have hg : s ^ 2 + s + 1 ≠ 0 := by positivity
  have hp : LinearMap.IsProj (Neg s A) (Matrix.toLin' (Pm s A)) := by
    constructor
    · intro x p
      simp only [Pm_apply]
      have h1 : ∑ q, A p q * ∑ q', A q q' * x q' = s ^ 2 * x p + ∑ q, x q := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∀ q', ∑ q, A p q * (A q q' * x q') = (if p = q' then s ^ 2 * x q' else 0) + x q' :=
          fun q' => by
            simp only [← mul_assoc]
            rw [← Finset.sum_mul, hA.square]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun q' _ => h2 q', Finset.sum_add_distrib]
        simp
      have h3 : ∑ q, A p q * ((s * x q - ∑ q', A q q' * x q' + (s ^ 2 + s + 1)⁻¹ * ∑ q', x q') /
          (2 * s)) = (s * ∑ q, A p q * x q - ∑ q, A p q * ∑ q', A q q' * x q' +
            (s ^ 2 + s + 1)⁻¹ * (∑ q', x q') * ∑ q, A p q) / (2 * s) := by
        rw [Finset.mul_sum (s := univ) (f := fun q => A p q * x q),
          Finset.mul_sum (s := univ) (f := fun q => A p q), ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [h3, h1, hA.row]
      field_simp
      ring
    · intro x hx
      funext p
      rw [Pm_apply, hx p, neg_sum hA hx]
      field_simp
      ring
  rw [← hp.trace, Matrix.trace_toLin'_eq]
  unfold Matrix.trace Pm
  simp only [Matrix.diag_apply, Matrix.of_apply, if_true]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA.tr]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA.card]
  field_simp
  ring

/-- The part in the negative eigenspace. -/
noncomputable def nn (s : ℝ) (x : (Q → ℝ) × ℝ) : Q → ℝ := fun q => x.1 q - x.2 / (s ^ 2 + s + 1)

lemma nn_mem (hA : Pol s A) {x : (Q → ℝ) × ℝ} (hx : x ∈ Lor s A) : nn s x ∈ Neg s A := by
  intro p
  have hs := hA.pos
  have hg : s ^ 2 + s + 1 ≠ 0 := by positivity
  unfold nn
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hx.1 p, ← Finset.sum_mul, hA.row]
  field_simp
  ring

lemma nn_mul (hA : Pol s A) {x y : (Q → ℝ) × ℝ} (hx : x ∈ Lor s A) (hy : y ∈ Lor s A) :
    ∑ q, nn s x q * nn s y q =
      ∑ q, x.1 q * y.1 q - (s ^ 2 - s + 1) / (s ^ 2 + s + 1) * (x.2 * y.2) := by
  have hs := hA.pos
  have hg : s ^ 2 + s + 1 ≠ 0 := by positivity
  unfold nn
  rw [Finset.sum_congr rfl fun q _ => show
    (x.1 q - x.2 / (s ^ 2 + s + 1)) * (y.1 q - y.2 / (s ^ 2 + s + 1)) =
      x.1 q * y.1 q - y.2 / (s ^ 2 + s + 1) * x.1 q - x.2 / (s ^ 2 + s + 1) * y.1 q +
        x.2 / (s ^ 2 + s + 1) * (y.2 / (s ^ 2 + s + 1)) by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hx.2, hy.2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA.card]
  field_simp
  ring

theorem embed (hA : Pol s A) {d : ℕ} (hd : (d : ℝ) = (s ^ 4 + s) / 2 + 1) {w : (Q → ℝ) × ℝ}
    (hw : w ∈ Lor s A) (hw0 : w.2 ≠ 0) (hww : B s w w ≤ 0) {I : Type*} (x : I → (Q → ℝ) × ℝ)
    (hx : ∀ i, x i ∈ Lor s A) (hxw : ∀ i, B s (x i) w = 1) (η : I → ℝ) :
    ∃ X : I → EuclideanSpace ℝ (Fin d), ∀ i j,
      2 * ‖X i - X j‖ ^ 2 = B s (x i - x j) (x i - x j) + (η i - η j) ^ 2 := by
  have hs := hA.pos
  have hg : 0 < s ^ 2 + s + 1 := by positivity
  let e := (WithLp.linearEquiv 2 ℝ (Q → ℝ)).symm
  let N : Submodule ℝ (EuclideanSpace ℝ Q) := (Neg s A).map (e : (Q → ℝ) →ₗ[ℝ] _)
  have hfr : Module.finrank ℝ N + 1 = d := by
    have h1 : Module.finrank ℝ N = Module.finrank ℝ (Neg s A) := LinearEquiv.finrank_map_eq e _
    have h2 := finrank_neg hA
    rw [h1]
    have : ((Module.finrank ℝ (Neg s A) + 1 : ℕ) : ℝ) = d := by push_cast; rw [h2, hd]
    exact_mod_cast this
  subst hfr
  let m : Lor s A → N := fun z => ⟨e (nn s z.1), Submodule.mem_map_of_mem (nn_mem hA z.2)⟩
  have hinner : ∀ z z' : Lor s A, inner ℝ (m z) (m z') = ∑ q, nn s z.1 q * nn s z'.1 q := by
    intro z z'
    rw [Submodule.coe_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    change nn s z'.1 q * nn s z.1 q = _
    ring
  have hmsub : ∀ z z' : Lor s A, m z - m z' = m (z - z') := by
    intro z z'
    apply Subtype.ext
    change e (nn s z.1) - e (nn s z'.1) = e (nn s (z.1 - z'.1))
    rw [← map_sub]
    congr 1
    funext q
    simp only [nn, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  have hww' : ∑ q, w.1 q * w.1 q ≤ w.2 * w.2 := by
    unfold B at hww
    by_contra h
    have : 0 < (∑ q, w.1 q * w.1 q - w.2 * w.2) / (2 * s) := div_pos (by linarith) (by positivity)
    linarith
  have hw2 : 0 < w.2 ^ 2 := by positivity
  obtain ⟨φ, hφ⟩ := shrink (m ⟨w, hw⟩) (l := (s ^ 2 + s + 1) / (2 * s * w.2 ^ 2)) (by
    rw [← real_inner_self_eq_norm_sq, hinner, nn_mul hA hw hw, div_mul_eq_mul_div, div_le_one
      (by positivity)]
    have : (s ^ 2 + s + 1) * (∑ q, w.1 q * w.1 q - (s ^ 2 - s + 1) / (s ^ 2 + s + 1) *
      (w.2 * w.2)) = (s ^ 2 + s + 1) * (∑ q, w.1 q * w.1 q) - (s ^ 2 - s + 1) * (w.2 * w.2) := by
      field_simp
    rw [this]
    nlinarith)
  let b := stdOrthonormalBasis ℝ N
  let c : I → EuclideanSpace ℝ (Fin (Module.finrank ℝ N)) := fun i => b.repr (φ (m ⟨x i, hx i⟩))
  refine ⟨fun i => WithLp.toLp 2 (Fin.cons (η i / √2) fun k => c i k / √(4 * s)), fun i j => ?_⟩
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : √(4 * s) ^ 2 = 4 * s := Real.sq_sqrt (by positivity)
  have hc : ∑ k, (c i k - c j k) ^ 2 = ‖φ (m ⟨x i, hx i⟩) - φ (m ⟨x j, hx j⟩)‖ ^ 2 := by
    rw [← b.repr.norm_map, map_sub, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl fun k _ => show (c i k / √(4 * s) - c j k / √(4 * s)) ^ 2 =
    (c i k - c j k) ^ 2 / (4 * s) by rw [← sub_div, div_pow, h4], ← Finset.sum_div, hc, hφ, hmsub,
    ← real_inner_self_eq_norm_sq, hinner, hinner, ← sub_div, div_pow, h2]
  have hδ : x i - x j ∈ Lor s A := (Lor s A).sub_mem (hx i) (hx j)
  have hδw : B s (x i - x j) w = 0 := by rw [B_sub, hxw, hxw, sub_self]
  change 2 * ((η i - η j) ^ 2 / 2 + (∑ q, nn s (x i - x j) q * nn s (x i - x j) q -
    (s ^ 2 + s + 1) / (2 * s * w.2 ^ 2) * (∑ q, nn s (x i - x j) q * nn s w q) ^ 2) / (4 * s)) = _
  rw [nn_mul hA hδ hδ, nn_mul hA hδ hw]
  generalize x i - x j = δ at *
  have h5 : ∑ q, δ.1 q * w.1 q = δ.2 * w.2 := by
    unfold B at hδw
    rcases div_eq_zero_iff.1 hδw with h | h
    · linarith
    · linarith
  rw [h5]
  unfold B
  field_simp
  ring

end TA

#print axioms TA.embed
#print axioms TA.finrank_neg
