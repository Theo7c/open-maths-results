/- Bridge F4, part 1: the events. Outside an explicit exceptional set `excF`, the pair `(μ, O)` is in
the main event `Mset` exactly when the largest roots are a nonreal pair, and otherwise `Good_d` holds.
Section 4 of C-SUFFICES-F3-F4-20261226.md. The dimension is `m + 1 + 1 + 1`. -/
import B301Sharp.F3
import B301Sharp.PencilToSets

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_485413_large_power

namespace B301Sharp

variable {m : ℕ}

/-! ### Measurability tools -/

lemma meas_abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a => |f a| := by
  have h := continuous_abs.measurable.comp hf
  simp only [Function.comp_def] at h
  exact h

lemma measurable_pairTl :
    Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => (tl p.1, p.2) :=
  (measurable_tl.comp measurable_fst).prodMk measurable_snd

/-- A function of `(b, O)` read on pairs `(μ, O)`. -/
lemma meas_tl {β : Type*} [MeasurableSpace β] {F : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → β}
    (hF : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => F q.1 q.2) :
    Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => F (tl p.1) p.2 := by
  have h := hF.comp (measurable_pairTl (m := m))
  simp only [Function.comp_def] at h
  exact h

/-! ### `ẽ` as a function of `(b, O)` -/

/-- `tr W̃ / d - 1`. -/
noncomputable def mT (b : Fin (m + 1) → ℝ) : ℝ := (∑ k, lamT b k) / ((m + 1 + 1 : ℕ) : ℝ) - 1

/-- `S̃_ij`. -/
noncomputable def Sb (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) (i j : Fin (m + 1 + 1)) : ℝ :=
  Spart (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ
    ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ * Matrix.diagonal (lamT b) *
      ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ) i j

/-- `ẽ`. -/
noncomputable def Eb (ε : ℝ) (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) : ℝ :=
  etilde (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ (lamT b) 0 1
    (b 0 / ((m + 1 + 1 : ℕ) : ℝ)) ε

lemma etilde_eq_Eb (ε : ℝ) (μ : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    etilde (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ
      (fun i => μ i / ((m + 1 + 1 : ℕ) : ℝ)) 0 1 (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)) ε =
      Eb ε (tl μ) O := by
  rw [← etilde_update _ _ _ _ _ _ (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)), update_div]
  rfl

lemma trace_lamT (e : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ * Matrix.diagonal e *
      ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ).trace = ∑ k, e k := by
  rw [Matrix.transpose_transpose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ogrp_right,
    Matrix.one_mul, Matrix.trace_diagonal]

lemma Eb_formula (ε : ℝ) (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    Eb ε b O = 20 * (|Sb b O 0 0| + |Sb b O 1 1| + |Sb b O 0 1| +
      b 0 / ((m + 1 + 1 : ℕ) : ℝ) + mT b ^ 2 + Xb b O ^ 2 / ε) := by
  unfold Eb etilde
  rw [deflated_lamT, trace_lamT]
  rfl

lemma Sb_formula (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) (i j : Fin (m + 1 + 1)) :
    Sb b O i j = (Rmat O (lamT b) i j + Rmat O (lamT b) j i) / 2 := by
  set P : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
    (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ with hP
  set W := P * Matrix.diagonal (lamT b) * Pᵀ with hW
  have hR : Rmat O (lamT b) = Spart P W + Apart P W := by
    rw [← Spart_add_Apart, hW, hP]
    unfold Rmat
    simp only [Matrix.transpose_transpose]
  have h0 : Sb b O i j = Spart P W i j := rfl
  have h1 : Rmat O (lamT b) i j = Spart P W i j + Apart P W i j := by
    rw [hR, Matrix.add_apply]
  have h2 : Rmat O (lamT b) j i = Spart P W j i + Apart P W j i := by
    rw [hR, Matrix.add_apply]
  rw [h0, h1, h2, Spart_symm P W i j, Apart_antisymm P W i j]
  ring

lemma Eb_nonneg {ε : ℝ} (hε : 0 < ε) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1))
    (O : OGrp (m + 1 + 1)) : 0 ≤ Eb ε b O := by
  rw [Eb_formula]
  have h1 : 0 < b 0 / ((m + 1 + 1 : ℕ) : ℝ) := div_pos (hb.2 0) (dpos m)
  positivity

lemma measurable_mT : Measurable (mT : (Fin (m + 1) → ℝ) → ℝ) := by
  unfold mT
  exact ((Finset.measurable_fun_sum _ fun k _ => measurable_lamT k).div_const _).sub_const _

lemma measurable_Eb (ε : ℝ) :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Eb ε q.1 q.2 := by
  have hS : ∀ i j, Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) =>
      |Sb q.1 q.2 i j| := by
    intro i j
    simp only [Sb_formula]
    exact meas_abs (((measurable_Rb i j).add (measurable_Rb j i)).div_const 2)
  have ht : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) =>
      q.1 0 / ((m + 1 + 1 : ℕ) : ℝ) :=
    ((measurable_pi_apply 0).comp measurable_fst).div_const _
  have hm : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => mT q.1 ^ 2 :=
    (measurable_mT.comp measurable_fst).pow_const 2
  have hX : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Xb q.1 q.2 ^ 2 / ε :=
    (measurable_Xb.pow_const 2).div_const ε
  have hs : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) =>
      20 * (|Sb q.1 q.2 0 0| + |Sb q.1 q.2 1 1| + |Sb q.1 q.2 0 1| +
        q.1 0 / ((m + 1 + 1 : ℕ) : ℝ) + mT q.1 ^ 2 + Xb q.1 q.2 ^ 2 / ε) :=
    ((((((hS 0 0).add (hS 1 1)).add (hS 0 1)).add ht).add hm).add hX).const_mul 20
  simp only [Eb_formula]
  exact hs

/-! ### The trace -/

lemma trace_Wp (p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) :
    (Wp p).trace = ∑ i, p.1 i / ((m + 1 + 1 : ℕ) : ℝ) := by
  rw [Wp_eq, trace_lamT]

/-- `|m̃| ≤ u + 36/d` when the diagonal is within `u` of 1. -/
lemma mT_near {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (hp : p.1 ∈ ordPos (m + 1 + 1))
    (hB : tl p.1 ∈ BS m) {u : ℝ} (hd : ∀ i, |Wp p i i - 1| ≤ u) :
    |mT (tl p.1)| ≤ u + 36 / ((m + 1 + 1 : ℕ) : ℝ) := by
  have h1 := trace_near (Nat.succ_pos _) hd
  rw [trace_Wp] at h1
  have hD := dpos m
  set D : ℝ := ((m + 1 + 1 : ℕ) : ℝ) with hDd
  have h2 : ∑ k, lamT (tl p.1) k = ∑ i, p.1 i / D + (tl p.1 0 - p.1 0) / D := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => p.1 i / D), lamT_zero]
    simp only [lamT_succ]
    have h3 : ∑ i : Fin (m + 1), tl p.1 i / D = ∑ i : Fin (m + 1), p.1 i.succ / D := rfl
    rw [← hDd, h3]
    ring
  have h4 : p.1 0 ≤ tl p.1 0 := hp.1.monotone (Fin.zero_le _)
  have h5 : 0 < p.1 0 := hp.2 0
  have h6 : tl p.1 0 ≤ 36 * D := hB 0
  have h7 : (tl p.1 0 - p.1 0) / D ≤ 36 := by
    rw [div_le_iff₀ hD]
    linarith
  have h8 : 0 ≤ (tl p.1 0 - p.1 0) / D := div_nonneg (by linarith) hD.le
  have h9 : mT (tl p.1) = ((∑ i, p.1 i / D) / D - 1) + (tl p.1 0 - p.1 0) / D / D := by
    unfold mT
    rw [← hDd, h2]
    ring
  have h10 : (tl p.1 0 - p.1 0) / D / D ≤ 36 / D := div_le_div_of_nonneg_right h7 hD.le
  have h11 : 0 ≤ (tl p.1 0 - p.1 0) / D / D := div_nonneg h8 hD.le
  obtain ⟨h12, h13⟩ := abs_le.1 h1
  rw [h9]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The events -/

/-- `ℓ₂ ≥ (1 - ε) ℓ₃`. -/
def SG (ε : ℝ) : Set (Fin (m + 1 + 1) → ℝ) := {b | (1 - ε) * b (Fin.succ 0) ≤ b 0}

/-- The norm event together with `|m̃| ≤ q`. -/
def BV (m : ℕ) (q : ℝ) : Set (Fin (m + 1) → ℝ) := BS m ∩ {b | |mT b| ≤ q}

/-- The main event `gap ≤ 2 Ã` on the norm event. -/
def Mset (m : ℕ) : Set ((Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) :=
  {p | tl p.1 ∈ BS m} ∩ gapP fun b O => 2 * Ab b O

/-- Upper end of the window. -/
noncomputable def Yc (ε : ℝ) (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) : ℝ :=
  min (2 * Ab b O + |Eb ε b O|) (1 / 2)

/-- Lower end of the window. -/
noncomputable def Xc (ε : ℝ) (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) : ℝ :=
  min (max (2 * Ab b O - |Eb ε b O|) 0) (1 / 2)

/-- Where the window is used. -/
def Hw (m : ℕ) (ε q : ℝ) : Set ((Fin (m + 1) → ℝ) × OGrp (m + 1 + 1)) :=
  {r | r.1 ∈ BV m q ∧ Eb ε r.1 r.2 ≤ 1 / 4 ∧ Xb r.1 r.2 ≤ ε / 100}

/-- The event `X ≤ gap ≤ Y` on pairs. -/
def winP (X Y : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ) :
    Set ((Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) :=
  {p | (1 - Y (tl p.1) p.2) * tl p.1 0 ≤ p.1 0 ∧ p.1 0 ≤ (1 - X (tl p.1) p.2) * tl p.1 0}

/-- The exceptional set of F4. -/
def excF (m : ℕ) (ε u : ℝ) : Set ((Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)) :=
  (({p | ∃ i, 36 * ((m + 1 + 1 + 1 : ℕ) : ℝ) < p.1 i} ∪ {p | ∃ i, 1 / 100 ≤ |Wp p i i - 1|}) ∪
    ({p | tl p.1 ∈ BS (m + 1) ∧ 1 / 10000 / (1 + Real.log ((m + 1 + 1 + 1 : ℕ) : ℝ)) <
      Xb (tl p.1) p.2} ∪ {p | tl p.1 ∈ BS (m + 1) ∧ ε / 100 < Xb (tl p.1) p.2})) ∪
  ((({p | tl p.1 ∈ BS (m + 1) ∩ SG ε} ∩ gapP fun b O => 8 * |Xb b O|) ∪
      {p | ∃ i, u ≤ |Wp p i i - 1|}) ∪
    ({p | tl p.1 ∈ BV (m + 1) (u + 36 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) ∧
        1 / 4 < Eb ε (tl p.1) p.2} ∪
      ({p | (tl p.1, p.2) ∈ Hw (m + 1) ε (u + 36 / ((m + 1 + 1 + 1 : ℕ) : ℝ))} ∩
        winP (Xc ε) (Yc ε))))

/-- The gap event in terms of the gap. -/
lemma gap_iff {p0 p1 x : ℝ} (h : 0 < p1) : (1 - x) * p1 ≤ p0 ↔ 1 - p0 / p1 ≤ x := by
  rw [← le_div_iff₀ h]
  constructor <;> intro h1 <;> linarith

lemma gap_iff' {p0 p1 x : ℝ} (h : 0 < p1) : p0 ≤ (1 - x) * p1 ↔ x ≤ 1 - p0 / p1 := by
  rw [← div_le_iff₀ h]
  constructor <;> intro h1 <;> linarith

/-- **The dichotomy outside the exceptional set.** -/
theorem off_excF {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)}
    (hp : p.1 ∈ ordPos (m + 1 + 1 + 1)) (hZ : p ∉ excF m ε u) :
    (p ∈ Mset (m + 1) → NonrealPoly (pencilPoly (Wp p))) ∧
      (p ∉ Mset (m + 1) → B301.PencilDom (Wp p) ∨ GoodPoly (pencilPoly (Wp p))) := by
  have hD := dpos (m + 1)
  have hb := tl_ordPos hp
  have hb0 : 0 < tl p.1 0 := hb.2 0
  have h1 : ∀ i, p.1 i ≤ 36 * ((m + 1 + 1 + 1 : ℕ) : ℝ) := fun i =>
    not_lt.1 fun h => hZ (Or.inl (Or.inl (Or.inl ⟨i, h⟩)))
  have h2 : ∀ i, |Wp p i i - 1| ≤ 1 / 100 := fun i =>
    (not_le.1 fun h => hZ (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))).le
  have hB : tl p.1 ∈ BS (m + 1) := fun i => h1 i.succ
  have h3 : Xb (tl p.1) p.2 ≤ 1 / 10000 / (1 + Real.log ((m + 1 + 1 + 1 : ℕ) : ℝ)) :=
    not_lt.1 fun h => hZ (Or.inl (Or.inr (Or.inl ⟨hB, h⟩)))
  have h4 : Xb (tl p.1) p.2 ≤ ε / 100 :=
    not_lt.1 fun h => hZ (Or.inl (Or.inr (Or.inr ⟨hB, h⟩)))
  have h5 : ∀ i, |Wp p i i - 1| ≤ u := fun i =>
    (not_le.1 fun h => hZ (Or.inr (Or.inl (Or.inr ⟨i, h⟩)))).le
  have hV : tl p.1 ∈ BV (m + 1) (u + 36 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) :=
    ⟨hB, mT_near hp hB h5⟩
  have h6 : Eb ε (tl p.1) p.2 ≤ 1 / 4 :=
    not_lt.1 fun h => hZ (Or.inr (Or.inr (Or.inl ⟨hV, h⟩)))
  have h7 : p ∉ winP (Xc ε) (Yc ε) := fun h =>
    hZ (Or.inr (Or.inr (Or.inr ⟨⟨hV, h6, h4⟩, h⟩)))
  have h8 : tl p.1 ∈ SG ε → p ∉ gapP fun b O => 8 * |Xb b O| := fun hs h =>
    hZ (Or.inr (Or.inl (Or.inl ⟨⟨hB, hs⟩, h⟩)))
  set X := Xb (tl p.1) p.2 with hX
  set A := Ab (tl p.1) p.2 with hA
  set E := Eb ε (tl p.1) p.2 with hE
  set g : ℝ := 1 - p.1 0 / tl p.1 0 with hg
  have hX0 : 0 ≤ X := Xb_nonneg hb p.2
  have hA0 : 0 ≤ A := Ab_nonneg _ _
  have hAX : A ≤ X := Ab_le_Xb hb p.2
  have hE0 : 0 ≤ E := Eb_nonneg hε hb p.2
  have hle : p.1 0 ≤ tl p.1 0 := hp.1.monotone (Fin.zero_le _)
  have hg0 : 0 ≤ g := by
    have h := (div_le_one hb0).2 hle
    rw [hg]
    linarith
  -- not in the window
  have hYc : Yc ε (tl p.1) p.2 = 2 * A + E := by
    change min (2 * A + |E|) (1 / 2) = _
    rw [abs_of_nonneg hE0]
    exact min_eq_left (by linarith)
  have hXc : Xc ε (tl p.1) p.2 = max (2 * A - E) 0 := by
    change min (max (2 * A - |E|) 0) (1 / 2) = _
    rw [abs_of_nonneg hE0]
    exact min_eq_left (max_le (by linarith) (by norm_num))
  have hw : g < 2 * A - E ∨ 2 * A + E < g := by
    by_contra hcon
    obtain ⟨c1, c2⟩ := not_or.1 hcon
    refine h7 ⟨?_, ?_⟩
    · rw [gap_iff hb0, hYc]
      exact not_lt.1 c2
    · rw [gap_iff' hb0, hXc]
      exact max_le (not_lt.1 c1) hg0
  have hM : p ∈ Mset (m + 1) ↔ g ≤ 2 * A :=
    ⟨fun h => (gap_iff hb0).1 h.2, fun h => ⟨hB, (gap_iff hb0).2 h⟩⟩
  -- the two-cluster lemma
  have hP : ((p.2 : Matrix (Fin (m + 1 + 1 + 1)) (Fin (m + 1 + 1 + 1)) ℝ)ᵀ)ᵀ *
      (p.2 : Matrix (Fin (m + 1 + 1 + 1)) (Fin (m + 1 + 1 + 1)) ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact ogrp_right p.2
  have hP' : (p.2 : Matrix (Fin (m + 1 + 1 + 1)) (Fin (m + 1 + 1 + 1)) ℝ)ᵀ *
      ((p.2 : Matrix (Fin (m + 1 + 1 + 1)) (Fin (m + 1 + 1 + 1)) ℝ)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact ogrp_left p.2
  have hquot : p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) =
      p.1 0 / tl p.1 0 := div_div_div_cancel_right₀ hD.ne' _ _
  have hx := X0_eq_Xb p.1 p.2
  have ha := Atilde_eq_Ab p.1 p.2
  have he := etilde_eq_Eb ε p.1 p.2
  have hcl : g ≤ 8 * X → (g < 2 * A - E → NonrealPoly (pencilPoly (Wp p))) ∧
      (2 * A + E < g → GoodPoly (pencilPoly (Wp p))) := by
    intro hg8
    have hs : tl p.1 ∉ SG ε := fun hs => h8 hs (by
      change (1 - 8 * |X|) * tl p.1 0 ≤ p.1 0
      rw [gap_iff hb0, abs_of_nonneg hX0]
      exact hg8)
    have hs' : tl p.1 0 < (1 - ε) * tl p.1 (Fin.succ 0) := not_le.1 hs
    have hthird : ∀ i : Fin (m + 1 + 1 + 1), i ≠ 0 → i ≠ 1 →
        ε ≤ 1 - tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / (p.1 i / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
      intro i hi0 hi1
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
      have hj : j ≠ 0 := fun h => hi1 (by rw [h]; rfl)
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      rw [div_div_div_cancel_right₀ hD.ne']
      have c1 : tl p.1 (Fin.succ 0) ≤ tl p.1 k.succ :=
        hb.1.monotone (Fin.succ_le_succ_iff.2 (Fin.zero_le k))
      have c2 : 0 < tl p.1 k.succ := hb.2 k.succ
      have c3 : tl p.1 0 / tl p.1 k.succ ≤ 1 - ε := by
        rw [div_le_iff₀ c2]
        have c4 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ 1 - ε)
        linarith
      change ε ≤ 1 - tl p.1 0 / tl p.1 k.succ
      linarith
    have key := two_cluster (Nat.succ_pos _) (Wp_posDef hp) hP hP' (Wp_eq p) (i₁ := 0) (i₂ := 1)
      (fun i => div_pos (hp.2 i) hD) (Fin.succ_ne_zero 0).symm
      (div_le_div_of_nonneg_right hle hD.le) hε hε4 hthird
      (fun i => by have h := (abs_le.1 (h2 i)).1; linarith)
      (eig_conj_le hP hP' (Wp_eq p) _ fun i => (div_le_iff₀ hD).2 (h1 i))
      (trace_near (Nat.succ_pos _) h2) (hx.trans_le h3) (hx.trans_le h4)
      (by
        change 1 - p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) ≤ _
        rw [hquot]
        exact hg8.trans (mul_le_mul_of_nonneg_left hx.ge (by norm_num)))
    refine ⟨fun h => key.1 ?_, fun h => key.2 ?_⟩
    · change 1 - p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) <
        2 * Atilde _ _ 0 1 (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) -
          etilde _ _ 0 1 (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) ε
      rw [hquot, ha, he]
      exact h
    · change 2 * Atilde _ _ 0 1 (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) +
          etilde _ _ 0 1 (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) ε <
        1 - p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / (tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ))
      rw [hquot, ha, he]
      exact h
  constructor
  · intro hpM
    have hgA := hM.1 hpM
    refine (hcl (by linarith)).1 ?_
    rcases hw with hw | hw
    · exact hw
    · linarith
  · intro hpM
    have hgA : 2 * A < g := not_le.1 fun h => hpM (hM.2 h)
    by_cases hg8 : g ≤ 8 * X
    · refine Or.inr ((hcl hg8).2 ?_)
      rcases hw with hw | hw
      · linarith
      · exact hw
    · refine Or.inl (dom_off hp h1 h2 h3 ?_)
      refine not_le.1 fun h => hg8 ((gap_iff hb0).1 h)

/-! ### Measurability of the events -/

lemma measurableSet_SG (ε : ℝ) : MeasurableSet (SG ε : Set (Fin (m + 1 + 1) → ℝ)) :=
  measurableSet_le ((measurable_pi_apply _).const_mul _) (measurable_pi_apply _)

lemma measurableSet_BV (q : ℝ) : MeasurableSet (BV m q) :=
  (measurableSet_BS m).inter
    (measurableSet_le (meas_abs measurable_mT) measurable_const)

lemma measurable_Yc (ε : ℝ) :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Yc ε q.1 q.2 := by
  have h1 : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => 2 * Ab q.1 q.2 :=
    measurable_Ab.const_mul 2
  have h2 : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => |Eb ε q.1 q.2| :=
    meas_abs (measurable_Eb ε)
  unfold Yc
  exact (h1.add h2).min measurable_const

lemma measurable_Xc (ε : ℝ) :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Xc ε q.1 q.2 := by
  have h1 : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => 2 * Ab q.1 q.2 :=
    measurable_Ab.const_mul 2
  have h2 : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => |Eb ε q.1 q.2| :=
    meas_abs (measurable_Eb ε)
  unfold Xc
  exact ((h1.sub h2).max measurable_const).min measurable_const

lemma measurableSet_Hw (ε q : ℝ) : MeasurableSet (Hw m ε q) :=
  (measurable_fst (measurableSet_BV q)).inter
    ((measurableSet_le (measurable_Eb ε) measurable_const).inter
      (measurableSet_le measurable_Xb measurable_const))

lemma measurableSet_winP {X Y : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => X q.1 q.2)
    (hY : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Y q.1 q.2) :
    MeasurableSet (winP X Y) := by
  have h1 : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => X (tl p.1) p.2 :=
    meas_tl hX
  have h2 : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => tl p.1 0 :=
    (measurable_pi_apply 0).comp (measurable_tl.comp measurable_fst)
  exact (measurableSet_gapP hY).inter (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_const.sub h1).mul h2))

lemma measurableSet_Mset (m : ℕ) : MeasurableSet (Mset m) :=
  ((measurable_tl.comp measurable_fst) (measurableSet_BS m)).inter
    (measurableSet_gapP (X := fun b O => 2 * Ab b O) (measurable_Ab.const_mul 2))

lemma measurableSet_excF (m : ℕ) (ε u : ℝ) : MeasurableSet (excF m ε u) := by
  have ht : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => tl p.1 :=
    measurable_tl.comp measurable_fst
  have hB := ht (measurableSet_BS (m + 1))
  have hX8 : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      8 * |Xb q.1 q.2| := (meas_abs measurable_Xb).const_mul 8
  have hE : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      Eb ε (tl p.1) p.2 := meas_tl (F := Eb ε) (measurable_Eb ε)
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) (MeasurableSet.union ?_ ?_)
  · exact (measurable_fst (measurableSet_norm (m + 1))).union (measurableSet_diag _)
  · exact (hB.inter (measurableSet_lt measurable_const measurable_Xp)).union
      (hB.inter (measurableSet_lt measurable_const measurable_Xp))
  · exact ((ht ((measurableSet_BS (m + 1)).inter (measurableSet_SG ε))).inter (measurableSet_gapP
      (X := fun b O => 8 * |Xb b O|) hX8)).union (measurableSet_diag _)
  · exact ((ht (measurableSet_BV _)).inter (measurableSet_lt measurable_const hE)).union
        ((measurable_pairTl (measurableSet_Hw ε _)).inter
          (measurableSet_winP (measurable_Xc ε) (measurable_Yc ε)))

/-! ### Passage to the law of the directions -/

/-- `P(M) - P(Z) ≤ P(N_d)`. -/
theorem nonreal_ge {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    (eigO (m + 1 + 1 + 1) (Mset (m + 1))).toReal - (eigO (m + 1 + 1 + 1) (excF m ε u)).toReal ≤
      (law (m + 1 + 1 + 1) (B301Angle.NonrealSet (m + 1 + 1 + 1))).toReal := by
  have h1 : eigO (m + 1 + 1 + 1) (Mset (m + 1) \ excF m ε u) ≤
      law (m + 1 + 1 + 1) (B301Angle.NonrealSet (m + 1 + 1 + 1)) :=
    transfer_le (Nat.succ_pos _) ((measurableSet_Mset _).diff (measurableSet_excF m ε u))
      fun p hp ho x c v hx hW => (nonreal_iff x c v hx).1
        (by rw [hW]; exact (off_excF hε hε4 ho hp.2).1 hp.1)
  have h2 : eigO (m + 1 + 1 + 1) (Mset (m + 1)) ≤
      eigO (m + 1 + 1 + 1) (Mset (m + 1) \ excF m ε u) + eigO (m + 1 + 1 + 1) (excF m ε u) := by
    refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
    by_cases h : p ∈ excF m ε u
    · exact Or.inr h
    · exact Or.inl ⟨hp, h⟩
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  have h4 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h4
  linarith

/-- `1 - P(Good_d) ≤ P(M) + P(Z)`. -/
theorem good_le {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    1 - (law (m + 1 + 1 + 1) (B301Angle.GoodSet (m + 1 + 1 + 1))).toReal ≤
      (eigO (m + 1 + 1 + 1) (Mset (m + 1))).toReal +
        (eigO (m + 1 + 1 + 1) (excF m ε u)).toReal := by
  have hU : MeasurableSet (Mset (m + 1) ∪ excF m ε u) :=
    (measurableSet_Mset _).union (measurableSet_excF m ε u)
  have h1 : eigO (m + 1 + 1 + 1) (Mset (m + 1) ∪ excF m ε u)ᶜ ≤
      law (m + 1 + 1 + 1) {v | B301.DomReal (matA v)} := by
    refine transfer_le (Nat.succ_pos _) hU.compl fun p hp ho x c v hx hW => ?_
    have hp' : p ∉ Mset (m + 1) ∪ excF m ε u := hp
    rcases (off_excF hε hε4 ho fun h => hp' (Or.inr h)).2 fun h => hp' (Or.inl h) with h | h
    · exact B301.domReal_of_pencilDom x c v hx (by rw [hW]; exact h)
    · have h' : v ∈ B301Angle.GoodSet (m + 1 + 1 + 1) :=
        (good_iff x c v hx).1 (by rw [hW]; exact h)
      exact B301Angle.domReal_of_good h'
  have h2 : law (m + 1 + 1 + 1) {v | B301.DomReal (matA v)} ≤
      law (m + 1 + 1 + 1) (B301Angle.GoodSet (m + 1 + 1 + 1)) := by
    refine measure_mono_ae ?_
    filter_upwards [B301Angle.ae_good_of_domReal (Nat.succ_pos (m + 1 + 1))] with v hv
    exact hv
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans h2)
  have h4 := congrArg ENNReal.toReal (measure_add_measure_compl (μ := eigO (m + 1 + 1 + 1)) hU)
  rw [measure_univ, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_one] at h4
  have h5 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le (μ := eigO (m + 1 + 1 + 1)) (Mset (m + 1)) (excF m ε u))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h5
  linarith

end B301Sharp

#print axioms B301Sharp.off_excF
#print axioms B301Sharp.nonreal_ge
#print axioms B301Sharp.good_le
