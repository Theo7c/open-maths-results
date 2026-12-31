import SwitchQ.Targets

/-! # Mean squares in the hierarchy: Lemma M and Lemma R -/

open Finset Real MeasureTheory
open scoped Classical

namespace SwitchQ

variable {n : ℕ}

section
variable {ι Y : Type}

lemma cnt_mono {A B : ι → Set Y} (h : ∀ i, A i ⊆ B i) (b : ℕ) (ω : ℕ → ι → Y) (i : ι) :
    cnt A b ω i ≤ cnt B b ω i :=
  card_le_card (monotone_filter_right _ fun _ _ hx => h i hx)
end

namespace Src
variable {q : Par n} {lam : E n → ℝ} (c : Src q lam)

instance (e) : IsProbabilityMeasure (c.ν e) := c.prob e

/-- Sample points. -/
abbrev Om (_ : Src q lam) : Type := ℕ → E n → Sym (q.m + 1)

/-- The law of the symbols. -/
noncomputable abbrev Q : Measure c.Om := Pr c.ν

/-- Marks at most `j`, for eligible pairs. -/
def sA (q : Par n) (j : ℕ) (e : E n) : Set (Sym (q.m + 1)) := {y | q.Elig j e ∧ y ∈ Mk (q.m + 1) j}
/-- All packets. -/
def sT (q : Par n) (_ : E n) : Set (Sym (q.m + 1)) := Mk (q.m + 1) (q.m + 1)

/-- Packets with mark at most `j` in the first `j`-block. -/
noncomputable def Cn (j : ℕ) (ω : c.Om) (e : E n) : ℕ := cnt (sA q j) (q.b j) ω e
/-- All packets in the first `j`-block. -/
noncomputable def Ar (j : ℕ) (ω : c.Om) (e : E n) : ℕ := cnt (sT q) (q.b j) ω e

lemma sA_real {j : ℕ} (hj : j ≤ q.m) (e : E n) : (c.ν e).real (sA q j e) = q.al j e := by
  by_cases h : q.Elig j e
  · have : sA q j e = Mk (q.m + 1) j := by ext y; simp [sA, h]
    rw [this, c.hA e j hj]
  · have : sA q j e = ∅ := by ext y; simp [sA, h]
    rw [this]; unfold Par.al; simp [h]

lemma sA_mono {j : ℕ} (hj : j + 1 ≤ q.m) (e : E n) : sA q j e ⊆ sA q (j + 1) e :=
  fun _ ⟨h, hy⟩ => ⟨h.succ q hj, Mk_mono _ (Nat.le_succ j) hy⟩

lemma sA_sub {j : ℕ} (hj : j ≤ q.m) (e : E n) : sA q j e ⊆ sT q e :=
  fun _ ⟨_, hy⟩ => Mk_mono _ (by omega) hy

lemma Cn_two (j : ℕ) (ω : c.Om) (e : E n) :
    c.Cn j ω e + c.Cn j (sh (q.b j) ω) e = cnt (sA q j) (q.b (j + 1)) ω e := by
  unfold Cn; rw [q.b_succ, cnt_add]

lemma Cn_hC : ∀ j < q.m, ∀ (ω : c.Om) (e : E n),
    c.Cn j ω e + c.Cn j (sh (q.b j) ω) e ≤ c.Cn (j + 1) ω e := by
  intro j hj ω e
  rw [Cn_two]; exact cnt_mono (sA_mono hj) _ _ _

lemma Ar_two (j : ℕ) (ω : c.Om) (e : E n) :
    c.Ar j ω e + c.Ar j (sh (q.b j) ω) e = c.Ar (j + 1) ω e := by
  unfold Ar; rw [q.b_succ, cnt_add]

lemma Cn_le {j : ℕ} (hj : j ≤ q.m) (ω : c.Om) (e : E n) : c.Cn j ω e ≤ c.Ar j ω e :=
  cnt_mono (sA_sub hj) _ _ _

lemma Cn_loc (j : ℕ) : Loc (q.b j) (c.Cn j) := cnt_loc (sA q j) (q.b j)
lemma Ar_loc (j : ℕ) : Loc (q.b j) (c.Ar j) := cnt_loc (sT q) (q.b j)

/-- Selected in the first `j`-block at levels at most `j`. -/
noncomputable def T (j : ℕ) : c.Om → E n → ℕ := TT c.f c.Cn q.b j
/-- Selected at the end of the first `j`-block. -/
noncomputable def sgm (j : ℕ) : c.Om → E n → ℕ := sg c.f c.Cn q.b j
/-- Left over from the first `j`-block. -/
noncomputable def R (j : ℕ) (ω : c.Om) (e : E n) : ℕ := c.Ar j ω e - c.T j ω e

lemma T_loc (j : ℕ) : Loc (q.b j) (c.T j) := TT_loc c.Cn_loc q.b_succ j
lemma sgm_loc (j : ℕ) : Loc (q.b j) (c.sgm j) := sg_loc c.Cn_loc q.b_succ j
lemma R_loc (j : ℕ) : Loc (q.b j) (c.R j) :=
  (c.Ar_loc j).comp₂ (c.T_loc j) fun a b e => a e - b e

lemma T_le {j : ℕ} (hj : j ≤ q.m) (ω : c.Om) (e : E n) : c.T j ω e ≤ c.Ar j ω e :=
  (TT_le c.Cn_hC j hj ω e).trans (c.Cn_le hj ω e)

lemma sgm_deg (j : ℕ) (ω : c.Om) (v) : deg (c.sgm j ω) v ≤ c.f j v := by
  cases j with
  | zero => have : deg (c.sgm 0 ω) v = 0 := by rw [deg_eq]; exact sum_eq_zero fun _ _ => rfl
            omega
  | succ j => exact sel_deg _ _ v

/-- Conservation inside the hierarchy. -/
lemma R_step {j : ℕ} (hj : j < q.m) (ω : c.Om) (e : E n) :
    c.R (j + 1) ω e + c.sgm (j + 1) ω e = c.R j ω e + c.R j (sh (q.b j) ω) e := by
  have h1 := c.T_le hj.le ω e
  have h2 := c.T_le hj.le (sh (q.b j) ω) e
  have h3 := c.T_le (Nat.succ_le_of_lt hj) ω e
  have h4 := c.Ar_two j ω e
  have h5 : c.T (j + 1) ω e = (c.T j ω e + c.T j (sh (q.b j) ω) e) + c.sgm (j + 1) ω e := rfl
  unfold R
  simp only [Nat.succ_eq_add_one] at h3
  omega

lemma R_zero (ω : c.Om) (e : E n) : c.R 0 ω e = c.Ar 0 ω e := rfl

/-- The deficit. -/
noncomputable def B (j : ℕ) (ω : c.Om) : ℝ := Bd c.f c.Cn q.b c.Mh j ω

lemma B_loc (j : ℕ) : Loc (q.b j) (c.B j) :=
  (c.T_loc j).comp fun a => ∑ e, (c.Mh j e : ℝ) - ∑ e, (a e : ℝ)

lemma hF : ∀ j < q.m, ∀ v, deg (c.Mh (j + 1)) v = 2 * deg (c.Mh j) v + c.f (j + 1) v :=
  fun _ hj v => c.F_succ hj v

lemma B_nonneg {j : ℕ} (hj : j ≤ q.m) (ω : c.Om) : 0 ≤ c.B j ω := Bd_nonneg c.hF j hj ω

/-- Uniform control of all cuts by one random variable. -/
lemma exists_Ψ {j : ℕ} (hj : j < q.m) : ∃ Ψ : c.Om → ℝ, (∀ ω, 0 ≤ Ψ ω) ∧ Integrable Ψ c.Q ∧
    ∫ ω, Ψ ω ∂c.Q ≤ exp (-(50 * q.H (j + 1))) ∧
    ∀ ω, c.B (j + 1) ω ≤ 2 * (c.B j ω + c.B j (sh (q.b j) ω)) + q.ell (j + 1) * (√(Ψ ω) / 4) * (2 * n) := by
  have hj1 : j + 1 ≤ q.m := hj
  have hP : ∀ i ≤ q.m, ∀ e, (c.ν e).real (sA q i e) ≤ q.P e := fun i hi e => by
    rw [c.sA_real hi]; exact q.al_le_P i e
  have hm := mgf_cnt c.ν (sA q (j+1)) (sA q j) q.P (hP _ hj1) (hP _ hj.le) (q.b (j+1))
  obtain ⟨Ψ, a1, a2, a3, a4⟩ := q.dev_apply (Nat.succ_le_succ (Nat.zero_le j)) hj1 _ _ _ hm
  refine ⟨Ψ, a1, a2, a3, fun ω => ?_⟩
  refine Bd_succ c.Cn_hC c.hF j hj ω _ fun X W => ?_
  let S : Finset (Fin n ⊕ Fin n) := X.disjSum W
  have hS1 : ∀ e : E n, lf e ∈ S ↔ e.1 ∈ X := fun e => by simp [S]
  have hS2 : ∀ e : E n, rt e ∈ S ↔ e.2 ∈ W := fun e => by simp [S]
  have h1 := (abs_le.1 (a4 ω S)).1
  have h2 := (abs_le.1 (c.Mh_cut (j+1) (Nat.succ_le_succ (Nat.zero_le j)) hj1 S)).2
  rw [signed_eq] at h1 h2
  set U : E n → ℕ := fun e => c.Cn j ω e + c.Cn j (sh (q.b j) ω) e with hU
  have hU' : ∀ e, U e = cnt (sA q j) (q.b (j + 1)) ω e := fun e => c.Cn_two j ω e
  have hout : ∀ e, ¬ q.Elig (j+1) e → c.Cn (j+1) ω e = 0 ∧ U e = 0 ∧ c.Mh (j+1) e = 0 := by
    intro e he
    refine ⟨?_, ?_, c.Mh_supp _ (Nat.succ_le_succ (Nat.zero_le j)) hj1 e he⟩
    · unfold Cn cnt; rw [card_eq_zero, filter_eq_empty_iff]; exact fun t _ hh => he hh.1
    · rw [hU']; unfold cnt; rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t _ hh => he (hh.1.succ q hj1)
  have e1 : ∑ e : E n, (if e.1 ∈ X ∧ e.2 ∉ W then (c.Mh (j + 1) e : ℝ) - c.Cn (j + 1) ω e
      else if e.1 ∉ X ∧ e.2 ∈ W then ((U e : ℕ) : ℝ) - c.Mh (j + 1) e else 0) =
      ∑ e ∈ q.TS (j+1) with Cr lf rt S e, (if lf e ∈ S then (c.Mh (j + 1) e : ℝ) - c.Cn (j + 1) ω e
        else (U e : ℝ) - c.Mh (j + 1) e) := by
    rw [Par.TS, filter_filter, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    have hcr : Cr lf rt S e ↔ ¬(e.1 ∈ X ↔ e.2 ∈ W) := by unfold Cr; rw [hS1, hS2]
    simp only [hcr, hS1]
    by_cases he : q.Elig (j+1) e
    · by_cases x1 : e.1 ∈ X <;> by_cases x2 : e.2 ∈ W <;> simp [x1, x2, he]
    · obtain ⟨y1, y2, y3⟩ := hout e he
      rw [y1, y2, y3]; simp [he]
  rw [e1]
  have h3 : ∑ e ∈ q.TS (j+1) with Cr lf rt S e, (if lf e ∈ S then (c.Mh (j + 1) e : ℝ) - c.Cn (j + 1) ω e
        else (U e : ℝ) - c.Mh (j + 1) e) ≤
      ∑ e ∈ q.TS (j+1) with Cr lf rt S e,
        (if lf e ∈ S then (c.Mh (j+1) e : ℝ) - q.Mr (j+1) e else -((c.Mh (j+1) e : ℝ) - q.Mr (j+1) e)) -
      ∑ e ∈ q.TS (j+1) with Cr lf rt S e,
        (if lf e ∈ S then (cnt (sA q (j+1)) (q.b (j+1)) ω e : ℝ) - q.b (j+1) * (c.ν e).real (sA q (j+1) e)
          else -((cnt (sA q j) (q.b (j+1)) ω e : ℝ) - q.b (j+1) * (c.ν e).real (sA q j e))) -
      128 * q.ell (j+1) * ∑ e ∈ q.TS (j+1) with Cr lf rt S e, q.p e := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun e he => ?_
    have he := (q.mem_TS _ e).1 (mem_filter.1 he).1
    rw [c.sA_real hj1, c.sA_real hj.le, hU' e]
    have h4 := q.gap_ge hj1 he
    unfold Par.Mr Cn
    split_ifs
    · linarith
    · linarith
  have hp0 : 0 ≤ ∑ e ∈ q.TS (j+1) with Cr lf rt S e, q.p e := sum_nonneg fun e _ => q.p0 e
  have hp1 : ∑ e ∈ q.TS (j+1) with Cr lf rt S e, q.p e ≤ 2 * n :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => q.p0 e).trans q.sum_p
  have hl := q.ell0 (j+1)
  have h5 : 0 ≤ q.ell (j+1) * (√(Ψ ω) / 4) := mul_nonneg hl (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hp1 h5
  have h7 := mul_nonneg hl hp0
  refine h3.trans ?_
  nlinarith

lemma int_loc {k : ℕ} {f : c.Om → ℝ} (h : Loc k f) : Integrable f c.Q := h.integrable c.ν

/-- Lemma M: the deficit is small in mean square. -/
lemma B_sq {j : ℕ} (hj : j ≤ q.m) : ∫ ω, c.B j ω ^ 2 ∂c.Q ≤ q.b j * exp (-(6 * q.H j)) := by
  induction j with
  | zero =>
    have : ∀ ω, c.B 0 ω = 0 := by
      intro ω; unfold B Bd
      rw [sum_eq_zero fun e _ => by rw [c.Mh0 e]; simp, sum_eq_zero fun e _ => by simp [TT]]; simp
    simp only [this]
    simp; positivity
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨Ψ, a1, a2, a3, a4⟩ := c.exists_Ψ (by omega : j < q.m)
    have l1 : Loc (q.b j) fun ω => c.B j ω ^ 2 := (c.B_loc j).comp (· ^ 2)
    have i1 := c.int_loc l1
    have i2 := c.int_loc (l1.shift (q.b j))
    have e2 : ∫ ω, c.B j (sh (q.b j) ω) ^ 2 ∂c.Q = ∫ ω, c.B j ω ^ 2 ∂c.Q := integral_sh c.ν l1
    set k : ℝ := q.ell (j+1) ^ 2 * (2 * n) ^ 2 / 8 with hk
    have hk0 : 0 ≤ k := by positivity
    have hpt : ∀ ω, c.B (j+1) ω ^ 2 ≤ 16 * c.B j ω ^ 2 + 16 * c.B j (sh (q.b j) ω) ^ 2 + k * Ψ ω := by
      intro ω
      have h1 := a4 ω
      have h0 := c.B_nonneg hj ω
      have h2 := pow_le_pow_left₀ h0 h1 2
      have h3 : (q.ell (j + 1) * (√(Ψ ω) / 4) * (2 * n)) ^ 2 = k * Ψ ω / 2 := by
        rw [mul_pow, mul_pow, div_pow, sq_sqrt (a1 ω), hk]; ring
      nlinarith [sq_nonneg (c.B j ω - c.B j (sh (q.b j) ω)),
        sq_nonneg (2 * (c.B j ω + c.B j (sh (q.b j) ω)) - q.ell (j + 1) * (√(Ψ ω) / 4) * (2 * n))]
    have i3 : Integrable (fun ω => 16 * c.B j ω ^ 2 + 16 * c.B j (sh (q.b j) ω) ^ 2) c.Q :=
      (i1.const_mul 16).add (i2.const_mul 16)
    have h4 : ∫ ω, c.B (j+1) ω ^ 2 ∂c.Q ≤ 32 * ∫ ω, c.B j ω ^ 2 ∂c.Q + k * ∫ ω, Ψ ω ∂c.Q := by
      refine (integral_mono (c.int_loc ((c.B_loc (j+1)).comp (· ^ 2)))
        (i3.add (a2.const_mul k)) hpt).trans (le_of_eq ?_)
      have e3 : ∫ ω, ((fun ω => 16 * c.B j ω ^ 2 + 16 * c.B j (sh (q.b j) ω) ^ 2) ω + k * Ψ ω) ∂c.Q = _ :=
        integral_add i3 (a2.const_mul k)
      have e4 : ∫ ω, (16 * c.B j ω ^ 2 + 16 * c.B j (sh (q.b j) ω) ^ 2) ∂c.Q = _ :=
        integral_add (i1.const_mul 16) (i2.const_mul 16)
      refine e3.trans ?_
      rw [e4, integral_const_mul, integral_const_mul, integral_const_mul, e2]; ring
    have hH := q.H2 hj
    have hE := q.exp_H hj
    set x := q.H (j+1) with hx
    have hn := q.n1
    have h5 : k ≤ q.b (j+1) * exp (3 * x) / 8 := by
      rw [hk, q.ell_sq hj, ← hx]
      have h6 : exp (3 * x) = exp x * exp x ^ 2 := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
      have h7 : x ≤ exp x := by have := add_one_le_exp x; linarith
      have h8 : (2 * (n:ℝ)) ^ 2 ≤ exp x ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [h6]
      have h9 : x * (2 * (n:ℝ)) ^ 2 ≤ exp x * exp x ^ 2 := mul_le_mul h7 h8 (by positivity) (exp_pos _).le
      have := mul_le_mul_of_nonneg_left h9 (q.bpos (j+1)).le
      linarith
    have h6 : k * ∫ ω, Ψ ω ∂c.Q ≤ q.b (j+1) * exp (-(6 * x)) / 8 := by
      calc _ ≤ k * exp (-(50 * x)) := mul_le_mul_of_nonneg_left a3 hk0
        _ ≤ q.b (j+1) * exp (3 * x) / 8 * exp (-(50 * x)) := mul_le_mul_of_nonneg_right h5 (exp_pos _).le
        _ = q.b (j+1) * exp (3 * x + -(50 * x)) / 8 := by rw [exp_add]; ring
        _ ≤ _ := by
          have := exp_le_exp.2 (by linarith : 3 * x + -(50 * x) ≤ -(6 * x))
          have := mul_le_mul_of_nonneg_left this (q.bpos (j+1)).le
          linarith
    have h7 : q.b j * exp (-(6 * q.H j)) ≤ q.b (j+1) * exp (-(6 * x)) / 128 := by
      rw [q.H_succ j, q.b_succ', ← hx, show -(6 * (x + 1)) = -(6*x) + -6 by ring, exp_add]
      have h8 : exp (-6) ≤ 1 / 64 := by
        rw [exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have h9 : exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
        have := exp_one_gt_d9
        rw [h9]
        calc (64:ℝ) = 2 ^ 6 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      have h9 := mul_le_mul_of_nonneg_left h8 (mul_pos (q.bpos j) (exp_pos (-(6*x)))).le
      linarith
    have h8 : 0 ≤ q.b (j+1) * exp (-(6 * x)) := (mul_pos (q.bpos _) (exp_pos _)).le
    linarith

lemma B_sq' {j : ℕ} (hj : j ≤ q.m) : ∫ ω, c.B j ω ^ 2 ∂c.Q ≤ q.b j := by
  refine (c.B_sq hj).trans (mul_le_of_le_one_right (q.bpos j).le (exp_le_one_iff.2 ?_))
  have := q.H2 hj; linarith

/-- Port sums of the left-over packets. -/
noncomputable def Rv (j : ℕ) (ω : c.Om) (v : Fin n ⊕ Fin n) : ℕ := deg (c.R j ω) v

lemma Rv_loc (j : ℕ) (v) : Loc (q.b j) fun ω => c.Rv j ω v := (c.R_loc j).comp fun a => deg a v

lemma mgf_tot (b : ℕ) : MGF c.Q q.P b (fun e ω => (cnt (sT q) b ω e : ℝ) - b * (c.ν e).real (sT q e))
    (fun e ω => (cnt (sT q) b ω e : ℝ) - b * (c.ν e).real (sT q e)) := by
  have hP : ∀ e, (c.ν e).real (sT q e) ≤ q.P e := fun e => by
    unfold sT; rw [c.hT e]; exact mul_le_of_le_one_left (q.P0 e) q.ρ_lt.le
  exact mgf_cnt c.ν (sT q) (sT q) q.P hP hP b

/-- Lemma R. -/
lemma Rv_sq {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q.m) (v) :
    ∫ ω, (c.Rv j ω v : ℝ) ^ 2 ∂c.Q ≤ 2 ^ 30 * (q.ell j * q.s v) ^ 2 := by
  let D : c.Om → ℝ := fun ω => ∑ e with At v e, ((cnt (sT q) (q.b j) ω e : ℝ) - q.b j * (c.ν e).real (sT q e))
  have hDloc : Loc (q.b j) fun ω => D ω ^ 2 := (c.Ar_loc j).comp fun a =>
    (∑ e with At v e, ((a e : ℝ) - q.b j * (c.ν e).real (sT q e))) ^ 2
  have hD : ∫ ω, D ω ^ 2 ∂c.Q ≤ 4 * q.b j :=
    second_moment (by have := q.b2 j; linarith) (c.mgf_tot (q.b j)) q.P0 _
      (by rw [← deg_eq, q.P1]) (c.int_loc hDloc)
  have hDe : ∀ ω, D ω = (deg (c.Ar j ω) v : ℕ) - q.ρ * q.b j := by
    intro ω
    simp only [D]
    rw [sum_sub_distrib, ← mul_sum]
    have : ∑ e with At v e, (c.ν e).real (sT q e) = q.ρ := by
      have h2 : ∀ e, (c.ν e).real (sT q e) = q.ρ * q.P e := c.hT
      simp_rw [h2]
      rw [← mul_sum, ← deg_eq, q.P1, mul_one]
    rw [this, deg_cast, deg_eq, mul_comm q.ρ]; rfl
  set z := q.ell j * q.s v with hz
  have hz0 : 0 ≤ z := mul_nonneg (q.ell0 _) (q.s0 v)
  have hpt : ∀ ω, (c.Rv j ω v : ℝ) ^ 2 ≤ 3 * D ω ^ 2 + 3 * c.B j ω ^ 2 + 3 * 2 ^ 28 * z ^ 2 := by
    intro ω
    have h2 : ((deg (c.T j ω) v : ℕ) : ℝ) + c.Rv j ω v = (deg (c.Ar j ω) v : ℕ) := by
      have : deg (c.T j ω) v + deg (c.R j ω) v = deg (c.Ar j ω) v := by
        rw [← deg_add]; congr 1; funext e
        have := c.T_le hj ω e; unfold R; omega
      exact_mod_cast this
    have h3 : (c.F j v : ℝ) ≤ (deg (c.T j ω) v : ℕ) + c.B j ω := Bd_port c.hF j hj ω v
    have h4 := c.miss_port h1 hj v
    have h5 : (c.Rv j ω v : ℝ) ≤ D ω + c.B j ω + 2 ^ 14 * z := by rw [hDe]; linarith
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
    nlinarith [sq_nonneg (D ω - c.B j ω), sq_nonneg (D ω - 2 ^ 14 * z), sq_nonneg (c.B j ω - 2 ^ 14 * z)]
  have i1 := c.int_loc hDloc
  have i2 := c.int_loc ((c.B_loc j).comp (· ^ 2))
  have i3 : Integrable (fun ω => 3 * D ω ^ 2 + 3 * c.B j ω ^ 2) c.Q := (i1.const_mul 3).add (i2.const_mul 3)
  have h2 : ∫ ω, (c.Rv j ω v : ℝ) ^ 2 ∂c.Q ≤
      3 * ∫ ω, D ω ^ 2 ∂c.Q + 3 * ∫ ω, c.B j ω ^ 2 ∂c.Q + 3 * 2 ^ 28 * z ^ 2 := by
    refine (integral_mono (c.int_loc ((c.Rv_loc j v).comp fun a : ℕ => (a:ℝ) ^ 2))
      (i3.add (integrable_const _)) hpt).trans (le_of_eq ?_)
    have e3 : ∫ ω, ((fun ω => 3 * D ω ^ 2 + 3 * c.B j ω ^ 2) ω + 3 * 2 ^ 28 * z ^ 2) ∂c.Q = _ :=
      integral_add i3 (integrable_const _)
    have e4 : ∫ ω, (3 * D ω ^ 2 + 3 * c.B j ω ^ 2) ∂c.Q = _ :=
      integral_add (i1.const_mul 3) (i2.const_mul 3)
    refine e3.trans ?_
    rw [e4, integral_const_mul, integral_const_mul]; simp
  have h3 := c.B_sq' hj
  have h4 := q.b_le_ell hj
  have h5 : q.ell j ^ 2 ≤ z ^ 2 := by
    rw [hz, mul_pow]; exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (q.s1 v))
  linarith

/-- Lemma R, first moments. -/
lemma Rv_mean {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q.m) (v) :
    ∫ ω, (c.Rv j ω v : ℝ) ∂c.Q ≤ 2 ^ 15 * (q.ell j * q.s v) := by
  set z := 2 ^ 15 * (q.ell j * q.s v) with hz
  have hz0 : 0 < z := by
    have := q.ell_pos hj; have := q.s1 v; positivity
  have h := c.Rv_sq h1 hj v
  have i0 := c.int_loc ((c.Rv_loc j v).comp fun a : ℕ => (a:ℝ))
  have i2 := c.int_loc ((c.Rv_loc j v).comp fun a : ℕ => (a:ℝ) ^ 2)
  have h2 : ∫ ω, (2 * z) * (c.Rv j ω v : ℝ) ∂c.Q ≤ ∫ ω, ((c.Rv j ω v : ℝ) ^ 2 + z ^ 2) ∂c.Q :=
    integral_mono (i0.const_mul _) (i2.add (integrable_const _)) fun ω => by
      simp only; nlinarith [sq_nonneg ((c.Rv j ω v : ℝ) - z)]
  have e3 : ∫ ω, ((c.Rv j ω v : ℝ) ^ 2 + z ^ 2) ∂c.Q = _ := integral_add i2 (integrable_const _)
  rw [e3, integral_const_mul] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  have h3 : z ^ 2 = 2 ^ 30 * (q.ell j * q.s v) ^ 2 := by rw [hz]; ring
  rw [← h3] at h
  have : 2 * z * ∫ ω, (c.Rv j ω v : ℝ) ∂c.Q ≤ 2 * z * z := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

end Src
end SwitchQ
