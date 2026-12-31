import SwitchQ.Scales
import SwitchQ.Symbols
import SwitchQ.Dev
import SwitchQ.Hier

/-! # Mark probabilities and integer targets -/

open Finset Real MeasureTheory
open scoped Classical

namespace SwitchQ

variable {n : ℕ}

namespace Par
variable (q : Par n)

/-- The probability that a slot brings a packet of `e` with mark at most `j`. -/
noncomputable def al (j : ℕ) (e : E n) : ℝ :=
  if q.Elig j e then q.ρ * q.P e - ∑ i ∈ Ioc j q.m, 256 * q.ell i * q.p e / q.b i else 0

lemma tail_le {j : ℕ} (hj : j ≤ q.m) (e : E n) :
    ∑ i ∈ Ioc j q.m, 256 * q.ell i * q.p e / q.b i ≤ 768 * q.ell j * q.p e / q.b j := by
  have h := q.sum_ell_div hj le_rfl
  have h1 : 0 ≤ q.ell q.m / q.b q.m := div_nonneg (q.ell0 _) (Nat.cast_nonneg _)
  have e1 : ∑ i ∈ Ioc j q.m, 256 * q.ell i * q.p e / q.b i =
      256 * q.p e * ∑ i ∈ Ioc j q.m, q.ell i / q.b i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1]
  have := mul_le_mul_of_nonneg_left (by linarith : ∑ i ∈ Ioc j q.m, q.ell i / q.b i ≤
    3 * (q.ell j / q.b j)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (q.p0 e))
  refine this.trans (le_of_eq ?_); ring

lemma tail0 (j : ℕ) (e : E n) : 0 ≤ ∑ i ∈ Ioc j q.m, 256 * q.ell i * q.p e / q.b i :=
  sum_nonneg fun i _ => div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (q.ell0 _)) (q.p0 e))
    (Nat.cast_nonneg _)

lemma ρP0 (e : E n) : 0 ≤ q.ρ * q.P e := mul_nonneg q.ρ0.le (q.P0 e)

lemma al_le (j : ℕ) (e : E n) : q.al j e ≤ q.ρ * q.P e := by
  unfold al; split_ifs
  · have := q.tail0 j e; linarith
  · exact q.ρP0 e

lemma al_le_P (j : ℕ) (e : E n) : q.al j e ≤ q.P e :=
  (q.al_le j e).trans (mul_le_of_le_one_left (q.P0 e) q.ρ_lt.le)

/-- What is missed at an eligible level is at most three margins. -/
lemma miss_elig {j : ℕ} (hj : j ≤ q.m) {e : E n} (h : q.Elig j e) :
    q.b j * (q.ρ * q.P e) - 768 * q.ell j * q.p e ≤ q.b j * q.al j e := by
  unfold al; rw [if_pos h]
  have h1 := mul_le_mul_of_nonneg_left (q.tail_le hj e) (q.bpos j).le
  rw [mul_div_cancel₀ _ (q.bpos j).ne'] at h1
  rw [mul_sub]; linarith

lemma lam_le_al {j : ℕ} (hj : j ≤ q.m) {e : E n} (h : q.Elig j e) :
    256 * q.ell j * q.p e ≤ q.b j * q.al j e := by
  have h1 := q.miss_elig hj h
  have h2 := h.small q hj
  have h3 : q.b j * (1 / 2 * q.P e) ≤ q.b j * (q.ρ * q.P e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q.ρ_half (q.P0 e)) (q.bpos j).le
  have h4 : 0 ≤ q.b j * q.P e := mul_nonneg (q.bpos j).le (q.P0 e)
  nlinarith

lemma al0 {j : ℕ} (hj : j ≤ q.m) (e : E n) : 0 ≤ q.al j e := by
  by_cases h : q.Elig j e
  · have h1 := q.lam_le_al hj h
    have h2 : 0 ≤ 256 * q.ell j * q.p e := mul_nonneg (mul_nonneg (by norm_num) (q.ell0 _)) (q.p0 e)
    exact nonneg_of_mul_nonneg_right (h2.trans h1) (q.bpos j)
  · unfold al; rw [if_neg h]

lemma al_step {j : ℕ} (hj : j + 1 ≤ q.m) {e : E n} (h : q.Elig j e) :
    q.b (j + 1) * (q.al (j + 1) e - q.al j e) = 256 * q.ell (j + 1) * q.p e := by
  unfold al
  rw [if_pos h, if_pos (h.succ q hj), ← Finset.sum_Ioc_consecutive _ (Nat.le_succ j) hj, Nat.succ_eq_add_one,
    show Ioc j (j + 1) = {j + 1} by ext; simp, sum_singleton]
  have := (q.bpos (j + 1)).ne'
  generalize ∑ i ∈ Ioc (j + 1) q.m, 256 * q.ell i * q.p e / q.b i = S
  field_simp; ring

/-- The mean number of packets with mark exactly `j + 1` is at least the margin. -/
lemma gap_ge {j : ℕ} (hj : j + 1 ≤ q.m) {e : E n} (h : q.Elig (j + 1) e) :
    256 * q.ell (j + 1) * q.p e ≤ q.b (j + 1) * (q.al (j + 1) e - q.al j e) := by
  by_cases h' : q.Elig j e
  · exact (q.al_step hj h').ge
  · have h1 := q.lam_le_al hj h
    have h2 : q.al j e = 0 := by unfold al; rw [if_neg h']
    rw [h2, sub_zero]; exact h1

lemma al_mono {j : ℕ} (hj : j + 1 ≤ q.m) (e : E n) : q.al j e ≤ q.al (j + 1) e := by
  by_cases h : q.Elig j e
  · have h1 := q.al_step hj h
    have h2 : 0 ≤ 256 * q.ell (j+1) * q.p e := mul_nonneg (mul_nonneg (by norm_num) (q.ell0 _)) (q.p0 e)
    have := nonneg_of_mul_nonneg_right (h2.trans h1.ge) (q.bpos (j+1))
    linarith
  · have h2 : q.al j e = 0 := by unfold al; rw [if_neg h]
    rw [h2]; exact q.al0 hj e

lemma low_of_not {j : ℕ} (h1 : 1 ≤ j) {e : E n} (h : ¬ q.Elig j e) :
    q.k e < 2 ^ 26 * q.H j / q.b j := by
  by_contra hh; exact h ⟨h1, not_lt.1 hh⟩

lemma gap_le {j : ℕ} (h1 : 1 ≤ j) (hj : j + 1 ≤ q.m) (e : E n) :
    q.b (j + 1) * (q.al (j + 1) e - q.al j e) ≤ (2 ^ 14 + 256) * q.ell (j + 1) * q.p e := by
  have hp := q.p0 e
  have hl := q.ell0 (j+1)
  have h0 : 0 ≤ q.ell (j+1) * q.p e := mul_nonneg hl hp
  by_cases h : q.Elig j e
  · rw [q.al_step hj h]; nlinarith
  · have h2 : q.al j e = 0 := by unfold al; rw [if_neg h]
    rw [h2, sub_zero, b_succ']
    have h3 := q.low_small (q.low_of_not h1 h) (by omega)
    have h4 := mul_le_mul_of_nonneg_left (q.al_le_P (j+1) e) (q.bpos j).le
    have h5 := mul_le_mul_of_nonneg_right (q.ell_mono hj) hp
    nlinarith

lemma miss_le {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q.m) (e : E n) :
    q.b j * (q.ρ * q.P e) - q.b j * q.al j e ≤ 2 ^ 13 * q.ell j * q.p e := by
  have h0 : 0 ≤ q.ell j * q.p e := mul_nonneg (q.ell0 _) (q.p0 e)
  by_cases h : q.Elig j e
  · have := q.miss_elig hj h; nlinarith
  · have h2 : q.al j e = 0 := by unfold al; rw [if_neg h]
    have h3 := q.low_small (q.low_of_not h1 h) hj
    have h4 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (q.P0 e) q.ρ_lt.le) (q.bpos j).le
    rw [h2]; linarith

/-- Eligible pairs. -/
noncomputable def TS (j : ℕ) : Finset (E n) := {e | q.Elig j e}
lemma mem_TS (j : ℕ) (e : E n) : e ∈ q.TS j ↔ q.Elig j e := by simp [TS]

/-- The real targets. -/
noncomputable def Mr (j : ℕ) (e : E n) : ℝ := q.b j * q.al j e - 128 * q.ell j * q.p e

lemma exp_H {j : ℕ} (hj : j ≤ q.m) : 7 * (2 * (n:ℝ)) ≤ exp (q.H j) := by
  have h1 := exp_le_exp.2 (q.H_ge hj)
  have hn := q.n1
  have h2 : exp q.L = exp 2 * (2 * n) := by
    unfold L; rw [exp_add, exp_log (by linarith)]
  have h3 : (7:ℝ) ≤ exp 2 := by
    have := exp_one_gt_d9
    have h4 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h4]; nlinarith
  rw [h2] at h1
  nlinarith

end Par

lemma MGF.scale {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {P : ι → ℝ} {b : ℝ}
    {x x' : ι → Ω → ℝ} (h : MGF μ (fun i => b * P i) 1 x x') : MGF μ P b x x' := by
  intro s s' h1 h2 h3
  obtain ⟨a, c⟩ := h s s' h1 h2 h3
  refine ⟨a, c.trans (le_of_eq ?_)⟩
  congr 1
  rw [one_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring

namespace Par
variable (q : Par n)

lemma dev_apply {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q.m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x x' : E n → Ω → ℝ) (hx : MGF μ q.P (q.b j) x x') :
    ∃ Ψ : Ω → ℝ, (∀ ω, 0 ≤ Ψ ω) ∧ Integrable Ψ μ ∧ ∫ ω, Ψ ω ∂μ ≤ exp (-(50 * q.H j)) ∧
      ∀ ω S, |signed lf rt (q.TS j) S (fun e => x e ω) (fun e => x' e ω)| ≤
        q.ell j * (32 + √(Ψ ω) / 4) * ∑ e ∈ q.TS j with Cr lf rt S e, q.p e := by
  have hn := q.hn
  refine deviation (l := lf) (r := rt) (P := q.P) (fun e => by simp) q.P0 (2 * n) (by simp; omega) (by omega)
    ?_ (q.b j) (q.H j) (q.bpos j) (by have := q.H2 hj; linarith) ?_ (q.TS j) ?_ x x' hx
  · simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  · have := q.exp_H hj; have := q.n1; push_cast; linarith
  · intro e; rw [mem_TS]; exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

lemma exists_round {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q.m) : ∃ Mh : E n → ℕ, (∀ e, ¬ q.Elig j e → Mh e = 0) ∧
    ∀ S, |signed lf rt (q.TS j) S (fun e => Mh e - q.Mr j e) (fun e => Mh e - q.Mr j e)| ≤
      33 * q.ell j * ∑ e ∈ q.TS j with Cr lf rt S e, q.p e := by
  let r : E n → ℝ := fun e => if q.Elig j e then q.Mr j e else 0
  have hr0 : ∀ e, 0 ≤ r e := by
    intro e; simp only [r]; split_ifs with h
    · have := q.lam_le_al hj h
      have h2 : 0 ≤ q.ell j * q.p e := mul_nonneg (q.ell0 _) (q.p0 e)
      unfold Mr; linarith
    · exact le_rfl
  have hr1 : ∀ e, r e ≤ q.b j * q.P e := by
    intro e; simp only [r]; split_ifs with h
    · have := mul_le_mul_of_nonneg_left (q.al_le_P j e) (q.bpos j).le
      have h2 : 0 ≤ q.ell j * q.p e := mul_nonneg (q.ell0 _) (q.p0 e)
      unfold Mr; linarith
    · exact mul_nonneg (q.bpos j).le (q.P0 e)
  obtain ⟨ν, hν, h2, -⟩ := exists_symbols 0 (fun _ e => Int.fract (r e)) (fun _ e => Int.fract_nonneg _)
    (fun e => (Int.fract_lt_one _).le) (by omega) 0 (fun _ => le_rfl) (fun e => Int.fract_nonneg _)
  have h2 := fun e => h2 e 0 le_rfl
  have hP : ∀ e, (ν e).real (Mk 0 0) ≤ q.b j * q.P e := fun e => by
    rw [h2]
    refine le_trans ?_ (hr1 e)
    have := Int.floor_nonneg.2 (hr0 e)
    have h3 : (0:ℝ) ≤ ⌊r e⌋ := by exact_mod_cast this
    have := Int.floor_add_fract (r e); linarith
  have hm := (mgf_cnt ν (fun _ => Mk 0 0) (fun _ => Mk 0 0) (fun e => q.b j * q.P e) hP hP 1)
  rw [Nat.cast_one] at hm
  obtain ⟨Ψ, a1, a2, a3, a4⟩ := q.dev_apply h1 hj _ _ _ hm.scale
  obtain ⟨ω, hω⟩ : ∃ ω, Ψ ω ≤ ∫ ω, Ψ ω ∂(Pr ν) := exists_le_integral a2
  have hΨ : √(Ψ ω) ≤ 1 := by
    refine sqrt_le_one.2 (hω.trans (a3.trans (exp_le_one_iff.2 ?_)))
    have := q.H2 hj; linarith
  refine ⟨fun e => if q.Elig j e then ⌊r e⌋₊ + cnt (fun _ => Mk 0 0) 1 ω e else 0, fun e h => if_neg h, fun S => ?_⟩
  have h5 := a4 ω S
  have e1 : signed lf rt (q.TS j) S (fun e => (cnt (fun _ => Mk 0 0) 1 ω e : ℝ) - 1 * (ν e).real (Mk 0 0))
      (fun e => (cnt (fun _ => Mk 0 0) 1 ω e : ℝ) - 1 * (ν e).real (Mk 0 0)) =
      signed lf rt (q.TS j) S
        (fun e => ((if q.Elig j e then ⌊r e⌋₊ + cnt (fun _ => Mk 0 0) 1 ω e else 0 : ℕ) : ℝ) - q.Mr j e)
        (fun e => ((if q.Elig j e then ⌊r e⌋₊ + cnt (fun _ => Mk 0 0) 1 ω e else 0 : ℕ) : ℝ) - q.Mr j e) := by
    have key : ∀ e ∈ q.TS j, (cnt (fun _ => Mk 0 0) 1 ω e : ℝ) - 1 * (ν e).real (Mk 0 0) =
        ((if q.Elig j e then ⌊r e⌋₊ + cnt (fun _ => Mk 0 0) 1 ω e else 0 : ℕ) : ℝ) - q.Mr j e := by
      intro e he
      have he := (q.mem_TS j e).1 he
      rw [if_pos he, h2, one_mul]
      have h3 : r e = q.Mr j e := if_pos he
      have h4 := Int.floor_add_fract (r e)
      have h6 : ((⌊r e⌋₊ : ℕ) : ℝ) = ⌊r e⌋ := natCast_floor_eq_intCast_floor (hr0 e)
      push_cast
      rw [h6, ← h3]; linarith
    rw [signed_eq, signed_eq]
    refine sum_congr rfl fun e he => ?_
    rw [key e (mem_filter.1 he).1]
  rw [← e1]
  refine h5.trans ?_
  have h6 : 0 ≤ ∑ e ∈ q.TS j with Cr lf rt S e, q.p e := sum_nonneg fun e _ => q.p0 e
  refine mul_le_mul_of_nonneg_right ?_ h6
  have := q.ell0 j
  nlinarith

end Par

/-- Everything random or chosen: the law of the symbols and the integer targets. -/
structure Src (q : Par n) (lam : E n → ℝ) where
  ν : E n → Measure (Sym (q.m + 1))
  prob : ∀ e, IsProbabilityMeasure (ν e)
  hA : ∀ e, ∀ j ≤ q.m, (ν e).real (Mk (q.m + 1) j) = q.al j e
  hT : ∀ e, (ν e).real (Mk (q.m + 1) (q.m + 1)) = q.ρ * q.P e
  hR : ∀ e, (ν e).real (Rl (q.m + 1)) = lam e
  Mh : ℕ → E n → ℕ
  Mh0 : ∀ e, Mh 0 e = 0
  Mh_supp : ∀ j, 1 ≤ j → j ≤ q.m → ∀ e, ¬ q.Elig j e → Mh j e = 0
  Mh_cut : ∀ j, 1 ≤ j → j ≤ q.m → ∀ S,
    |signed lf rt (q.TS j) S (fun e => Mh j e - q.Mr j e) (fun e => Mh j e - q.Mr j e)| ≤
      33 * q.ell j * ∑ e ∈ q.TS j with Cr lf rt S e, q.p e

lemma exists_src (q : Par n) (lam : E n → ℝ) (h0 : ∀ e, 0 ≤ lam e) (h1 : ∀ e, lam e ≤ q.ρ * q.P e) :
    Nonempty (Src q lam) := by
  have hP1 : ∀ e, q.ρ * q.P e ≤ 1 := fun e => by
    have := (q.P_le_k e).trans (q.k_le e)
    nlinarith [q.ρ_lt, q.ρ0, q.P0 e]
  obtain ⟨ν, hν, h2, h3⟩ := exists_symbols (q.m + 1) (fun j e => if j ≤ q.m then q.al j e else q.ρ * q.P e)
    (fun j e => by
      split_ifs with h
      · exact q.al0 h e
      · exact q.ρP0 e)
    (fun e => by simpa using hP1 e)
    (fun j hj e => by
      rw [if_pos (by omega)]
      split_ifs with h
      · exact q.al_mono h e
      · exact q.al_le j e) lam h0 (fun e => by simpa using h1 e)
  choose f hf using fun j : {j // 1 ≤ j ∧ j ≤ q.m} => q.exists_round j.2.1 j.2.2
  refine ⟨⟨ν, hν, fun e j hj => ?_, fun e => ?_, h3,
    fun j => if h : 1 ≤ j ∧ j ≤ q.m then f ⟨j, h⟩ else 0, fun e => ?_, fun j a b => ?_, fun j a b => ?_⟩⟩
  · rw [h2 e j (by omega), if_pos hj]
  · rw [h2 e _ le_rfl, if_neg (by omega)]
  · simp
  · simp only [a, b, and_self, dite_true]; exact (hf ⟨j, a, b⟩).1
  · simp only [a, b, and_self, dite_true]; exact (hf ⟨j, a, b⟩).2

namespace Src
variable {q : Par n} {lam : E n → ℝ} (c : Src q lam)

/-- The port targets. -/
noncomputable def F (j : ℕ) (v : Fin n ⊕ Fin n) : ℕ := deg (c.Mh j) v

/-- The targets of the selections. -/
noncomputable def f : ℕ → Fin n ⊕ Fin n → ℕ
  | 0, _ => 0
  | j + 1, v => c.F (j + 1) v - 2 * c.F j v

/-- Sum over the eligible pairs at a port. -/
lemma signed_port (j : ℕ) (z : E n → ℝ) (v : Fin n ⊕ Fin n) :
    |signed lf rt (q.TS j) {v} z z| = |deg (fun e => if q.Elig j e then z e else 0) v| := by
  rw [signed_eq, deg_eq, ← sum_filter]
  rcases v with i | i
  · congr 1
    refine sum_congr (by ext e; simp [Par.TS, Cr, At, and_comm, eq_comm]) fun e he => ?_
    have := (mem_filter.1 (mem_filter.1 he).1).2
    have h : lf e = Sum.inl i := by simpa [At, eq_comm] using this
    simp [h]
  · rw [← abs_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr (by ext e; simp [Par.TS, Cr, At, and_comm, eq_comm]) fun e he => ?_
    simp

lemma port_p (j : ℕ) (v : Fin n ⊕ Fin n) : ∑ e ∈ q.TS j with Cr lf rt {v} e, q.p e =
    deg (fun e => if q.Elig j e then q.p e else 0) v := by
  rw [deg_eq, ← sum_filter]
  rcases v with i | i
  · exact sum_congr (by ext e; simp [Par.TS, Cr, At, and_comm, eq_comm]) fun e he => rfl
  · exact sum_congr (by ext e; simp [Par.TS, Cr, At, and_comm, eq_comm]) fun e he => rfl

/-- The eligible part of `s`. -/
noncomputable def se (q : Par n) (j : ℕ) (v : Fin n ⊕ Fin n) : ℝ :=
  deg (fun e => if q.Elig j e then q.p e else 0) v

lemma F_near {j : ℕ} (hj : j ≤ q.m) (v) :
    |(c.F j v : ℝ) - (q.b j * deg (q.al j) v - 128 * q.ell j * se q j v)| ≤ 33 * q.ell j * se q j v := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · have h2 : ∀ e, ¬ q.Elig 0 e := fun e h => by have := h.1; omega
    have h3 : c.F 0 v = 0 := by unfold F; rw [deg_eq]; exact sum_eq_zero fun e _ => c.Mh0 e
    have h4 : q.al 0 = fun _ => 0 := by funext e; unfold Par.al; rw [if_neg (h2 e)]
    simp [h3, h4, se, h2, deg_eq]
  · have h := c.Mh_cut j h1 hj {v}
    rw [signed_port, port_p] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    unfold F se
    rw [deg_cast, ← deg_mul, ← deg_mul]
    simp only [deg_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with he
    · unfold Par.Mr; ring
    · rw [c.Mh_supp j h1 hj e he]; unfold Par.al; rw [if_neg he]; simp

lemma se0 (j : ℕ) (v) : 0 ≤ se q j v := by
  unfold se; rw [deg_eq]; exact sum_nonneg fun e _ => by split_ifs; exacts [q.p0 e, le_rfl]

lemma se_le (j : ℕ) (v) : se q j v ≤ q.s v :=
  deg_mono (fun e => by split_ifs; exacts [le_rfl, q.p0 e]) v

lemma se_mono {j : ℕ} (hj : j + 1 ≤ q.m) (v) : se q j v ≤ se q (j + 1) v := by
  refine deg_mono (fun e => ?_) v
  by_cases h : q.Elig j e
  · rw [if_pos h, if_pos (h.succ q hj)]
  · rw [if_neg h]; split_ifs; exacts [q.p0 e, le_rfl]

lemma gap_port {j : ℕ} (hj : j + 1 ≤ q.m) (v) : 256 * q.ell (j + 1) * se q (j + 1) v ≤
    q.b (j + 1) * deg (q.al (j + 1)) v - q.b (j + 1) * deg (q.al j) v := by
  unfold se
  rw [← deg_mul, ← deg_mul, ← deg_mul]
  simp only [deg_eq, ← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  split_ifs with h
  · have := q.gap_ge hj h; linarith
  · rw [mul_zero, ← mul_sub]
    exact mul_nonneg (q.bpos _).le (sub_nonneg.2 (q.al_mono hj e))

lemma F_two {j : ℕ} (hj : j + 1 ≤ q.m) (v) : 2 * c.F j v ≤ c.F (j + 1) v := by
  have h1 := abs_le.1 (c.F_near (by omega : j ≤ q.m) v)
  have h2 := abs_le.1 (c.F_near hj v)
  have h3 := gap_port hj v
  have h4 : (q.b (j + 1) : ℝ) * deg (q.al j) v = 2 * (q.b j * deg (q.al j) v) := by rw [q.b_succ']; ring
  have h5 : 0 ≤ q.ell j * se q j v := mul_nonneg (q.ell0 _) (se0 j v)
  have h6 : 0 ≤ q.ell (j+1) * se q (j+1) v := mul_nonneg (q.ell0 _) (se0 _ v)
  have : (2:ℝ) * c.F j v ≤ c.F (j + 1) v := by linarith [h1.2, h2.1]
  exact_mod_cast this

lemma F_succ {j : ℕ} (hj : j < q.m) (v) : c.F (j + 1) v = 2 * c.F j v + c.f (j + 1) v := by
  have := c.F_two hj v
  simp only [f]; omega

lemma deg_al_le (j : ℕ) (v) : deg (q.al j) v ≤ q.ρ := by
  refine (deg_mono (q.al_le j) v).trans ?_
  rw [deg_mul, q.P1, mul_one]

lemma F_le {j : ℕ} (hj : j ≤ q.m) (v) : (c.F j v : ℝ) ≤ q.ρ * q.b j := by
  have h1 := abs_le.1 (c.F_near hj v)
  have h5 : 0 ≤ q.ell j * se q j v := mul_nonneg (q.ell0 _) (se0 j v)
  have := mul_le_mul_of_nonneg_left (deg_al_le (q := q) j v) (q.bpos j).le
  linarith [h1.2]

lemma f_le {j : ℕ} (h1 : 1 ≤ j) (hj : j + 1 ≤ q.m) (v) :
    (c.f (j + 1) v : ℝ) ≤ 2 ^ 15 * (q.ell (j + 1) * q.s v) := by
  have h2 := abs_le.1 (c.F_near (by omega : j ≤ q.m) v)
  have h3 := abs_le.1 (c.F_near hj v)
  have h4 : (q.b (j + 1) : ℝ) * deg (q.al j) v = 2 * (q.b j * deg (q.al j) v) := by rw [q.b_succ']; ring
  have h5 : q.ell j * se q j v ≤ q.ell (j+1) * se q (j+1) v :=
    mul_le_mul (q.ell_mono hj) (se_mono hj v) (se0 _ _) (q.ell0 _)
  have h6 : q.ell (j+1) * se q (j+1) v ≤ q.ell (j+1) * q.s v :=
    mul_le_mul_of_nonneg_left (se_le _ _) (q.ell0 _)
  have h0 : 0 ≤ q.ell (j+1) * se q (j+1) v := mul_nonneg (q.ell0 _) (se0 _ v)
  have h7 : q.b (j + 1) * deg (q.al (j + 1)) v - q.b (j + 1) * deg (q.al j) v ≤
      (2 ^ 14 + 256) * q.ell (j + 1) * q.s v := by
    unfold Par.s
    rw [← deg_mul, ← deg_mul, ← deg_mul]
    simp only [deg_eq, ← sum_sub_distrib]
    refine sum_le_sum fun e _ => ?_
    have := q.gap_le h1 hj e; linarith
  have h8 : (c.F (j+1) v : ℝ) = 2 * c.F j v + c.f (j+1) v := by exact_mod_cast c.F_succ hj v
  linarith [h2.1, h3.2]

lemma miss_port {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q.m) (v) :
    q.ρ * q.b j - c.F j v ≤ 2 ^ 14 * (q.ell j * q.s v) := by
  have h2 := abs_le.1 (c.F_near hj v)
  have h6 : q.ell j * se q j v ≤ q.ell j * q.s v :=
    mul_le_mul_of_nonneg_left (se_le _ _) (q.ell0 _)
  have h7 : q.b j * (q.ρ * deg q.P v) - q.b j * deg (q.al j) v ≤ 2 ^ 13 * q.ell j * q.s v := by
    unfold Par.s
    rw [← deg_mul, ← deg_mul, ← deg_mul, ← deg_mul]
    simp only [deg_eq, ← sum_sub_distrib]
    exact sum_le_sum fun e _ => q.miss_le h1 hj e
  rw [q.P1] at h7
  have h0 : 0 ≤ q.ell j * q.s v := mul_nonneg (q.ell0 _) (q.s0 v)
  linarith [h2.1]

end Src
end SwitchQ
