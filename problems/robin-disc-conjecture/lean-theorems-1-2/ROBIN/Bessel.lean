import Mathlib
open Set
open scoped Nat Real

/-! `G n t = ∑ (-1)^k t^k / (k! (k+n)!)`, so `J₀(x) = G 0 (x²/4)`, `J₁(x) = (x/2) G 1 (x²/4)`. -/
namespace RobinDisc

noncomputable def gc (n k : ℕ) : ℝ := (-1) ^ k / ((k ! : ℝ) * ((k + n)! : ℝ))
noncomputable def G (n : ℕ) (t : ℝ) : ℝ := ∑' k, gc n k * t ^ k

lemma gc_abs (n k : ℕ) : |gc n k| ≤ 1 / (k ! : ℝ) := by
  have h1 : (0:ℝ) < k ! := by positivity
  have h2 : (1:ℝ) ≤ (k + n)! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [gc, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le h1 (by nlinarith)

lemma gc_succ (n k : ℕ) : gc n (k+1) * (k+1) = - gc (n+1) k := by
  rw [gc, gc, Nat.factorial_succ, show k + 1 + n = k + (n+1) by ring, pow_succ]
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((k + (n+1))! : ℝ) ≠ 0 := by positivity
  have h3 : (k + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

lemma G_summable (n : ℕ) (t : ℝ) : Summable fun k => gc n k * t ^ k := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |gc n k| * |t|^k ≤ 1 / (k ! : ℝ) * |t|^k := by gcongr; exact gc_abs n k
    _ = _ := by ring

lemma G_hasDerivAt (n : ℕ) (t : ℝ) : HasDerivAt (G n) (- G (n+1) t) t := by
  set R := |t| + 1
  have hR : 0 < R := by positivity
  have hs : Summable fun k : ℕ => (k:ℝ) * R^(k-1) / (k ! : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial R).congr fun k => ?_
    rw [Nat.factorial_succ]; push_cast
    have h1 : (k ! : ℝ) ≠ 0 := by positivity
    have h3 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-R) R) (y₀ := t) (y := t)
    (g := fun k x => gc n k * x ^ k) (g' := fun k x => gc n k * (k * x ^ (k-1))) hs isOpen_Ioo
    isPreconnected_Ioo (fun k x _ => (hasDerivAt_pow k x).const_mul _) (fun k x hx => ?_)
    ?_ (G_summable n t) ?_
  · refine h.congr_deriv ?_
    have hs' : Summable fun k : ℕ => gc n k * (k * t ^ (k-1)) := by
      rw [← summable_nat_add_iff 1]
      refine (G_summable (n+1) t).neg.congr fun k => ?_
      have := gc_succ n k
      simp only [Nat.add_sub_cancel]; push_cast; linear_combination -t^k * this
    rw [hs'.tsum_eq_zero_add, G, ← tsum_neg]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun k => ?_
    have := gc_succ n k
    simp only [Nat.add_sub_cancel]; push_cast; linear_combination t^k * this
  · have hx' : |x| ≤ R := (abs_lt.2 hx).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc |gc n k| * (k * |x|^(k-1)) ≤ 1 / (k ! : ℝ) * (k * R^(k-1)) := by
          gcongr; exact gc_abs n k
      _ = _ := by ring
  · exact abs_lt.1 (by simp [R])
  · exact abs_lt.1 (by simp [R])

lemma G_cont (n : ℕ) : Continuous (G n) :=
  continuous_iff_continuousAt.2 fun t => (G_hasDerivAt n t).continuousAt

/-- `J₀ = J₁' + J₁/x` in these terms. -/
lemma G_rec (t : ℝ) : G 0 t = G 1 t - t * G 2 t := by
  have h2 : t * G 2 t = ∑' k, gc 2 k * t ^ (k+1) := by
    rw [G, ← tsum_mul_left]; exact tsum_congr fun k => by ring
  have s2 : Summable fun k => gc 2 k * t ^ (k+1) :=
    ((G_summable 2 t).mul_left t).congr fun k => by ring
  rw [h2, G, G, (G_summable 0 t).tsum_eq_zero_add, (G_summable 1 t).tsum_eq_zero_add, add_sub_assoc,
    ← ((summable_nat_add_iff 1).2 (G_summable 1 t)).tsum_sub s2]
  have e0 : gc 0 0 * t ^ 0 = gc 1 0 * t ^ 0 := by simp [gc]
  rw [e0]
  refine congrArg _ ?_
  · refine tsum_congr fun k => ?_
    have e : gc 0 (k+1) = gc 1 (k+1) - gc 2 k := by
      simp only [gc, add_zero]
      rw [show k + 1 + 1 = k + 2 by ring, Nat.factorial_succ (k+1), Nat.factorial_succ k, pow_succ]
      have h1 : (k ! : ℝ) ≠ 0 := by positivity
      have h3 : (k + 1 : ℝ) ≠ 0 := by positivity
      have h4 : (k + 1 + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [e]; ring

lemma G_zero (n : ℕ) : G n 0 = 1 / (n ! : ℝ) := by
  rw [G, tsum_eq_single 0]
  · simp [gc]
  · intro k hk; simp [hk]

/-- `2 J₁'(x)` at `t = x²/4`. -/
noncomputable def Pf (t : ℝ) : ℝ := 2 * G 0 t - G 1 t

lemma Pf_cont : Continuous Pf := ((G_cont 0).const_mul 2).sub (G_cont 1)

noncomputable def pc (k : ℕ) : ℝ := (2 * k + 1) / ((k ! : ℝ) * ((k + 1)! : ℝ))

lemma pc_pos (k : ℕ) : 0 < pc k := by unfold pc; positivity

lemma pc_tail (k : ℕ) : pc (k + 6) ≤ 13 / 3628800 * (1/2) ^ k := by
  induction k with
  | zero => norm_num [pc, Nat.factorial]
  | succ k ih =>
    have h : pc (k + 1 + 6) ≤ pc (k + 6) * (1/2) := by
      rw [show k + 1 + 6 = (k + 6) + 1 by ring]
      simp only [pc]
      rw [Nat.factorial_succ (k + 6 + 1), Nat.factorial_succ (k + 6)]
      have h1 : (0:ℝ) < ((k + 6)! : ℝ) := by positivity
      push_cast
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : (2 * ((k:ℝ) + 6 + 1) + 1) ≤ (2 * (k + 6) + 1) * (1/2) * ((k + 6 + 1) * (k + 6 + 1 + 1)) := by
        nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
      have h3 : (0:ℝ) ≤ ((k:ℝ) + 6 + 1) * ((k + 6)! : ℝ) * ((k + 6)! : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    calc _ ≤ _ := h
      _ ≤ 13 / 3628800 * (1/2) ^ k * (1/2) := by gcongr
      _ = _ := by ring

/-- Polynomial approximation of `Pf` on `[0,1]`. -/
lemma Pf_approx {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |Pf t - (1 - 3*t/2 + 5*t^2/12 - 7*t^3/144 + t^4/320 - 11*t^5/86400)| ≤ 1/100000 := by
  have hc : ∀ k, 2 * gc 0 k - gc 1 k = (-1) ^ k * pc k := by
    intro k
    simp only [gc, pc, add_zero]
    rw [Nat.factorial_succ]
    have h1 : (k ! : ℝ) ≠ 0 := by positivity
    have h3 : (k + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hs : Summable fun k => (-1) ^ k * pc k * t ^ k :=
    (((G_summable 0 t).mul_left 2).sub (G_summable 1 t)).congr fun k => by rw [← hc]; ring
  have e : Pf t = ∑' k, (-1) ^ k * pc k * t ^ k := by
    rw [Pf, G, G, ← tsum_mul_left, ← ((G_summable 0 t).mul_left 2).tsum_sub (G_summable 1 t)]
    exact tsum_congr fun k => by rw [← hc]; ring
  have e2 : ∑ k ∈ Finset.range 6, (-1) ^ k * pc k * t ^ k =
      1 - 3*t/2 + 5*t^2/12 - 7*t^3/144 + t^4/320 - 11*t^5/86400 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pc, Nat.factorial]
    norm_num; ring
  rw [e, ← hs.sum_add_tsum_nat_add 6, e2, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => 13 / 3628800 * (1/2 : ℝ) ^ k) (13 / 3628800 * 2) :=
    hasSum_geometric_two.mul_left _
  have := tsum_of_norm_bounded hg (f := fun k => (-1) ^ (k+6) * pc (k+6) * t ^ (k+6)) fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pc_pos _), abs_of_nonneg (pow_nonneg h0 _)]
    exact (mul_le_of_le_one_right (pc_pos _).le (pow_le_one₀ h0 h1)).trans (pc_tail k)
  rw [Real.norm_eq_abs] at this
  exact this.trans (by norm_num)

/-- There is a first zero `c` of `Pf`, and it lies in `(0.8471, 0.8479)`. -/
lemma exists_first_zero : ∃ c : ℝ, 0.8471 < c ∧ c < 0.8479 ∧ Pf c = 0 ∧ ∀ t, 0 ≤ t → t < c → 0 < Pf t := by
  have lo : ∀ t : ℝ, 0 ≤ t → t ≤ 0.8471 → 0 < Pf t := by
    intro t h0 h1
    have := (abs_le.1 (Pf_approx h0 (by linarith))).1
    have h2 : 0 ≤ t^2 := sq_nonneg t
    have h3 : 0 ≤ t^3 := by positivity
    have k : (1:ℝ)/50000 ≤ 1 - 3*t/2 + 5*t^2/12 - 7*t^3/144 + t^4/320 - 11*t^5/86400 := by
      set d := 0.8471 - t with hd
      have hd0 : 0 ≤ d := by rw [hd]; linarith
      have ht : t = 0.8471 - d := by rw [hd]; ring
      have hd1 : d ≤ 0.8471 := by linarith
      rw [ht]
      have a2 : 0 ≤ d^2 := sq_nonneg d
      have a3 : 0 ≤ d^3 := by positivity
      have a4 : 0 ≤ d^4 := by positivity
      have a5 : 0 ≤ d^5 := by positivity
      nlinarith
    linarith
  have hi : Pf 0.8479 < 0 := by
    have := (abs_le.1 (Pf_approx (t := 0.8479) (by norm_num) (by norm_num))).2
    norm_num at this ⊢; linarith
  set S := {t : ℝ | 0 ≤ t ∧ Pf t ≤ 0}
  have hS : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    (isClosed_le Pf_cont continuous_const)
  have hb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hm : (0.8479:ℝ) ∈ S := ⟨by norm_num, hi.le⟩
  have hc := hS.csInf_mem ⟨_, hm⟩ hb
  set c := sInf S
  have hlt : ∀ t, 0 ≤ t → t < c → 0 < Pf t := fun t h0 h1 => by
    by_contra h; exact absurd (csInf_le hb ⟨h0, not_lt.1 h⟩) (not_le.2 h1)
  have c1 : 0.8471 < c := by
    by_contra h; exact absurd (lo c hc.1 (not_lt.1 h)) (not_lt.2 hc.2)
  have hz : Pf c = 0 := by
    refine le_antisymm hc.2 ?_
    have hcl : c ∈ closure (Ioo 0 c) := by
      rw [closure_Ioo (by linarith)]; exact ⟨hc.1, le_rfl⟩
    exact closure_minimal (fun t ht => (hlt t ht.1.le ht.2).le)
      (isClosed_le continuous_const Pf_cont) hcl
  refine ⟨c, c1, lt_of_le_of_ne (csInf_le hb hm) fun h => ?_, hz, hlt⟩
  rw [← h, hz] at hi; exact lt_irrefl _ hi

end RobinDisc
