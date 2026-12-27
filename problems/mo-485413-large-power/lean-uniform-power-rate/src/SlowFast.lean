/-
Steps M10 and M11 (`uniform-power-rate.md`, sections 7.1 and 7.2) for one power `s`, deterministic:
the margin `tr A^s - ‖A^s‖_F²` when the eigenvalues `g_i` split into a slow set `S` (`s ∑_S g_i` small)
and a fast set (`s g_i` large). `slow_fast_margin` is the only statement used later.
-/
import SlowEnergy
import BlockIter
import MiddleMargin

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma corner_apply (S T : Finset (Fin d)) (M : Mat) (i j : Fin d) :
    (cutP S * M * cutP T) i j = if i ∈ S ∧ j ∈ T then M i j else 0 := by
  rw [cutP, cutP, mul_diagonal, diagonal_mul]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ T <;> simp [h1, h2]

lemma frobSq_corner (S T : Finset (Fin d)) (M : Mat) :
    frobSq (cutP S * M * cutP T) = ∑ i ∈ S, ∑ j ∈ T, M i j ^ 2 := by
  classical
  rw [frobSq, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun j hj => by rw [corner_apply, if_pos ⟨hi, hj⟩]
    · intro j _ hj; rw [corner_apply, if_neg (fun h => hj h.2)]; norm_num
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [corner_apply, if_neg (fun h => hi h.1)]; norm_num

lemma trace_corner (S : Finset (Fin d)) (M : Mat) :
    (cutP S * M * cutP S).trace = ∑ i ∈ S, M i i := by
  classical
  rw [trace, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun i hi => by rw [diag_apply, corner_apply, if_pos ⟨hi, hi⟩]
  · intro i _ hi; rw [diag_apply, corner_apply, if_neg (fun h => hi h.1)]

/-- The margin, split at the set `S`. -/
lemma margin_split (S : Finset (Fin d)) (M : Mat) :
    M.trace - frobSq M = (∑ i ∈ S, (1 - M) i i - ∑ i ∈ S, ∑ j ∈ S, (1 - M) i j ^ 2)
      - frobSq (cutP S * M * cutP Sᶜ) - frobSq (cutP Sᶜ * M * cutP S)
      + ((cutP Sᶜ * M * cutP Sᶜ).trace - frobSq (cutP Sᶜ * M * cutP Sᶜ)) := by
  classical
  rw [frobSq_corner, frobSq_corner, frobSq_corner, trace_corner]
  have h1 : M.trace = ∑ i ∈ S, M i i + ∑ i ∈ Sᶜ, M i i := (Finset.sum_add_sum_compl S _).symm
  have h2 : ∀ i, ∑ j, M i j ^ 2 = ∑ j ∈ S, M i j ^ 2 + ∑ j ∈ Sᶜ, M i j ^ 2 := fun i =>
    (Finset.sum_add_sum_compl S _).symm
  have h3 : frobSq M = (∑ i ∈ S, ∑ j ∈ S, M i j ^ 2 + ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j ^ 2)
      + (∑ i ∈ Sᶜ, ∑ j ∈ S, M i j ^ 2 + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, M i j ^ 2) := by
    rw [frobSq, ← Finset.sum_add_sum_compl S]
    simp only [h2, Finset.sum_add_distrib]
  have h4 : ∀ i ∈ S, ∑ j ∈ S, (1 - M) i j ^ 2 = 1 - 2 * M i i + ∑ j ∈ S, M i j ^ 2 := by
    intro i hi
    have e : ∀ j, (1 - M) i j ^ 2 = (if i = j then 1 - 2 * M i i else 0) + M i j ^ 2 := by
      intro j
      rw [Matrix.sub_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi]
  have h5 : ∑ i ∈ S, (1 - M) i i - ∑ i ∈ S, ∑ j ∈ S, (1 - M) i j ^ 2
      = ∑ i ∈ S, M i i - ∑ i ∈ S, ∑ j ∈ S, M i j ^ 2 := by
    rw [Finset.sum_congr rfl h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sub_apply, Matrix.one_apply_eq]; ring
  rw [h5, h1, h3]; ring

lemma frobSq_add_diag (w : Fin d → ℝ) (H : Mat) :
    frobSq (diagonal w + H) = ∑ i, w i ^ 2 + 2 * (H * diagonal w).trace + frobSq H := by
  rw [← frobSq_diag]
  simp only [frobSq_eq_trace, transpose_add, diagonal_transpose, Matrix.add_mul, Matrix.mul_add,
    trace_add]
  have h : (Hᵀ * diagonal w).trace = (H * diagonal w).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, diagonal_transpose, trace_mul_comm]
  rw [h, trace_mul_comm (diagonal w) H]; ring

/-- A diagonal matrix with a small trace norm error. -/
lemma perturbed_diag_margin {w : Fin d → ℝ} {H : Mat} {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hw : ∀ i, |w i| ≤ b) (hH : TrBd H h) :
    ∑ i, (w i - w i ^ 2) - h * (1 + 2 * b + h)
      ≤ (diagonal w + H).trace - frobSq (diagonal w + H) := by
  have h1 := (abs_le.1 (hH.abs_trace_le hh)).1
  have h2 := (le_abs_self _).trans ((hH (diagonal w)).trans
    (mul_le_mul_of_nonneg_left (norm_diag_le hb hw) hh))
  have h3 : frobSq H ≤ h ^ 2 := by
    rw [← fro_sq]; exact pow_le_pow_left₀ (fro_nonneg _) (hH.fro_le hh) 2
  rw [frobSq_add_diag, trace_add, trace_diagonal, Finset.sum_sub_distrib]
  nlinarith

lemma cayS_def (g : ℝ) : cayS g = (1 - g) / (1 + g) := rfl

/-- One positive term, all others at least `-2(2/3)^s`. -/
lemma sum_margin_ge {w : Fin d → ℝ} {g : Fin d → ℝ} {S : Finset (Fin d)} (h0 : ∀ i, 0 ≤ g i)
    (h5 : ∀ i, g i ≤ 5) {s : ℕ} (hw : ∀ i, w i = if i ∈ S then 0 else cayS (g i) ^ s)
    {i₁ : Fin d} (hi : i₁ ∉ S) :
    cayS (g i₁) ^ s - (cayS (g i₁) ^ s) ^ 2 - 2 * d * (2 / 3 : ℝ) ^ s
      ≤ ∑ i, (w i - w i ^ 2) := by
  classical
  have hp : (0 : ℝ) ≤ (2 / 3) ^ s := by positivity
  have hterm : ∀ i, (if i = i₁ then cayS (g i₁) ^ s - (cayS (g i₁) ^ s) ^ 2 else 0)
      - 2 * (2 / 3 : ℝ) ^ s ≤ w i - w i ^ 2 := by
    intro i
    split_ifs with h
    · rw [h, hw, if_neg hi]; linarith
    · rw [hw]
      split_ifs with h'
      · norm_num
      · have := any_term (h0 i) (h5 i) s
        rw [mul_comm 2 s, pow_mul, ← cayS_def] at this
        linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i₁] at this
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  linarith

lemma fast_num {t X ψ Φ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 10) (hX : 0 ≤ X) (hX1 : X ≤ 1 / 100)
    (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 1 / 20) (hΦ : 0 ≤ Φ) (hc : Φ ≤ 1 / 20 ∨ Φ * t ≤ ψ) :
    -(2 * X) - 2 * ψ ≤ t - t ^ 2 - (X + Φ * t) * (1 + 2 * t + (X + Φ * t)) := by
  have hpos : 9 / 10 * t ≤ t - t ^ 2 := by nlinarith
  have h0 : 0 ≤ Φ * t := mul_nonneg hΦ ht
  have key : ∀ u, Φ * t ≤ u → u ≤ 1 / 20 → (X + Φ * t) * (1 + 2 * t + (X + Φ * t)) ≤ (X + u) * 2 :=
    fun u h1 h2 => mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rcases hc with hc | hc
  · have h1 : Φ * t ≤ 1 / 20 * t := mul_le_mul_of_nonneg_right hc ht
    have := key _ h1 (by linarith)
    linarith
  · have := key _ hc hψ1
    linarith

set_option maxHeartbeats 1000000 in
/-- **Steps M10 and M11, deterministic.** `B Bᵀ = diag g`, `A = 1 - 2 B L⁻¹ Bᵀ`, `s = n' + k n` with
`n ≤ n' ≤ 2n`; `S` is the slow set, `g i₁` the smallest eigenvalue outside `S`; `η` bounds
`‖A^m - A₀^m‖₁` for `m = n, n'`. -/
theorem slow_fast_margin {B L : Mat} {M : ℝ} (h : Adm B L M) (hM : 1 ≤ M) {g : Fin d → ℝ}
    (hB : B * Bᵀ = diagonal g) (h5 : ∀ i, g i ≤ 5) {S : Finset (Fin d)} {i₁ : Fin d}
    (hi₁ : i₁ ∉ S) (hmin : ∀ i ∉ S, g i₁ ≤ g i) (hG : g i₁ ≤ 1 / 20)
    {s n n' k : ℕ} (hs : s = n' + k * n) (hn1 : n ≤ n') (hn2 : n' ≤ 2 * n)
    (hnG : 1 ≤ n * g i₁) (hslow : 128 * M ^ 2 * (s * ∑ i ∈ S, g i) ≤ 1)
    (hk : 8704 * M ^ 2 ≤ k) {η κ ψ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 10) (hκ : 0 ≤ κ)
    (hηκ : η ≤ κ * cayS (g i₁) ^ n')
    (d1 : TrBd (cay B L ^ n - diagonal fun i => cayS (g i) ^ n) η)
    (d2 : TrBd (cay B L ^ n' - diagonal fun i => cayS (g i) ^ n') η)
    (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 1 / 20)
    (hcase : (1 + κ) ^ (k + 1) - 1 ≤ 1 / 20 ∨ ((1 + κ) ^ (k + 1) - 1) * cayS (g i₁) ^ s ≤ ψ) :
    s * (∑ i ∈ S, g i) / (16 * M ^ 2) - 2 * d * (2 / 3 : ℝ) ^ s - 2 * ψ
      ≤ (cay B L ^ s).trace - frobSq (cay B L ^ s) := by
  classical
  have hg := g_nonneg hB
  set σ := ∑ i ∈ S, g i with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => hg i
  set A := cay B L with hA
  set a := cayS (g i₁) with ha
  have hA1 : ‖A‖ ≤ 1 := cay_contraction B L h.unit h.form
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hk0 : (8704 : ℝ) ≤ k := le_trans (by linarith) hk
  have hkp : (0 : ℝ) < k := by linarith
  have hkn : (k : ℝ) * n ≤ s := by rw [hs]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n']
  have hsσ : 0 ≤ s * σ := by positivity
  -- the size of one off-diagonal corner
  set x := √(16 * n * σ) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 16 * n * σ := Real.sq_sqrt (by positivity)
  have hkx : k * x ^ 2 ≤ 16 * (s * σ) := by
    rw [hx2]
    calc _ = 16 * ((k * n) * σ) := by ring
      _ ≤ _ := by gcongr
  have hkx1 : 8 * k * x ^ 2 ≤ 1 := by nlinarith
  have hoff : ∀ i j : Fin d, i ≠ j → ∀ m : ℕ, (1 - A ^ m) i j ^ 2 = (A ^ m) i j ^ 2 := by
    intro i j hij m
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij]; ring
  have hne : ∀ i ∈ S, ∀ j ∈ Sᶜ, i ≠ j := fun i hi j hj e =>
    (Finset.mem_compl.1 hj) (e ▸ hi)
  have c1 : ∀ m ≤ 2 * n, fro (cutP S * A ^ m * cutP Sᶜ) ≤ x := by
    intro m hm
    have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
    refine Real.sqrt_le_sqrt ?_
    rw [frobSq_corner]
    calc _ ≤ ∑ i ∈ S, 8 * m * g i := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine le_trans ?_ (loss_row h hB m i)
          rw [← Finset.sum_congr rfl fun j hj => hoff i j (hne i hi j hj) m]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _
      _ = 8 * m * σ := by rw [hσ, Finset.mul_sum]
      _ ≤ 8 * (2 * n) * σ := by gcongr
      _ = _ := by ring
  have c2 : ∀ m ≤ 2 * n, fro (cutP Sᶜ * A ^ m * cutP S) ≤ x := by
    intro m hm
    have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
    refine Real.sqrt_le_sqrt ?_
    rw [frobSq_corner, Finset.sum_comm]
    calc _ ≤ ∑ i ∈ S, 8 * m * g i := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine le_trans ?_ (loss_col h hB m i)
          rw [← Finset.sum_congr rfl fun j hj => hoff j i (hne i hi j hj).symm m]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _
      _ = 8 * m * σ := by rw [hσ, Finset.mul_sum]
      _ ≤ 8 * (2 * n) * σ := by gcongr
      _ = _ := by ring
  -- the fast entries
  have ha0 : 0 < a := cayS_pos (hg i₁) hG
  have ha1 : a ≤ 1 := (cayS_le (hg i₁) (by linarith)).trans (by linarith [hg i₁])
  have hfast : ∀ i ∉ S, |cayS (g i)| ≤ a := fun i hi =>
    (abs_cayS_ratio (hg i₁) hG (hmin i hi) (h5 i)).trans
      (mul_le_of_le_one_right ha0.le (by linarith [hmin i hi]))
  have han : a ^ n ≤ 2 / 5 := by
    have e1 : a ≤ Real.exp (-(g i₁)) :=
      (cayS_le (hg i₁) (by linarith)).trans (by linarith [Real.add_one_le_exp (-(g i₁))])
    calc a ^ n ≤ Real.exp (-(g i₁)) ^ n := by gcongr
      _ = Real.exp (-(n * g i₁)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 / 5 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
  have hann : a ^ n' ≤ a ^ n := pow_le_pow_of_le_one ha0.le ha1 hn1
  set y : ℕ → Fin d → ℝ := fun m i => if i ∈ S then 0 else cayS (g i) ^ m with hy
  have hyb : ∀ m i, |y m i| ≤ a ^ m := by
    intro m i
    simp only [hy]
    split_ifs with hi
    · rw [abs_zero]; positivity
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfast i hi) m
  have dcut : ∀ m : ℕ, TrBd (A ^ m - diagonal fun i => cayS (g i) ^ m) η →
      TrBd (cutP Sᶜ * A ^ m * cutP Sᶜ - diagonal (y m)) η := by
    intro m hm
    have e : cutP Sᶜ * A ^ m * cutP Sᶜ - diagonal (y m)
        = cutP Sᶜ * (A ^ m - diagonal fun i => cayS (g i) ^ m) * cutP Sᶜ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      rw [cutP, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; by_cases hi : i ∈ S <;> simp [hy, hi]
    rw [e]
    refine ((hm.mul_left hη _).mul_right (by positivity) _).mono ?_
    calc _ ≤ 1 * (1 * η) := by
          refine mul_le_mul (norm_cutP_le _) ?_ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right (norm_cutP_le _) hη
      _ = η := by ring
  have hhalf : ∀ m : ℕ, a ^ m ≤ 2 / 5 → TrBd (A ^ m - diagonal fun i => cayS (g i) ^ m) η →
      ‖cutP Sᶜ * A ^ m * cutP Sᶜ‖ ≤ 1 / 2 := by
    intro m hm hm2
    have e1 := (norm_le_fro _).trans ((dcut m hm2).fro_le hη)
    have e2 : ‖(diagonal (y m) : Mat)‖ ≤ a ^ m := norm_diag_le (by positivity) (hyb m)
    have e3 := norm_add_le (cutP Sᶜ * A ^ m * cutP Sᶜ - diagonal (y m)) (diagonal (y m))
    rw [sub_add_cancel] at e3
    linarith
  -- iterate
  set R : ℕ → Mat := fun m => A ^ (n' + m * n) with hR
  have hR0 : R 0 = A ^ n' := by simp [hR]
  have hRk : R k = A ^ s := by rw [hR, hs]
  have hl : ∀ m, R (m + 1) = A ^ n * R m := fun m => by
    simp only [hR]; rw [← pow_add]; congr 1; ring
  have hr : ∀ m, R (m + 1) = R m * A ^ n := fun m => by
    simp only [hR]; rw [← pow_add]; congr 1; ring
  have hcor := corners_iterate hx0 hl hr (norm_pow_le_one' hA1 n) (c1 n (by omega))
    (c2 n (by omega)) (by rw [hR0]; exact c1 n' hn2) (by rw [hR0]; exact c2 n' hn2)
    (hhalf n han d1) (by rw [hR0]; exact hhalf n' (hann.trans han) d2) hkx1
  obtain ⟨E, G, e, hE, hGG⟩ := fast_iterate hx0 hl (c2 n (by omega)) (hhalf n han d1)
    (y := y n) (z := y n') hη hκ (by positivity : 0 ≤ a ^ n) (by positivity : 0 ≤ a ^ n')
    (hηκ.trans (by gcongr)) hηκ (hyb n) (hyb n') (dcut n d1) (by rw [hR0]; exact dcut n' d2)
    (fun m hm => (hcor m hm).1) k le_rfl
  obtain ⟨p1, p2⟩ := hcor k le_rfl
  rw [hRk] at e p1 p2
  have hw : ∀ i, y n i ^ k * y n' i = if i ∈ S then 0 else cayS (g i) ^ s := by
    intro i
    simp only [hy]
    split_ifs with hi
    · ring
    · rw [← pow_mul, ← pow_add, hs]; congr 1; ring
  have hbs : a ^ n' * (a ^ n) ^ k = a ^ s := by
    rw [← pow_mul, ← pow_add, hs]; congr 1; ring
  rw [hbs] at hGG
  set Φ := (1 + κ) ^ (k + 1) - 1 with hΦ
  have hΦ0 : 0 ≤ Φ := sub_nonneg.2 (one_le_pow₀ (by linarith))
  have has0 : 0 ≤ a ^ s := by positivity
  have has : a ^ s ≤ 1 / 10 := by
    rw [← hbs]
    have hk3 : 3 ≤ k := by exact_mod_cast (by linarith : (3 : ℝ) ≤ k)
    calc _ ≤ 2 / 5 * (2 / 5 : ℝ) ^ k := by gcongr; exact hann.trans han
      _ ≤ 2 / 5 * (2 / 5 : ℝ) ^ 3 := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
      _ ≤ _ := by norm_num
  have hwb : ∀ i, |y n i ^ k * y n' i| ≤ a ^ s := fun i => by
    rw [abs_mul, abs_pow, ← hbs, mul_comm]
    exact mul_le_mul (hyb n' i) (pow_le_pow_left₀ (abs_nonneg _) (hyb n i) k) (by positivity)
      (by positivity)
  have hx28 : 8 * x ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg x]
  have hsum := sum_margin_ge hg h5 hw hi₁
  have hfm := perturbed_diag_margin (h := 8 * x ^ 2 + Φ * a ^ s) has0 (by positivity) hwb
    (hE.add hGG)
  rw [show ((diagonal fun i => y n i ^ k * y n' i) + (E + G) : Mat) = cutP Sᶜ * A ^ s * cutP Sᶜ from by
    rw [e, add_assoc]] at hfm
  have hx2' := sq_nonneg x
  have hfastm : -(16 * x ^ 2) - 2 * ψ - 2 * d * (2 / 3 : ℝ) ^ s
      ≤ (cutP Sᶜ * A ^ s * cutP Sᶜ).trace - frobSq (cutP Sᶜ * A ^ s * cutP Sᶜ) := by
    have h1 := fast_num has0 has (by positivity : 0 ≤ 8 * x ^ 2) hx28 hψ hψ1 hΦ0 hcase
    linarith
  -- the slow corner
  have hslow1 : s * σ / (4 * M ^ 2) ≤ ∑ i ∈ S, (1 - A ^ s) i i := by
    rw [hσ, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => loss_diag_ge h (by linarith) hB ?_
    have h1 : g i ≤ σ := Finset.single_le_sum (fun j _ => hg j) hi
    have h2 : (s : ℝ) * g i ≤ s * σ := by gcongr
    nlinarith
  have hslow2 : ∑ i ∈ S, ∑ j ∈ S, (1 - A ^ s) i j ^ 2 ≤ 16 * (s * σ) ^ 2 := by
    calc _ ≤ ∑ i ∈ S, ∑ j ∈ S, 16 * (s : ℝ) ^ 2 * (g i * g j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => loss_entry_sq h hB s i j
      _ = 16 * (s : ℝ) ^ 2 * (σ * σ) := by
          rw [hσ, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = _ := by ring
  have hp1 : frobSq (cutP S * A ^ s * cutP Sᶜ) ≤ 9 * x ^ 2 := by
    rw [← fro_sq]
    exact (pow_le_pow_left₀ (fro_nonneg _) p1 2).trans (le_of_eq (by ring))
  have hp2 : frobSq (cutP Sᶜ * A ^ s * cutP S) ≤ 9 * x ^ 2 := by
    rw [← fro_sq]
    exact (pow_le_pow_left₀ (fro_nonneg _) p2 2).trans (le_of_eq (by ring))
  rw [margin_split S]
  have hMp : 0 < M ^ 2 := by linarith
  set T := s * σ / (16 * M ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have eT : s * σ = 16 * M ^ 2 * T := by rw [hT]; field_simp
  have t1 : s * σ / (4 * M ^ 2) = 4 * T := by rw [hT]; ring
  have t2 : 16 * (s * σ) ^ 2 ≤ 2 * T := by
    calc 16 * (s * σ) ^ 2 = (128 * M ^ 2 * (s * σ)) * (2 * T) := by rw [eT]; ring
      _ ≤ 1 * (2 * T) := by gcongr
      _ = _ := one_mul _
  have t3 : 34 * x ^ 2 ≤ T := by
    refine le_of_mul_le_mul_left ?_ hkp
    calc k * (34 * x ^ 2) = 34 * (k * x ^ 2) := by ring
      _ ≤ 34 * (16 * (s * σ)) := by gcongr
      _ = 8704 * M ^ 2 * T := by rw [eT]; ring
      _ ≤ _ := by gcongr
  rw [t1] at hslow1
  linarith

end B301

#print axioms B301.slow_fast_margin
