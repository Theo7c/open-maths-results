/- Bridges C4 and C5, part 1: exact second moments of quadratic forms in the rows of a uniform
orthogonal matrix (section 1 of C4-C5-PAPER-20261226.md). -/
import B301Sharp.RFour

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### Gaussian quadratic forms -/

lemma diag_two {n : ℕ} (e : Fin n → ℝ) :
    ∫⁻ h, ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 2) ∂gaussN n =
      ENNReal.ofReal (2 * ∑ l, e l ^ 2 + (∑ l, e l) ^ 2) := by
  set t := ∑ l, e l with ht
  have i1 : Integrable (fun h => chaos e h) (gaussN n) := by
    have h := integrable_chaos e 1
    simpa only [pow_one] using h
  have i2 : Integrable (fun h => chaos e h ^ 2) (gaussN n) := integrable_chaos e 2
  have hp : ∀ h : Fin n → ℝ, (∑ l, e l * h l ^ 2) ^ 2 =
      chaos e h ^ 2 + (2 * t * chaos e h + t ^ 2) := by
    intro h
    have e1 : ∑ l, e l * h l ^ 2 = chaos e h + t := by
      rw [ht]
      unfold chaos
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1]
    ring
  have i3 : Integrable (fun h => 2 * t * chaos e h + t ^ 2) (gaussN n) :=
    (i1.const_mul _).add (integrable_const _)
  have hI : Integrable (fun h : Fin n → ℝ => (∑ l, e l * h l ^ 2) ^ 2) (gaussN n) := by
    simp only [hp]
    exact i2.add i3
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun h => sq_nonneg _)]
  congr 1
  have h5 : ∫ _h : Fin n → ℝ, t ^ 2 ∂gaussN n = t ^ 2 := by simp
  simp only [hp]
  rw [integral_add i2 i3, integral_add (i1.const_mul _) (integrable_const _), integral_const_mul,
    h5, (chaos_moments e).1, (chaos_moments e).2.1]
  ring

/-- **Second moment of a Gaussian quadratic form.** -/
theorem quad_two {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) :
    ∫⁻ g, ENNReal.ofReal ((g ⬝ᵥ B *ᵥ g) ^ 2) ∂gaussN n =
      ENNReal.ofReal (2 * ∑ i, ∑ j, B i j ^ 2 + B.trace ^ 2) := by
  have hH : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB
  obtain ⟨P, hP, hP', hBP⟩ := det_diagonalize hH
  set e := hH.eigenvalues with he
  have hd : Pᵀ * B * P = Matrix.diagonal e := by
    have h1 : Pᵀ * (P * Matrix.diagonal e * Pᵀ) * P =
        (Pᵀ * P) * Matrix.diagonal e * (Pᵀ * P) := by
      simp only [Matrix.mul_assoc]
    calc Pᵀ * B * P = Pᵀ * (P * Matrix.diagonal e * Pᵀ) * P := by rw [← hBP]
      _ = Matrix.diagonal e := by rw [h1, hP, Matrix.one_mul, Matrix.mul_one]
  have hs : ∑ l, e l ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
    have h1 := sum_sq_conj hP' B
    rw [hd] at h1
    have h3 : ∑ i, ∑ j, (Matrix.diagonal e : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 =
        ∑ l, e l ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        norm_num
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [← h3, h1]
  have htr : ∑ l, e l = B.trace := by
    have h1 : (Pᵀ * B * P).trace = B.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP', Matrix.one_mul]
    rw [← h1, hd, Matrix.trace_diagonal]
  have hq : ∀ g : Fin n → ℝ, g ⬝ᵥ B *ᵥ g = ∑ l, e l * (Pᵀ *ᵥ g) l ^ 2 := by
    intro g
    have h1 : B *ᵥ g = P *ᵥ (Matrix.diagonal e *ᵥ (Pᵀ *ᵥ g)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hBP]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    unfold dotProduct
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_diagonal]
    ring
  have hU : (Pᵀ)ᵀ * Pᵀ = 1 := by rw [Matrix.transpose_transpose, hP']
  have hm : Measurable fun h : Fin n → ℝ => ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 2) := by
    fun_prop
  have h1 := lintegral_rot hU hm
  calc ∫⁻ g, ENNReal.ofReal ((g ⬝ᵥ B *ᵥ g) ^ 2) ∂gaussN n
      = ∫⁻ g, ENNReal.ofReal ((∑ l, e l * (Pᵀ *ᵥ g) l ^ 2) ^ 2) ∂gaussN n :=
        lintegral_congr fun g => by rw [hq g]
    _ = ∫⁻ h, ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 2) ∂gaussN n := h1
    _ = _ := by rw [diag_two, hs, htr]

/-- `E (∑_{l ∈ I} g_l²)² = n (n + 2)`. -/
lemma gauss_norm_two (I : Finset (Fin d)) :
    ∫⁻ g : Fin d → ℝ, ENNReal.ofReal ((∑ l ∈ I, g l ^ 2) ^ 2) ∂gaussN d =
      ENNReal.ofReal ((I.card : ℝ) * (I.card + 2)) := by
  let e : Fin d → ℝ := fun l => if l ∈ I then 1 else 0
  have h1 : ∀ g : Fin d → ℝ, ∑ l ∈ I, g l ^ 2 = ∑ l, e l * g l ^ 2 := by
    intro g
    simp [e, ite_mul]
  have h2 : ∑ l, e l = I.card := by simp [e]
  have h3 : ∑ l, e l ^ 2 = I.card := by simp [e, ite_pow]
  simp only [h1]
  rw [diag_two, h2, h3]
  congr 1
  ring

/-! ### Dependence on some rows, and exchangeability -/

/-- `Φ` depends only on the rows in `J`. -/
def DepOn (J : Finset (Fin d)) (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ O O' : OGrp d, (∀ i ∈ J, ∀ a, (O : Matrix (Fin d) (Fin d) ℝ) i a =
    (O' : Matrix (Fin d) (Fin d) ℝ) i a) → Φ O = Φ O'

/-- `O Φ(O) Oᵀ`. -/
def cj (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) (O : OGrp d) : Matrix (Fin d) (Fin d) ℝ :=
  (O : Matrix (Fin d) (Fin d) ℝ) * Φ O * (O : Matrix (Fin d) (Fin d) ℝ)ᵀ

lemma cj_apply (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) (O : OGrp d) (k m : Fin d) :
    cj Φ O k m = ∑ a, ∑ b, (O : Matrix (Fin d) (Fin d) ℝ) k a * Φ O a b *
      (O : Matrix (Fin d) (Fin d) ℝ) m b := by
  unfold cj
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma continuous_cj {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ}
    (hc : ∀ a b, Continuous fun O => Φ O a b) (k m : Fin d) :
    Continuous fun O => cj Φ O k m := by
  simp only [cj_apply]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    ((continuous_entry k a).mul (hc a b)).mul (continuous_entry m b)

/-- Swapping two rows in `I` swaps the corresponding values of `x`. -/
def Exch (I : Finset (Fin d)) (x : OGrp d → Fin d → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ O O' : OGrp d, (∀ i j, (O' : Matrix (Fin d) (Fin d) ℝ) i j =
    (O : Matrix (Fin d) (Fin d) ℝ) (Equiv.swap a b i) j) → ∀ k, x O' k = x O (Equiv.swap a b k)

lemma exch_cj {J : Finset (Fin d)} {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ} (hJ : DepOn J Φ) :
    Exch Jᶜ fun O k => cj Φ O k k := by
  intro a ha b hb O O' h k
  have h1 : Φ O' = Φ O := by
    refine hJ _ _ fun i hi c => ?_
    have h2 : i ≠ a := fun e => Finset.mem_compl.1 ha (e ▸ hi)
    have h3 : i ≠ b := fun e => Finset.mem_compl.1 hb (e ▸ hi)
    rw [h, Equiv.swap_apply_of_ne_of_ne h2 h3]
  change cj Φ O' k k = cj Φ O (Equiv.swap a b k) (Equiv.swap a b k)
  rw [cj_apply, cj_apply, h1]
  simp only [h]

lemma swap_int {I : Finset (Fin d)} {x : OGrp d → Fin d → ℝ} (hx : Exch I x) {a b : Fin d}
    (ha : a ∈ I) (hb : b ∈ I) (G : (Fin d → ℝ) → ℝ) :
    ∫ O, G (fun k => x O (Equiv.swap a b k)) ∂haarO d = ∫ O, G (x O) ∂haarO d := by
  obtain ⟨V, hV⟩ := exists_perm (Equiv.swap a b)
  have h := integral_mul_left_eq_self (μ := haarO d) (fun O => G (x O)) V
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun O => ?_)
  exact congrArg G (funext fun k => (hx a ha b hb O (V * O) (hV O) k).symm)

lemma sum_swap (I : Finset (Fin d)) (y : Fin d → ℝ) {a b : Fin d} (ha : a ∈ I) (hb : b ∈ I) :
    ∑ k ∈ I, y (Equiv.swap a b k) = ∑ k ∈ I, y k := by
  have h := sum_swap_diff I (fun _ => 1) y ha hb
  simp only [one_mul, sub_self, zero_mul] at h
  linarith

/-- (i) First moments. -/
lemma exch_first {I : Finset (Fin d)} {x : OGrp d → Fin d → ℝ} (hx : Exch I x)
    (hc : ∀ k, Continuous fun O => x O k) {k : Fin d} (hk : k ∈ I) :
    (I.card : ℝ) * ∫ O, x O k ∂haarO d = ∫ O, ∑ l ∈ I, x O l ∂haarO d := by
  rw [integral_finsetSum _ fun l _ => int_cont (hc l)]
  have h : ∀ l ∈ I, ∫ O, x O l ∂haarO d = ∫ O, x O k ∂haarO d := by
    intro l hl
    have h1 := swap_int hx hk hl (fun v => v l)
    simp only [Equiv.swap_apply_right] at h1
    exact h1.symm
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

lemma exch_mul_sum {I : Finset (Fin d)} {x : OGrp d → Fin d → ℝ} (hx : Exch I x)
    (hc : ∀ k, Continuous fun O => x O k) {a : Fin d} (ha : a ∈ I) :
    (I.card : ℝ) * ∫ O, x O a * ∑ l ∈ I, x O l ∂haarO d =
      ∫ O, (∑ l ∈ I, x O l) ^ 2 ∂haarO d := by
  have cT : Continuous fun O => ∑ l ∈ I, x O l := continuous_finsetSum _ fun l _ => hc l
  have h : ∀ b ∈ I, ∫ O, x O b * ∑ l ∈ I, x O l ∂haarO d =
      ∫ O, x O a * ∑ l ∈ I, x O l ∂haarO d := by
    intro b hb
    have h1 := swap_int hx ha hb (fun v => v b * ∑ l ∈ I, v l)
    have h2 : ∀ O, ∑ l ∈ I, x O (Equiv.swap a b l) = ∑ l ∈ I, x O l := fun O =>
      sum_swap I (x O) ha hb
    simp only [Equiv.swap_apply_right, h2] at h1
    exact h1.symm
  have e : ∀ O, (∑ l ∈ I, x O l) ^ 2 = ∑ b ∈ I, x O b * ∑ l ∈ I, x O l := by
    intro O
    rw [sq, Finset.sum_mul]
  simp only [e]
  have hi : ∀ b ∈ I, Integrable (fun O => x O b * ∑ l ∈ I, x O l) (haarO d) := fun b _ =>
    int_cont ((hc b).mul cT)
  rw [integral_finsetSum _ hi, Finset.sum_congr rfl h,
    Finset.sum_const, nsmul_eq_mul]

/-- (iii) A centred combination is uncorrelated with the sum. -/
lemma exch_cross {I : Finset (Fin d)} {x : OGrp d → Fin d → ℝ} (hx : Exch I x)
    (hc : ∀ k, Continuous fun O => x O k) {c : Fin d → ℝ} (h0 : ∑ k ∈ I, c k = 0) :
    ∫ O, (∑ k ∈ I, c k * x O k) * ∑ l ∈ I, x O l ∂haarO d = 0 := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · simp [hI]
  have hn : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI.card_pos.ne'
  have cT : Continuous fun O => ∑ l ∈ I, x O l := continuous_finsetSum _ fun l _ => hc l
  have e : ∀ O, (∑ k ∈ I, c k * x O k) * ∑ l ∈ I, x O l =
      ∑ k ∈ I, c k * (x O k * ∑ l ∈ I, x O l) := by
    intro O
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  have h1 : ∫ O, (∑ k ∈ I, c k * x O k) * ∑ l ∈ I, x O l ∂haarO d =
      ∑ k ∈ I, c k * ∫ O, x O k * ∑ l ∈ I, x O l ∂haarO d := by
    simp only [e]
    have hi : ∀ k ∈ I, Integrable (fun O => c k * (x O k * ∑ l ∈ I, x O l)) (haarO d) :=
      fun k _ => (int_cont ((hc k).mul cT)).const_mul _
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have h2 : (I.card : ℝ) * ∫ O, (∑ k ∈ I, c k * x O k) * ∑ l ∈ I, x O l ∂haarO d = 0 := by
    rw [h1, Finset.mul_sum]
    have h3 : ∀ k ∈ I, (I.card : ℝ) * (c k * ∫ O, x O k * ∑ l ∈ I, x O l ∂haarO d) =
        c k * ∫ O, (∑ l ∈ I, x O l) ^ 2 ∂haarO d := by
      intro k hk
      rw [← exch_mul_sum hx hc hk]
      ring
    rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, h0, zero_mul]
  exact (mul_eq_zero.1 h2).resolve_left hn

/-- (iii) Second moment of a centred combination. -/
theorem exch_two {I : Finset (Fin d)} {x : OGrp d → Fin d → ℝ} (hx : Exch I x)
    (hc : ∀ k, Continuous fun O => x O k) {c : Fin d → ℝ} (h0 : ∑ k ∈ I, c k = 0) {α : ℝ}
    (hα : ∀ k ∈ I, ∫ O, x O k ^ 2 ∂haarO d = α) :
    (I.card : ℝ) * (I.card - 1) * ∫ O, (∑ k ∈ I, c k * x O k) ^ 2 ∂haarO d =
      (∑ k ∈ I, c k ^ 2) * ((I.card : ℝ) ^ 2 * α - ∫ O, (∑ l ∈ I, x O l) ^ 2 ∂haarO d) := by
  set n : ℝ := (I.card : ℝ) with hn
  set τ : ℝ := ∫ O, (∑ l ∈ I, x O l) ^ 2 ∂haarO d with hτ
  let P : Fin d → Fin d → ℝ := fun a b => ∫ O, x O a * x O b ∂haarO d
  have iP : ∀ a b, Integrable (fun O => x O a * x O b) (haarO d) := fun a b =>
    int_cont ((hc a).mul (hc b))
  have hPa : ∀ a ∈ I, P a a = α := by
    intro a ha
    rw [← hα a ha]
    exact integral_congr_ae (ae_of_all _ fun O => (sq (x O a)).symm)
  have hPs : ∀ a ∈ I, n * ∑ b ∈ I, P a b = τ := by
    intro a ha
    have h1 : ∑ b ∈ I, P a b = ∫ O, x O a * ∑ l ∈ I, x O l ∂haarO d := by
      simp only [Finset.mul_sum]
      exact (integral_finsetSum _ fun b _ => iP a b).symm
    rw [h1]
    exact exch_mul_sum hx hc ha
  have hPc : ∀ a, ∀ b ∈ I, ∀ b' ∈ I, a ≠ b → a ≠ b' → P a b' = P a b := by
    intro a b hb b' hb' h1 h2
    have h := swap_int hx hb hb' (fun v => v a * v b')
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2] at h
    exact h.symm
  have key : ∀ a ∈ I, ∀ b ∈ I, n * (n - 1) * P a b =
      (τ - n * α) + if a = b then n ^ 2 * α - τ else 0 := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, hPa a ha]
      ring
    · rw [if_neg hab, add_zero]
      have h1 : ∑ b' ∈ I, P a b' = α + (n - 1) * P a b := by
        rw [← Finset.add_sum_erase I (fun b' => P a b') ha, hPa a ha]
        have h2 : ∀ b' ∈ I.erase a, P a b' = P a b := fun b' hb' =>
          hPc a b hb b' (Finset.mem_of_mem_erase hb') hab (Finset.ne_of_mem_erase hb').symm
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha,
          Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]
      have h3 := hPs a ha
      rw [h1] at h3
      linear_combination h3
  have hexp : ∫ O, (∑ k ∈ I, c k * x O k) ^ 2 ∂haarO d =
      ∑ a ∈ I, ∑ b ∈ I, c a * c b * P a b := by
    have e : ∀ O, (∑ k ∈ I, c k * x O k) ^ 2 =
        ∑ a ∈ I, ∑ b ∈ I, c a * c b * (x O a * x O b) := by
      intro O
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iP a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (iP a b).const_mul _]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  have hrow : ∀ a ∈ I, n * (n - 1) * ∑ b ∈ I, c a * c b * P a b =
      c a ^ 2 * (n ^ 2 * α - τ) := by
    intro a ha
    have h1 : ∀ b ∈ I, n * (n - 1) * (c a * c b * P a b) =
        c b * (c a * (τ - n * α)) + if a = b then c a * c b * (n ^ 2 * α - τ) else 0 := by
      intro b hb
      have h2 := key a ha b hb
      by_cases hab : a = b
      · rw [if_pos hab] at h2 ⊢
        linear_combination c a * c b * h2
      · rw [if_neg hab] at h2 ⊢
        linear_combination c a * c b * h2
    rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, h0,
      Finset.sum_ite_eq, if_pos ha]
    ring
  rw [hexp, Finset.mul_sum, Finset.sum_congr rfl hrow, ← Finset.sum_mul]

/-! ### Exact second moment under Haar measure -/

/-- (ii) `n (n + 2) E x_k² = E (2 ‖B‖² + T²)`. -/
theorem haar_quad_two (J : Finset (Fin d)) {k : Fin d} (hk : k ∉ J)
    {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ} (hc : ∀ a b, Continuous fun O => Φ O a b)
    (hs : ∀ O, (Φ O)ᵀ = Φ O) (hJ : DepOn J Φ) :
    (Jᶜ.card : ℝ) * (Jᶜ.card + 2) * ∫ O, cj Φ O k k ^ 2 ∂haarO d =
      ∫ O, (2 * ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, cj Φ O l m ^ 2 + (∑ l ∈ Jᶜ, cj Φ O l l) ^ 2) ∂haarO d := by
  let N : OGrp d → Matrix (Fin d) (Fin d) ℝ := fun O =>
    (O : Matrix (Fin d) (Fin d) ℝ) * Φ O * (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
  have hNc : ∀ l m, Continuous fun O => N O l m := by
    intro l m
    have h : (fun O => N O l m) = fun O : OGrp d => ∑ b, (∑ a,
        (O : Matrix (Fin d) (Fin d) ℝ) l a * Φ O a b) * (O : Matrix (Fin d) (Fin d) ℝ) m b := by
      funext O
      simp only [N, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h]
    exact continuous_finsetSum _ fun b _ => (continuous_finsetSum _ fun a _ =>
      (continuous_entry l a).mul (hc a b)).mul (continuous_entry m b)
  let B : OGrp d → Matrix (Fin d) (Fin d) ℝ := fun O =>
    Matrix.of fun l m => if l ∈ J ∨ m ∈ J then 0 else N O l m
  have hBa : ∀ O l m, B O l m = if l ∈ J ∨ m ∈ J then 0 else N O l m := fun _ _ _ => rfl
  have hNs : ∀ O, (N O)ᵀ = N O := by
    intro O
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hs O, Matrix.mul_assoc]
  have hBs : ∀ O, (B O)ᵀ = B O := by
    intro O
    ext l m
    rw [Matrix.transpose_apply, hBa, hBa]
    have h1 : N O m l = N O l m := congrFun (congrFun (hNs O) l) m
    by_cases hl : l ∈ J <;> by_cases hm : m ∈ J <;> simp [hl, hm, h1]
  have hmem : ∀ {l : Fin d}, l ∉ Jᶜ → l ∈ J := fun {l} hl =>
    not_not.1 fun h => hl (Finset.mem_compl.2 h)
  have hBF : ∀ O, ∑ l, ∑ m, B O l m ^ 2 = ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, N O l m ^ 2 := by
    intro O
    have h1 : ∀ l ∉ Jᶜ, ∑ m, B O l m ^ 2 = 0 := fun l hl => Finset.sum_eq_zero fun m _ => by
      rw [hBa, if_pos (Or.inl (hmem hl)), zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ Jᶜ) fun l _ hl => h1 l hl]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h2 : ∀ m ∉ Jᶜ, B O l m ^ 2 = 0 := fun m hm => by
      rw [hBa, if_pos (Or.inr (hmem hm)), zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ Jᶜ) fun m _ hm => h2 m hm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hBa, if_neg (not_or.2 ⟨Finset.mem_compl.1 hl, Finset.mem_compl.1 hm⟩)]
  have hBt : ∀ O, (B O).trace = ∑ l ∈ Jᶜ, N O l l := by
    intro O
    unfold Matrix.trace
    have h1 : ∀ l ∉ Jᶜ, (B O).diag l = 0 := fun l hl => by
      rw [Matrix.diag_apply, hBa, if_pos (Or.inl (hmem hl))]
    rw [← Finset.sum_subset (Finset.subset_univ Jᶜ) fun l _ hl => h1 l hl]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Matrix.diag_apply, hBa,
      if_neg (not_or.2 ⟨Finset.mem_compl.1 hl, Finset.mem_compl.1 hl⟩)]
  -- the masked quadratic form
  have hBq : ∀ O (g : Fin d → ℝ), g ⬝ᵥ B O *ᵥ g = ∑ l, ∑ m,
      (if l ∈ J then 0 else g l) * N O l m * (if m ∈ J then 0 else g m) := by
    intro O g
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hBa]
    by_cases h1 : l ∈ J <;> by_cases h2 : m ∈ J <;> simp [h1, h2, mul_assoc]
  -- one fixed `g`
  have hfix : ∀ g : Fin d → ℝ, ENNReal.ofReal ((∑ l ∈ Jᶜ, g l ^ 2) ^ 2) *
      ∫⁻ O, ENNReal.ofReal (N O k k ^ 2) ∂haarO d =
      ∫⁻ O, ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 2) ∂haarO d := by
    intro g
    let g' : Fin d → ℝ := fun l => if l ∈ J then 0 else g l
    have hsum : ∑ l, g' l ^ 2 = ∑ l ∈ Jᶜ, g l ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ Jᶜ)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        simp only [g', if_neg (Finset.mem_compl.1 hl)]
      · intro l _ hl
        rw [Finset.mem_compl, not_not] at hl
        simp [g', hl]
    obtain ⟨V, hV1, hV2⟩ := exists_row J hk g' fun l hl => by simp [g', hl]
    have h1 := lintegral_mul_left_eq_self (μ := haarO d)
      (fun O : OGrp d => ENNReal.ofReal (N O k k ^ 2)) V
    rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun O => ?_
    have hΦ : Φ (V * O) = Φ O := by
      refine hJ _ _ fun i hi a => ?_
      change ((V : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ)) i a = _
      simp only [Matrix.mul_apply, hV2 i hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have hN : N (V * O) = (V : Matrix (Fin d) (Fin d) ℝ) * N O *
        (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
      change ((V : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ)) * Φ (V * O) *
        ((V : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ))ᵀ = _
      rw [hΦ, Matrix.transpose_mul]
      simp only [N, Matrix.mul_assoc]
    have hG : 0 ≤ ∑ l, g' l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hform : (∑ l ∈ Jᶜ, g l ^ 2) * N (V * O) k k = g ⬝ᵥ B O *ᵥ g := by
      rw [hN, conj_diag, hBq, ← hsum]
      set r := √(∑ l, g' l ^ 2) with hr
      rw [← Real.sq_sqrt hG, ← hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change _ = g' l * N O l m * g' m
      rw [← hV1 l, ← hV1 m]
      ring
    change ENNReal.ofReal ((∑ l ∈ Jᶜ, g l ^ 2) ^ 2) * ENNReal.ofReal (N (V * O) k k ^ 2) = _
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, hform]
  -- average over `g`
  have hNm : ∀ l m, Measurable fun O => N O l m := fun l m => (hNc l m).measurable
  have hmeas : Measurable (Function.uncurry fun (g : Fin d → ℝ) (O : OGrp d) =>
      ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 2)) := by
    have h1 : (Function.uncurry fun (g : Fin d → ℝ) (O : OGrp d) =>
        ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 2)) = fun p : (Fin d → ℝ) × OGrp d =>
        ENNReal.ofReal ((∑ l, ∑ m, (if l ∈ J then 0 else p.1 l) * N p.2 l m *
          (if m ∈ J then 0 else p.1 m)) ^ 2) := by
      funext p
      change ENNReal.ofReal ((p.1 ⬝ᵥ B p.2 *ᵥ p.1) ^ 2) = _
      rw [hBq]
    have h2 : ∀ l : Fin d, Measurable fun p : (Fin d → ℝ) × OGrp d =>
        if l ∈ J then (0 : ℝ) else p.1 l := by
      intro l
      by_cases h : l ∈ J
      · simp only [h, if_true]
        exact measurable_const
      · simp only [h, if_false]
        exact (measurable_pi_apply l).comp measurable_fst
    rw [h1]
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)
    exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun m _ =>
      ((h2 l).mul ((hNm l m).comp measurable_snd)).mul (h2 m)
  set L := ∫⁻ O, ENNReal.ofReal (N O k k ^ 2) ∂haarO d with hL
  have hI : Integrable (fun O => N O k k ^ 2) (haarO d) := int_cont ((hNc k k).pow 2)
  have hLr : L = ENNReal.ofReal (∫ O, N O k k ^ 2 ∂haarO d) :=
    (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun O => sq_nonneg _)).symm
  let K : OGrp d → ℝ := fun O =>
    2 * ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, N O l m ^ 2 + (∑ l ∈ Jᶜ, N O l l) ^ 2
  have cK : Continuous K := (continuous_const.mul (continuous_finsetSum _ fun l _ =>
    continuous_finsetSum _ fun m _ => (hNc l m).pow 2)).add
      ((continuous_finsetSum _ fun l _ => hNc l l).pow 2)
  have hK0 : ∀ O, 0 ≤ K O := fun O => add_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have hq : ∀ O, ∫⁻ g, ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 2) ∂gaussN d = ENNReal.ofReal (K O) := by
    intro O
    rw [quad_two (hBs O), hBF O, hBt O]
  have hsw : ∫⁻ g : Fin d → ℝ, ENNReal.ofReal ((∑ l ∈ Jᶜ, g l ^ 2) ^ 2) * L ∂gaussN d =
      ENNReal.ofReal (∫ O, K O ∂haarO d) := by
    rw [lintegral_congr hfix, lintegral_lintegral_swap hmeas.aemeasurable, lintegral_congr hq]
    exact (ofReal_integral_eq_lintegral_ofReal (int_cont cK) (ae_of_all _ hK0)).symm
  have hLt : L ≠ ∞ := by
    rw [hLr]
    exact ENNReal.ofReal_ne_top
  have hn : (0 : ℝ) ≤ (Jᶜ.card : ℝ) * (Jᶜ.card + 2) := by positivity
  rw [lintegral_mul_const' _ _ hLt, gauss_norm_two, hLr, ← ENNReal.ofReal_mul hn] at hsw
  have h0 : 0 ≤ ∫ O, N O k k ^ 2 ∂haarO d := integral_nonneg fun O => sq_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hn h0) (integral_nonneg hK0)).1 hsw

/-- The combined identity of section 1. -/
theorem lin_two {J : Finset (Fin d)} {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ}
    (hc : ∀ a b, Continuous fun O => Φ O a b) (hs : ∀ O, (Φ O)ᵀ = Φ O) (hJ : DepOn J Φ)
    (hne : Jᶜ.Nonempty) {c : Fin d → ℝ} (h0 : ∑ k ∈ Jᶜ, c k = 0) :
    ((Jᶜ.card : ℝ) + 2) * (Jᶜ.card - 1) * Jᶜ.card *
        ∫ O, (∑ k ∈ Jᶜ, c k * cj Φ O k k) ^ 2 ∂haarO d =
      (∑ k ∈ Jᶜ, c k ^ 2) * (2 * Jᶜ.card * ∫ O, ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, cj Φ O l m ^ 2 ∂haarO d -
        2 * ∫ O, (∑ l ∈ Jᶜ, cj Φ O l l) ^ 2 ∂haarO d) := by
  have hn : (0 : ℝ) < Jᶜ.card := Nat.cast_pos.2 hne.card_pos
  have cc := continuous_cj hc
  set n : ℝ := (Jᶜ.card : ℝ) with hnd
  set β := ∫ O, ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, cj Φ O l m ^ 2 ∂haarO d with hβ
  set τ := ∫ O, (∑ l ∈ Jᶜ, cj Φ O l l) ^ 2 ∂haarO d with hτ
  have h1 : ∀ k ∈ Jᶜ, n * (n + 2) * ∫ O, cj Φ O k k ^ 2 ∂haarO d = 2 * β + τ := by
    intro k hk
    have h := haar_quad_two J (Finset.mem_compl.1 hk) hc hs hJ
    have i1 : Integrable (fun O => 2 * ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, cj Φ O l m ^ 2) (haarO d) :=
      (int_cont (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
        (cc l m).pow 2)).const_mul _
    have i2 : Integrable (fun O => (∑ l ∈ Jᶜ, cj Φ O l l) ^ 2) (haarO d) :=
      int_cont ((continuous_finsetSum _ fun l _ => cc l l).pow 2)
    rw [integral_add i1 i2, integral_const_mul] at h
    exact h
  have hn2 : n * (n + 2) ≠ 0 := by positivity
  have h2 : ∀ k ∈ Jᶜ, ∫ O, cj Φ O k k ^ 2 ∂haarO d = (2 * β + τ) / (n * (n + 2)) := by
    intro k hk
    rw [eq_div_iff hn2, ← h1 k hk]
    ring
  have h3 := exch_two (exch_cj hJ) (fun k => cc k k) h0 h2
  have h4 : (n + 2) * (n ^ 2 * ((2 * β + τ) / (n * (n + 2))) - τ) = 2 * n * β - 2 * τ := by
    have : n + 2 ≠ 0 := by positivity
    have : n ≠ 0 := hn.ne'
    field_simp
    ring
  calc _ = (n + 2) * (n * (n - 1) * ∫ O, (∑ k ∈ Jᶜ, c k * cj Φ O k k) ^ 2 ∂haarO d) := by ring
    _ = (n + 2) * ((∑ k ∈ Jᶜ, c k ^ 2) * (n ^ 2 * ((2 * β + τ) / (n * (n + 2))) - τ)) :=
        congrArg ((n + 2) * ·) h3
    _ = (∑ k ∈ Jᶜ, c k ^ 2) * ((n + 2) * (n ^ 2 * ((2 * β + τ) / (n * (n + 2))) - τ)) := by ring
    _ = _ := by rw [h4]

/-- The norm of `O Φ Oᵀ`, restricted to some rows, is at most that of `Φ`. -/
lemma sum_sq_cj (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) (O : OGrp d) :
    ∑ l, ∑ m, cj Φ O l m ^ 2 = ∑ a, ∑ b, Φ O a b ^ 2 := by
  have hP : (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact ogrp_left O
  have h1 := sum_sq_conj hP (Φ O)
  rw [Matrix.transpose_transpose] at h1
  exact h1

lemma sum_sq_cj_le (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) (O : OGrp d) (I : Finset (Fin d)) :
    ∑ l ∈ I, ∑ m ∈ I, cj Φ O l m ^ 2 ≤ ∑ a, ∑ b, Φ O a b ^ 2 := by
  rw [← sum_sq_cj Φ O]
  refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ I) fun _ _ _ => sq_nonneg _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The trace is preserved. -/
lemma sum_cj (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) (O : OGrp d) :
    ∑ k, cj Φ O k k = (Φ O).trace := by
  change (cj Φ O).trace = _
  unfold cj
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ogrp_left O, Matrix.one_mul]

end B301Sharp

#print axioms B301Sharp.haar_quad_two
#print axioms B301Sharp.lin_two
#print axioms B301Sharp.exch_cross
