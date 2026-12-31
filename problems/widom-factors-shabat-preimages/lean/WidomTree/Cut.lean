import WidomJulia.Defs

/-! Cut-off functions, holomorphic in the disc, almost real, equal to `1` to high order at given
points of the circle and small away from them; and the correction factor `exp S` built from them. -/

open Set Filter Topology Polynomial Metric

namespace WidomTree

/-- `exp (-δ² log² (1 - x))`: tends to `0` at `x = 1` faster than any power. -/
noncomputable def cut (δ : ℝ) (x : ℂ) : ℂ := Complex.exp (-(δ * Complex.log (1 - x)) ^ 2)

lemma one_sub_re_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 - x).re := by
  have := (Complex.re_le_norm x).trans_lt hx
  simp; linarith

lemma one_sub_norm_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < ‖1 - x‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have := one_sub_re_pos hx
  rw [h] at this; simp at this

lemma cut_zero (δ : ℝ) : cut δ 0 = 1 := by simp [cut]

lemma cut_diff (δ : ℝ) {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    (h : ∀ z ∈ U, ‖f z‖ < 1) : DifferentiableOn ℂ (fun z => cut δ (f z)) U := by
  unfold cut
  refine DifferentiableOn.cexp (((DifferentiableOn.clog ((differentiableOn_const _).sub hf)
    fun z hz => ?_).const_mul _).pow 2).neg
  exact Or.inl (one_sub_re_pos (h z hz))

lemma log_im_le {x : ℂ} (hx : ‖x‖ < 1) : |(Complex.log (1 - x)).im| ≤ 2 := by
  rw [Complex.log_im]
  refine (Complex.abs_arg_le_pi_div_two_iff.2 (one_sub_re_pos hx).le).trans ?_
  linarith [Real.pi_le_four]

/-- The exponent split into its real leading part and a small rest. -/
lemma cut_split (δ : ℝ) (x : ℂ) : cut δ x =
    (Real.exp (-(δ * (Complex.log (1 - x)).re) ^ 2) : ℝ) * Complex.exp
      (((δ * (Complex.log (1 - x)).im) ^ 2 : ℝ)
        - (2 * (δ * (Complex.log (1 - x)).re) * (δ * (Complex.log (1 - x)).im) : ℝ) * Complex.I) := by
  rw [cut, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im (Complex.log (1 - x))]
  push_cast
  linear_combination (-(δ : ℂ) ^ 2 * ((Complex.log (1 - x)).im : ℂ) ^ 2) * Complex.I_sq

lemma cut_near {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℂ, ‖x‖ < 1 →
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ‖cut δ x - s‖ ≤ η' ∧ (η ≤ ‖1 - x‖ → ‖cut δ x - 1‖ ≤ η') := by
  set Λ := |Real.log η| + 3 with hΛ
  have hΛ0 : 3 ≤ Λ := by simp only [hΛ]; linarith [abs_nonneg (Real.log η)]
  set m := min 1 η' with hm
  have hm0 : 0 < m := lt_min one_pos hη'
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (1 / 8) (min (η' / 36) (m / (2 * Λ ^ 2))) :=
    ⟨_, by positivity, le_rfl⟩
  have d1 : δ ≤ 1 / 8 := hδ.trans (min_le_left _ _)
  have d2 : δ ≤ η' / 36 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : δ ≤ m / (2 * Λ ^ 2) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ0, fun x hx => ⟨Real.exp (-(δ * (Complex.log (1 - x)).re) ^ 2), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity), ?_, fun hfar => ?_⟩⟩
  · set p := (Complex.log (1 - x)).re
    set q := (Complex.log (1 - x)).im
    have hq : |q| ≤ 2 := log_im_le hx
    set y := |δ * p| with hy
    have hy0 : 0 ≤ y := abs_nonneg _
    set w : ℂ := ((δ * q) ^ 2 : ℝ) - (2 * (δ * p) * (δ * q) : ℝ) * Complex.I with hw
    have hdq : |δ * q| ≤ 2 * δ := by rw [abs_mul, abs_of_pos hδ0]; nlinarith
    have hwn : ‖w‖ ≤ 4 * δ * (1 + y) := by
      refine (norm_sub_le _ _).trans ?_
      have h0 : |2 * (δ * p) * (δ * q)| = 2 * y * |δ * q| := by rw [abs_mul, abs_mul 2, abs_two]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, h0]
      have h1 : |δ * q| ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdq 2
      nlinarith [mul_le_mul_of_nonneg_left hdq hy0]
    have he : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
    rw [cut_split]
    change ‖((Real.exp (-(δ * p) ^ 2) : ℝ) : ℂ) * Complex.exp w - ((Real.exp (-(δ * p) ^ 2) : ℝ) : ℂ)‖ ≤ η'
    rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← sq_abs, ← hy]
    have h2 : ‖w‖ ≤ (1 + y) / 2 := hwn.trans (by nlinarith)
    have h3 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have h9 : Real.exp 2 ≤ 9 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith [Real.exp_pos 1]
    calc _ ≤ Real.exp (-y ^ 2) * (‖w‖ * Real.exp ‖w‖) :=
          mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ ≤ Real.exp (-y ^ 2) * ((4 * δ * Real.exp y) * Real.exp ((1 + y) / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hwn.trans ?_) (Real.exp_le_exp.2 h2)
            (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * δ * Real.exp (-y ^ 2 + y + (1 + y) / 2) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ 4 * δ * 9 := by
          refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans h9) (by positivity)
          nlinarith [sq_nonneg (y - 3 / 4)]
      _ ≤ η' := by linarith
  · have hp : |(Complex.log (1 - x)).re| ≤ |Real.log η| + 1 := by
      rw [Complex.log_re, abs_le]
      have h1 := Real.log_le_log hη hfar
      have h2 : ‖1 - x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      have h3 := Real.log_le_sub_one_of_pos (one_sub_norm_pos hx)
      constructor <;> linarith [neg_abs_le (Real.log η), abs_nonneg (Real.log η)]
    have hl : ‖Complex.log (1 - x)‖ ≤ Λ :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [log_im_le hx])
    have hn : ‖-(δ * Complex.log (1 - x)) ^ 2‖ ≤ m / 2 := by
      rw [norm_neg, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      calc (δ * ‖Complex.log (1 - x)‖) ^ 2 ≤ (δ * Λ) ^ 2 := by gcongr
        _ = δ * (δ * Λ ^ 2) := by ring
        _ ≤ 1 * (δ * Λ ^ 2) := by gcongr; linarith
        _ ≤ m / 2 := by
          rw [le_div_iff₀ (by positivity)] at d3; linarith
    have hm1 : m ≤ 1 := min_le_left _ _
    refine (Complex.norm_exp_sub_one_le (hn.trans (by linarith))).trans ?_
    linarith [min_le_right 1 η']

lemma cut_vanish {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖x‖ < 1 → ‖cut δ x‖ ≤ C * ‖1 - x‖ := by
  refine ⟨Real.exp (1 / (4 * δ ^ 2) + 4 * δ ^ 2), (Real.exp_pos _).le, fun x hx => ?_⟩
  have hq := log_im_le hx
  have hp : ‖1 - x‖ = Real.exp (Complex.log (1 - x)).re := by
    rw [Complex.log_re, Real.exp_log (one_sub_norm_pos hx)]
  rw [cut, Complex.norm_exp, hp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set p := (Complex.log (1 - x)).re
  set q := (Complex.log (1 - x)).im with hqd
  have e : (-(δ * Complex.log (1 - x)) ^ 2).re = -δ ^ 2 * p ^ 2 + δ ^ 2 * q ^ 2 := by
    simp [pow_two, p, q]; ring
  rw [e]
  have h1 : q ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
  have h2 : -δ ^ 2 * p ^ 2 - p ≤ 1 / (4 * δ ^ 2) := by
    have h3 : 0 ≤ (δ * p + 1 / (2 * δ)) ^ 2 := sq_nonneg _
    have h4 : (δ * p + 1 / (2 * δ)) ^ 2 = δ ^ 2 * p ^ 2 + p + 1 / (4 * δ ^ 2) := by
      field_simp; ring
    linarith
  nlinarith [sq_nonneg δ]

lemma prod_near {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {e : ℝ} (h1 : e ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) (h : ∀ i ∈ s, ‖a i - b i‖ ≤ e) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (2 ^ s.card - 1) * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hbj := hb j (Finset.mem_insert_self _ _)
    have hj' := h j (Finset.mem_insert_self _ _)
    have hP : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have haj : ‖a j‖ ≤ 2 := by
      have := norm_add_le (a j - b j) (b j)
      rw [sub_add_cancel] at this; linarith
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e1 : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h2 := mul_le_mul haj ih' (norm_nonneg _) (by norm_num)
    have h3 := mul_le_mul hj' hP (norm_nonneg _) ((norm_nonneg _).trans hj')
    rw [pow_succ]; linarith

/-- The combined cut-off function for the points `t = 1 / κ j`. -/
lemma exists_cut {n : ℕ} (κ : Fin n → ℂ) (hκ : ∀ j, ‖κ j‖ = 1) {η η' : ℝ} (hη : 0 < η)
    (hη' : 0 < η') : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖t‖ < 1 → ‖1 - F t‖ ≤ C * ∏ j, ‖1 - κ j * t‖) ∧
      ∀ t, ‖t‖ < 1 → (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ‖F t - s‖ ≤ η') ∧
        ((∀ j, η ≤ ‖1 - κ j * t‖) → ‖F t‖ ≤ η') := by
  have hn : ∀ j t, ‖t‖ < 1 → ‖κ j * t‖ < 1 := fun j t ht => by rwa [norm_mul, hκ, one_mul]
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ min 1 (η' / 2 ^ n) := ⟨_, by positivity, le_rfl⟩
  have he1 : e ≤ 1 := he.trans (min_le_left _ _)
  have he2 : (2 ^ (Finset.univ : Finset (Fin n)).card - 1) * e ≤ η' := by
    have := he.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [Finset.card_univ, Fintype.card_fin]; linarith
  obtain ⟨δ, hδ0, hδ⟩ := cut_near hη he0
  obtain ⟨C, hC0, hC⟩ := cut_vanish hδ0
  refine ⟨fun t => 1 - ∏ j, cut δ (κ j * t), ?_, by simp [cut_zero], ⟨C ^ n, by positivity, ?_⟩, ?_⟩
  · refine (differentiableOn_const _).sub (DifferentiableOn.fun_finsetProd fun j _ => ?_)
    exact cut_diff δ (by fun_prop) fun t ht => hn j t (by simpa using ht)
  · intro t ht
    rw [sub_sub_cancel, norm_prod]
    calc _ ≤ ∏ j, (C * ‖1 - κ j * t‖) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hC _ (hn j t ht)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · intro t ht
    choose s hs0 hs1 hs2 hs3 using fun j => hδ _ (hn j t ht)
    refine ⟨⟨1 - ∏ j, s j, ?_, ?_, ?_⟩, fun hfar => ?_⟩
    · exact sub_nonneg.2 (Finset.prod_le_one₀ (fun j _ => hs0 j) fun j _ => hs1 j)
    · exact sub_le_self _ (Finset.prod_nonneg fun j _ => hs0 j)
    · have := prod_near Finset.univ (fun j => cut δ (κ j * t)) (fun j => (s j : ℂ)) he1
        (fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hs0 j)]; exact hs1 j)
        fun j _ => hs2 j
      push_cast
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact this.trans he2
    · have := prod_near Finset.univ (fun j => cut δ (κ j * t)) (fun _ => 1) he1
        (fun j _ => by simp) fun j _ => hs3 j (hfar j)
      rw [Finset.prod_const_one, norm_sub_rev] at this
      exact this.trans he2

/-- A polynomial taking real values `γ` with `exp (i γ) = z^r` at finitely many points of the
circle, to order `M`. -/
lemma exists_flat (Z : Finset ℂ) (hZ : ∀ z ∈ Z, ‖z‖ = 1) (r : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ L : ℂ[X], ∀ z ∈ Z, ∃ γ : ℝ, Complex.exp (γ * Complex.I) = z ^ r ∧
      (X - C z) ^ M ∣ L - C (γ : ℂ) := by
  classical
  let g : ℂ → ℝ := fun z => r * z.arg
  let l : ℂ → ℂ[X] := fun z => 1 - (1 - Lagrange.basis Z id z ^ M) ^ M
  refine ⟨∑ z ∈ Z, C (g z : ℂ) * l z, fun z hz => ⟨g z, ?_, ?_⟩⟩
  · have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hZ z hz, Complex.ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    rw [← Complex.exp_nat_mul]; congr 1; simp only [g]; push_cast; ring
  · rw [← Finset.add_sum_erase _ _ hz]
    have e : C (g z : ℂ) * l z + ∑ x ∈ Z.erase z, C (g x : ℂ) * l x - C (g z : ℂ)
        = -(C (g z : ℂ) * (1 - Lagrange.basis Z id z ^ M) ^ M)
          + ∑ x ∈ Z.erase z, C (g x : ℂ) * l x := by simp only [l]; ring
    rw [e]
    refine dvd_add (dvd_neg.2 (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd ?_ M) _))
      (Finset.dvd_sum fun x hx => Dvd.dvd.mul_left ?_ _)
    · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_one, eval_pow]
      have := Lagrange.eval_basis_self (v := (id : ℂ → ℂ)) (s := Z) (injOn_id _) hz
      rw [id] at this
      rw [this]; simp
    · have h1 : (X - C z) ∣ Lagrange.basis Z id x := by
        rw [dvd_iff_isRoot, IsRoot.def]
        exact Lagrange.eval_basis_of_ne (v := (id : ℂ → ℂ)) (Finset.ne_of_mem_erase hx) hz
      refine (pow_dvd_pow_of_dvd h1 M).trans ?_
      have := sub_dvd_pow_sub_pow (1 : ℂ[X]) (1 - Lagrange.basis Z id x ^ M) M
      rwa [sub_sub_cancel, one_pow] at this

lemma norm_exp_sub_one_le' (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1

/-- The correction factor `exp S`. -/
theorem exists_corr {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (κ : Fin n → ℂ) (hκ : ∀ j, ‖κ j‖ = 1)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (ball 0 1) ∧ S 0 = 0 ∧
      (∀ v, ‖v‖ < 1 → ‖Complex.exp (S v)‖ ≤ 1 + ε) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ < 1 → ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ ω : ℂ, ω ^ N = 1 →
        ‖ω⁻¹ ^ r * Complex.exp (S (ω * v)) - c‖ ≤ C * ∏ j, ‖1 - κ j * v ^ N‖ := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp N hN0
  have hω1 : ∀ ω : ℂ, ω ^ N = 1 → ‖ω‖ = 1 := fun ω h => Complex.norm_eq_one_of_pow_eq_one h hN0
  -- the nodes
  let Z : Finset ℂ := Finset.univ.biUnion fun j => (nthRoots N (κ j)⁻¹).toFinset
  have hκ0 : ∀ j, κ j ≠ 0 := fun j h => by have := hκ j; rw [h, norm_zero] at this; norm_num at this
  have memZ : ∀ z, z ∈ Z ↔ ∃ j, κ j * z ^ N = 1 := fun z => by
    simp only [Z, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      mem_nthRoots (by omega : 0 < N)]
    exact exists_congr fun j => by
      constructor
      · intro h; rw [h, mul_inv_cancel₀ (hκ0 j)]
      · intro h; exact eq_inv_of_mul_eq_one_right h
  have hZ1 : ∀ z ∈ Z, ‖z‖ = 1 := fun z hz => by
    obtain ⟨j, hj⟩ := (memZ z).1 hz
    have h := congrArg norm hj
    rw [norm_mul, hκ, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).1 h
  have hmu : ∀ j, ∃ μ, κ j * μ ^ N = 1 := fun j => by
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (κ j)⁻¹ (by omega : 0 < N)
    exact ⟨μ, by rw [hμ, mul_inv_cancel₀ (hκ0 j)]⟩
  have hZne : Z.Nonempty := by
    obtain ⟨μ, hμ⟩ := hmu ⟨0, by omega⟩
    exact ⟨μ, (memZ μ).2 ⟨_, hμ⟩⟩
  -- distance to the nearest node controls every factor
  have hnear : ∀ v : ℂ, ∃ z ∈ Z, ∀ j, ‖v - z‖ ^ N ≤ ‖1 - κ j * v ^ N‖ := fun v => by
    obtain ⟨z, hz, hmin⟩ := Z.exists_min_image (fun z => ‖v - z‖) hZne
    refine ⟨z, hz, fun j => ?_⟩
    obtain ⟨μ, hμ⟩ := hmu j
    have e : 1 - κ j * v ^ N = κ j * ∏ ζ ∈ nthRootsFinset N (1 : ℂ), (μ - ζ * v) := by
      rw [← hprim.pow_sub_pow_eq_prod_sub_mul μ v (by omega : 0 < N), mul_sub, hμ]
    have hcd : ‖v - z‖ ^ N = ∏ _ζ ∈ nthRootsFinset N (1 : ℂ), ‖v - z‖ := by
      rw [Finset.prod_const, hprim.card_nthRootsFinset]
    rw [e, norm_mul, hκ, one_mul, norm_prod, hcd]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ζ hζ => ?_
    have hζ1 : ζ ^ N = 1 := (mem_nthRootsFinset (by omega) _).1 hζ
    have hζ0 : ζ ≠ 0 := fun h => by have := hω1 ζ hζ1; rw [h, norm_zero] at this; norm_num at this
    have hm : ζ⁻¹ * μ ∈ Z := (memZ _).2 ⟨j, by rw [mul_pow, inv_pow, hζ1, inv_one, one_mul, hμ]⟩
    refine (hmin _ hm).trans (le_of_eq ?_)
    rw [← one_mul ‖v - _‖, ← hω1 ζ hζ1, ← norm_mul, mul_sub, mul_inv_cancel_left₀ hζ0, norm_sub_rev]
  set M := N * n with hMdef
  have hM : 1 ≤ M := Nat.mul_pos hN hn
  have hnearM : ∀ (v z : ℂ), (∀ j, ‖v - z‖ ^ N ≤ ‖1 - κ j * v ^ N‖) →
      ‖v - z‖ ^ M ≤ ∏ j, ‖1 - κ j * v ^ N‖ := fun v z h => by
    have : ‖v - z‖ ^ M = ∏ _j : Fin n, ‖v - z‖ ^ N := by simp [hMdef, pow_mul]
    rw [this]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => h j
  obtain ⟨L, hL⟩ := exists_flat Z hZ1 r hM
  choose! γ hγ1 hγ2 using hL
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖v‖ ≤ 1 → ‖L.eval v‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (f := fun v => L.eval v) L.continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun v hv => (hB v (by simpa using hv)).trans (le_max_left _ _)⟩
  obtain ⟨C1, hC10, hC1⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ z ∈ Z, ∀ v, ‖v‖ ≤ 1 →
      ‖L.eval v - γ z‖ ≤ C1 * ‖v - z‖ ^ M := by
    have : ∀ z ∈ Z, ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖v‖ ≤ 1 → ‖L.eval v - γ z‖ ≤ K * ‖v - z‖ ^ M := by
      intro z hz
      obtain ⟨q, hq⟩ := hγ2 z hz
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (f := fun v => q.eval v) q.continuous.continuousOn
      refine ⟨max K 0, le_max_right _ _, fun v hv => ?_⟩
      have h := congrArg (eval v) hq
      simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X] at h
      rw [h, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hK v (by simpa using hv)).trans (le_max_left _ _))
        (by positivity)
    choose! K hK0 hK using this
    refine ⟨∑ z ∈ Z, K z, Finset.sum_nonneg hK0, fun z hz v hv => (hK z hz v hv).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hK0 hz) (by positivity)
  -- choice of the cut-off
  set ε' := Real.log (1 + ε) with hε'
  have hε'0 : 0 < ε' := Real.log_pos (by linarith)
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ min 1 (ε' / (2 * (C1 + 1))) := ⟨_, by positivity, le_rfl⟩
  have hσ1 : σ ≤ 1 := hσ.trans (min_le_left _ _)
  have hσ2 : C1 * σ ≤ ε' / 2 := by
    have := hσ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hη'0 : 0 < ε' / (2 * (B + 1)) := by positivity
  have hη'B : ε' / (2 * (B + 1)) * B ≤ ε' / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨F, hFd, hF0, ⟨C2, hC20, hC2⟩, hF⟩ :=
    exists_cut κ hκ (η := σ ^ N) (by positivity) hη'0
  have hvN : ∀ v : ℂ, ‖v‖ < 1 → ‖v ^ N‖ < 1 := fun v hv => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hv hN0
  refine ⟨fun v => (F (v ^ N) * L.eval v) * Complex.I, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.mul_const (DifferentiableOn.mul ?_ L.differentiable.differentiableOn) _
    exact hFd.comp (by fun_prop) fun v hv => by simpa using hvN v (by simpa using hv)
  · simp [zero_pow hN0, hF0]
  · intro v hv
    have key : |(F (v ^ N) * L.eval v).im| ≤ ε' := by
      obtain ⟨⟨s, hs0, hs1, hs⟩, hfar⟩ := hF _ (hvN v hv)
      have hLB := hB v hv.le
      by_cases h : ∀ j, σ ^ N ≤ ‖1 - κ j * v ^ N‖
      · refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul]
        have := mul_le_mul (hfar h) hLB (norm_nonneg _) hη'0.le
        linarith
      · push Not at h
        obtain ⟨j, hj⟩ := h
        obtain ⟨z, hz, hzn⟩ := hnear v
        have hd : ‖v - z‖ < σ := lt_of_pow_lt_pow_left₀ N hσ0.le ((hzn j).trans_lt hj)
        have h1 := hC1 z hz v hv.le
        have h2 : ‖v - z‖ ^ M ≤ σ := by
          refine (pow_le_pow_left₀ (norm_nonneg _) hd.le M).trans ?_
          exact pow_le_of_le_one hσ0.le hσ1 (by omega)
        have e : (F (v ^ N) * L.eval v).im
            = ((F (v ^ N) - s) * L.eval v).im + s * (L.eval v - γ z).im := by
          simp [Complex.mul_im]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        have h3 : |((F (v ^ N) - s) * L.eval v).im| ≤ ε' / 2 := by
          refine (Complex.abs_im_le_norm _).trans ?_
          rw [norm_mul]
          exact (mul_le_mul hs hLB (norm_nonneg _) hη'0.le).trans hη'B
        have h4 : |s * (L.eval v - γ z).im| ≤ ε' / 2 := by
          rw [abs_mul, abs_of_nonneg hs0]
          have h5 := (Complex.abs_im_le_norm (L.eval v - γ z)).trans h1
          have h6 : C1 * ‖v - z‖ ^ M ≤ ε' / 2 :=
            (mul_le_mul_of_nonneg_left h2 hC10).trans hσ2
          have h7 := abs_nonneg (L.eval v - γ z).im
          nlinarith
        linarith
    have e : ((F (v ^ N) * L.eval v) * Complex.I).re = -(F (v ^ N) * L.eval v).im := by simp
    rw [Complex.norm_exp, e, ← Real.exp_log (show (0 : ℝ) < 1 + ε by linarith)]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (F (v ^ N) * L.eval v).im])
  · set D := C1 + C2 * B with hD
    have hD0 : 0 ≤ D := by positivity
    refine ⟨D * Real.exp (D * 2 ^ n), by positivity, fun v hv => ?_⟩
    obtain ⟨z, hz, hzn⟩ := hnear v
    refine ⟨z ^ r, by rw [norm_pow, hZ1 z hz, one_pow], fun ω hω => ?_⟩
    have hωn := hω1 ω hω
    have hω0 : ω ≠ 0 := fun h => by rw [h, norm_zero] at hωn; norm_num at hωn
    obtain ⟨j, hj⟩ := (memZ z).1 hz
    have hωz : ω * z ∈ Z := (memZ _).2 ⟨j, by rw [mul_pow, hω, one_mul, hj]⟩
    have hωv : ‖ω * v‖ ≤ 1 := by rw [norm_mul, hωn, one_mul]; exact hv.le
    set G := ∏ j, ‖1 - κ j * v ^ N‖ with hG
    have hG0 : 0 ≤ G := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hG2 : G ≤ 2 ^ n := by
      calc G ≤ ∏ _j : Fin n, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one, norm_mul, hκ, one_mul]; linarith [hvN v hv]
        _ = _ := by simp
    set w : ℂ := F (v ^ N) * L.eval (ω * v) - γ (ω * z) with hw
    have hwn : ‖w‖ ≤ D * G := by
      have e : w = (L.eval (ω * v) - γ (ω * z)) - (1 - F (v ^ N)) * L.eval (ω * v) := by
        rw [hw]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h1 := hC1 _ hωz _ hωv
      rw [← mul_sub, norm_mul, hωn, one_mul] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hnearM v z hzn) hC10)
      have h3 := mul_le_mul (hC2 _ (hvN v hv)) (hB _ hωv) (norm_nonneg _) (by positivity)
      rw [hD]; nlinarith
    have hpow : (ω * v) ^ N = v ^ N := by rw [mul_pow, hω, one_mul]
    have e : ω⁻¹ ^ r * Complex.exp ((F ((ω * v) ^ N) * L.eval (ω * v)) * Complex.I) - z ^ r
        = z ^ r * (Complex.exp (w * Complex.I) - 1) := by
      have h1 : Complex.exp ((F ((ω * v) ^ N) * L.eval (ω * v)) * Complex.I)
          = (ω * z) ^ r * Complex.exp (w * Complex.I) := by
        rw [← hγ1 _ hωz, ← Complex.exp_add, hpow, hw]; congr 1; ring
      rw [h1, mul_pow, inv_pow]
      have := pow_ne_zero r hω0
      field_simp
    change ‖ω⁻¹ ^ r * Complex.exp ((F ((ω * v) ^ N) * L.eval (ω * v)) * Complex.I) - z ^ r‖ ≤ _
    rw [e, norm_mul, norm_pow, hZ1 z hz, one_pow, one_mul]
    refine (norm_exp_sub_one_le' _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]
    calc ‖w‖ * Real.exp ‖w‖ ≤ (D * G) * Real.exp (D * 2 ^ n) := by
          refine mul_le_mul hwn (Real.exp_le_exp.2 (hwn.trans ?_)) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hG2 hD0
      _ = _ := by ring

end WidomTree
