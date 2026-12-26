import RitzThree.EndVectors
import RitzThree.SignTwo
import RitzThree.TwoSphere

/-!
The vectors for `(+,-,+)` with arbitrary `i < j < l`, from the two-sphere theorem. Compared with
`end_vectors` the vector `y` is found and not given, and `u` lies in `low f (l + 1)`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. The two polynomial vectors -/

/-- The inverse of the cosine matrix. -/
def ci {k : ℕ} (c : Fin k → ℝ) : Mat k k := lkD fun a => (c a)⁻¹

theorem c_ci {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (v : Fin k → ℂ) :
    lkD c *ᵥ (ci c *ᵥ v) = v := by
  have h : lkD c * ci c = 1 := by
    unfold ci
    rw [lkD_mul]
    exact lkD_one _ fun a => mul_inv_cancel₀ (hpos a).ne'
  rw [mulVec_mulVec, h, one_mulVec]

def den {k : ℕ} (c : Fin k → ℝ) (x y : Fin k → ℂ) : ℂ :=
  ip y y - ip (lkD c *ᵥ y) x * ip x (ci c *ᵥ y)

/-- The direction of `u'`: odd in `w`, even in `y`. -/
def vecA {k : ℕ} (c : Fin k → ℝ) (x y w : Fin k → ℂ) : Fin k → ℂ :=
  den c x y • (ci c *ᵥ w) - (ip y y * ip x (ci c *ᵥ w)) • x +
    (ip (lkD c *ᵥ y) x * ip x (ci c *ᵥ w)) • (ci c *ᵥ y)

/-- The direction of `u`: odd in `y`, even in `w`. -/
def vecB {k : ℕ} (c : Fin k → ℝ) (x y w : Fin k → ℂ) : Fin k → ℂ :=
  ip (vecA c x y w) (vecA c x y w) • ((ci c *ᵥ y) - ip x (ci c *ᵥ y) • x) -
    ip (vecA c x y w) (ci c *ᵥ y) • vecA c x y w

theorem ip_neg_right {k : ℕ} (u v : Fin k → ℂ) : ip u (-v) = -ip u v := dotProduct_neg _ _

theorem ip_neg_left {k : ℕ} (u v : Fin k → ℂ) : ip (-u) v = -ip u v := by
  unfold ip
  rw [star_neg, neg_dotProduct]

theorem den_neg {k : ℕ} (c : Fin k → ℝ) (x y : Fin k → ℂ) : den c x (-y) = den c x y := by
  unfold den
  rw [mulVec_neg, mulVec_neg, ip_neg_right, ip_neg_left, ip_neg_left, ip_neg_right, neg_neg,
    neg_mul_neg]

theorem vecA_neg_y {k : ℕ} (c : Fin k → ℝ) (x y w : Fin k → ℂ) :
    vecA c x (-y) w = vecA c x y w := by
  unfold vecA
  rw [den_neg, mulVec_neg, mulVec_neg, ip_neg_right, ip_neg_left, ip_neg_left, neg_neg, neg_mul,
    neg_smul, smul_neg, neg_neg]

theorem vecA_neg_w {k : ℕ} (c : Fin k → ℝ) (x y w : Fin k → ℂ) :
    vecA c x y (-w) = -vecA c x y w := by
  unfold vecA
  rw [mulVec_neg, ip_neg_right, mul_neg, mul_neg, neg_smul, neg_smul, smul_neg]
  abel

theorem vecB_neg_y {k : ℕ} (c : Fin k → ℝ) (x y w : Fin k → ℂ) :
    vecB c x (-y) w = -vecB c x y w := by
  unfold vecB
  rw [vecA_neg_y, mulVec_neg, ip_neg_right, ip_neg_right, neg_smul, neg_smul, ← neg_sub_neg,
    smul_sub, smul_sub, smul_neg, smul_neg]
  abel_nf

theorem vecB_neg_w {k : ℕ} (c : Fin k → ℝ) (x y w : Fin k → ℂ) :
    vecB c x y (-w) = vecB c x y w := by
  unfold vecB
  rw [vecA_neg_w, ip_neg_left, ip_neg_left, ip_neg_right, neg_neg, neg_smul, smul_neg, neg_neg]

theorem ip_cont {k : ℕ} {T : Type*} [TopologicalSpace T] {u v : T → Fin k → ℂ}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun t => ip (u t) (v t) := by
  show Continuous fun t => ∑ a, star (u t a) * v t a
  exact continuous_finsetSum _ fun a _ =>
    ((continuous_apply a).comp hu).star.mul ((continuous_apply a).comp hv)

theorem vecA_cont {k : ℕ} (c : Fin k → ℝ) (x : Fin k → ℂ) {T : Type*} [TopologicalSpace T]
    {y w : T → Fin k → ℂ} (hy : Continuous y) (hw : Continuous w) :
    Continuous fun t => vecA c x (y t) (w t) := by
  have h1 : Continuous fun t => lkD c *ᵥ y t := Continuous.matrix_mulVec continuous_const hy
  have h2 : Continuous fun t => ci c *ᵥ y t := Continuous.matrix_mulVec continuous_const hy
  have h3 : Continuous fun t => ci c *ᵥ w t := Continuous.matrix_mulVec continuous_const hw
  have h4 := ip_cont hy hy
  have h5 := ip_cont h1 (continuous_const (y := x))
  have h6 := ip_cont (continuous_const (y := x)) h2
  have h7 := ip_cont (continuous_const (y := x)) h3
  unfold vecA den
  exact (((h4.sub (h5.mul h6)).smul h3).sub ((h4.mul h7).smul continuous_const)).add
    ((h5.mul h7).smul h2)

theorem vecB_cont {k : ℕ} (c : Fin k → ℝ) (x : Fin k → ℂ) {T : Type*} [TopologicalSpace T]
    {y w : T → Fin k → ℂ} (hy : Continuous y) (hw : Continuous w) :
    Continuous fun t => vecB c x (y t) (w t) := by
  have h1 := vecA_cont c x hy hw
  have h2 : Continuous fun t => ci c *ᵥ y t := Continuous.matrix_mulVec continuous_const hy
  have h6 := ip_cont (continuous_const (y := x)) h2
  unfold vecB
  exact ((ip_cont h1 h1).smul (h2.sub (h6.smul continuous_const))).sub ((ip_cont h1 h2).smul h1)

/-! ## 2. Their properties -/

theorem c_vecA {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (x y w : Fin k → ℂ) :
    lkD c *ᵥ vecA c x y w = den c x y • w - (ip y y * ip x (ci c *ᵥ w)) • (lkD c *ᵥ x) +
      (ip (lkD c *ᵥ y) x * ip x (ci c *ᵥ w)) • y := by
  unfold vecA
  rw [mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_smul, c_ci c hpos, c_ci c hpos]

theorem c_vecB {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (x y w : Fin k → ℂ) :
    lkD c *ᵥ vecB c x y w =
      ip (vecA c x y w) (vecA c x y w) • (y - ip x (ci c *ᵥ y) • (lkD c *ᵥ x)) -
        ip (vecA c x y w) (ci c *ᵥ y) • (lkD c *ᵥ vecA c x y w) := by
  unfold vecB
  rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_sub, mulVec_smul, c_ci c hpos]

theorem mid_core {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (x y w : Fin k → ℂ)
    (hx : ip x x = 1) (hyw : ip y w = 0) (hxw : ip (lkD c *ᵥ x) w = 0) (hw : w ≠ 0)
    (hA : ∀ s : ℂ, y ≠ s • (lkD c *ᵥ x)) (hD : den c x y ≠ 0) :
    vecA c x y w ≠ 0 ∧ vecB c x y w ≠ 0 ∧ ip x (vecA c x y w) = 0 ∧
      ip (lkD c *ᵥ y) (vecA c x y w) = 0 ∧ ip x (vecB c x y w) = 0 ∧
      ip (vecA c x y w) (vecB c x y w) = 0 := by
  have hne : ∀ v : Fin k → ℂ, v ≠ 0 → ip v v ≠ 0 := by
    intro v hv h
    have h1 := sp_dot_pos v hv
    have h2 : star v ⬝ᵥ v = 0 := h
    rw [h2, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  have hwA : ip w (lkD c *ᵥ vecA c x y w) = den c x y * ip w w := by
    rw [c_vecA c hpos, ip_add, ip_sub_smul, ip_smul_right, ip_smul_right, ip_symm_zero hyw,
      ip_symm_zero hxw, mul_zero, mul_zero, sub_zero, add_zero]
  have a0 : vecA c x y w ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at hwA
    exact mul_ne_zero hD (hne w hw) (hwA.symm.trans (dotProduct_zero _))
  have a1 : ip x (vecA c x y w) = 0 := by
    unfold vecA
    rw [ip_add, ip_sub_smul, ip_smul_right, ip_smul_right, hx]
    unfold den
    ring
  have a2 : ip (lkD c *ᵥ y) (vecA c x y w) = 0 := by
    have h1 : ip (lkD c *ᵥ y) (ci c *ᵥ w) = 0 := by rw [ip_diag, c_ci c hpos, hyw]
    have h2 : ip (lkD c *ᵥ y) (ci c *ᵥ y) = ip y y := by rw [ip_diag, c_ci c hpos]
    unfold vecA
    rw [ip_add, ip_sub_smul, ip_smul_right, ip_smul_right, h1, h2]
    ring
  have hwB : ip w (lkD c *ᵥ vecB c x y w) =
      -(ip (vecA c x y w) (ci c *ᵥ y) * (den c x y * ip w w)) := by
    rw [c_vecB c hpos, ip_sub_smul, ip_smul_right, ip_sub_smul, hwA, ip_symm_zero hyw,
      ip_symm_zero hxw]
    ring
  refine ⟨a0, fun h => ?_, a1, a2, ?_, ?_⟩
  · rw [h, mulVec_zero] at hwB
    have h1 : ip w (0 : Fin k → ℂ) = 0 := dotProduct_zero _
    rw [h1] at hwB
    have h2 : ip (vecA c x y w) (ci c *ᵥ y) = 0 :=
      (mul_eq_zero.1 (neg_eq_zero.1 hwB.symm)).resolve_right (mul_ne_zero hD (hne w hw))
    have h3 := c_vecB c hpos x y w
    rw [h, mulVec_zero, h2, zero_smul, sub_zero] at h3
    exact hA _ (sub_eq_zero.1 ((smul_eq_zero.1 h3.symm).resolve_left (hne _ a0)))
  · unfold vecB
    rw [ip_sub_smul, ip_smul_right, ip_sub_smul, a1, hx]
    ring
  · unfold vecB
    rw [ip_sub_smul, ip_smul_right, ip_sub_smul, ip_symm_zero a1]
    ring

/-- `y` is far from `C x`. -/
theorem far_sep {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (c0 : ℝ) (hc : ∀ i, c0 ≤ c i)
    (x y : Fin k → ℂ) (t : ℝ) (ht : 0 < t) (hx : ip x x = 1)
    (hy : ip ((t : ℂ) • y) ((t : ℂ) • y) = 1)
    (hfar : ‖ip ((t : ℂ) • y) (lkD c *ᵥ x)‖ < c0) :
    lkD c *ᵥ x - ip ((t : ℂ) • y) (lkD c *ᵥ x) • ((t : ℂ) • y) ≠ 0 ∧
      (∀ s : ℂ, y ≠ s • (lkD c *ᵥ x)) ∧ den c x y ≠ 0 := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  obtain ⟨z, hz⟩ : ∃ z, z = (t : ℂ) • y := ⟨_, rfl⟩
  have hyz : y = (t : ℂ)⁻¹ • z := by rw [hz, smul_smul, inv_mul_cancel₀ ht', one_smul]
  have hr0 : ip z (lkD c *ᵥ x) = t * ip (lkD c *ᵥ y) x := by rw [hz, ip_smul_left_real, ip_diag]
  have hn0 : ip z z = t * (t * ip y y) := by rw [hz, ip_smul_left_real, ip_smul_right]
  rw [← hz] at hy hfar ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ip z (lkD c *ᵥ x) := ⟨_, rfl⟩
  rw [← hρ] at hfar hr0 ⊢
  have hw0 : lkD c *ᵥ x - ρ • z ≠ 0 := by
    intro h0
    have h1 := diag_ge c c0 ((norm_nonneg _).trans hfar.le) hc x
    have h2 : star x ⬝ᵥ x = 1 := hx
    have h3 : star z ⬝ᵥ z = 1 := hy
    rw [sub_eq_zero.1 h0, norm_smul_dot, h2, h3, Complex.one_re, mul_one, mul_one] at h1
    have h4 := pow_lt_pow_left₀ hfar (norm_nonneg _) (two_ne_zero)
    linarith
  have hA : ∀ s : ℂ, z ≠ s • (lkD c *ᵥ x) := by
    intro s hs
    have h1 : s * ρ = 1 := by rw [hρ, ← ip_smul_right, ← hs, hy]
    apply hw0
    have h2 : ρ • z = (s * ρ) • (lkD c *ᵥ x) := by
      conv_lhs => rw [hs]
      rw [smul_smul, mul_comm]
    rw [h2, h1, one_smul, sub_self]
  refine ⟨hw0, fun s hs => hA (t * s) (by rw [hz, hs, smul_smul]), fun hD => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ip x (ci c *ᵥ y) := ⟨_, rfl⟩
  unfold den at hD
  rw [← hq] at hD
  -- `t⁻¹ = q ρ`
  have h1 : (t : ℂ)⁻¹ = q * ρ := by
    rw [hy] at hn0
    have h2 : ip y y = ip (lkD c *ᵥ y) x * q := sub_eq_zero.1 hD
    rw [h2] at hn0
    rw [hr0]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hn0]
    ring
  have h3 : lkD c *ᵥ (ci c *ᵥ y - q • x) = (-q) • (lkD c *ᵥ x - ρ • z) := by
    rw [mulVec_sub, mulVec_smul, c_ci c hpos, hyz, h1, smul_sub, smul_smul, neg_smul, neg_mul,
      neg_smul]
    abel
  have h4 := far_zero c c0 hc x z (ci c *ᵥ y - q • x) (-q) ρ hfar hx hy
    (by rw [ip_sub_smul, hx, mul_one, ← hq, sub_self]) h3
  have h5 : y - q • (lkD c *ᵥ x) = 0 := by
    rw [← c_ci c hpos y, ← mulVec_smul, ← mulVec_sub, h4, mulVec_zero]
  exact hA (t * q) (by rw [← smul_smul, ← sub_eq_zero.1 h5, hz])

/-! ## 3. Coordinates -/

/-- Extension by zero. -/
def ext0 {k : ℕ} (Q : Fin k → Prop) [DecidablePred Q] :
    ({a // Q a} → ℂ) →ₗ[ℝ] (Fin k → ℂ) where
  toFun v a := if h : Q a then v ⟨a, h⟩ else 0
  map_add' v w := by
    funext a
    by_cases h : Q a
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' r v := by
    funext a
    by_cases h : Q a
    · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
    · simp only [Pi.smul_apply, dif_neg h, RingHom.id_apply, smul_zero]

/-- The vector with coordinates `v` in the columns of `g` selected by `Q`. -/
def comb {k : ℕ} (g : Mat k k) (Q : Fin k → Prop) [DecidablePred Q] :
    ({a // Q a} → ℂ) →ₗ[ℝ] (Fin k → ℂ) :=
  (g.mulVecLin.restrictScalars ℝ) ∘ₗ ext0 Q

theorem comb_coord {k : ℕ} (g : Mat k k) (hg : gᴴ * g = 1) (Q : Fin k → Prop) [DecidablePred Q]
    (v : {a // Q a} → ℂ) (a : Fin k) :
    spCoord g a (comb g Q v) = if h : Q a then v ⟨a, h⟩ else 0 := by
  show (gᴴ *ᵥ (g *ᵥ ext0 Q v)) a = _
  rw [mulVec_mulVec, hg, one_mulVec]
  rfl

theorem comb_ne {k : ℕ} (g : Mat k k) (hg : gᴴ * g = 1) (Q : Fin k → Prop) [DecidablePred Q]
    (v : {a // Q a} → ℂ) (hv : v ≠ 0) : comb g Q v ≠ 0 := by
  intro h
  apply hv
  funext a
  have h1 := comb_coord g hg Q v a.1
  rw [h, map_zero, dif_pos a.2] at h1
  exact h1.symm

theorem real_dim {k : ℕ} (Q : Fin k → Prop) [DecidablePred Q] :
    Module.finrank ℝ ({a // Q a} → ℂ) = 2 * Fintype.card {a // Q a} := by
  rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card]

/-! ## 4. The vectors -/

/-- A common solution of the two systems of equations. -/
theorem mid_solution {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1) (c : Fin k → ℝ)
    (i j l : Fin k) (hij : i < j) (x : Fin k → ℂ) (hx : ip x x = 1)
    (hxl : x ∈ low f (i.val + 1)) :
    ∃ y w : Fin k → ℂ, y ≠ 0 ∧ w ≠ 0 ∧ y ∈ high g l.val ∧ w ∈ low g (j.val + 1) ∧
      ip (lkD c *ᵥ x) w = 0 ∧ (ip x (vecA c x y w) = 0 → vecA c x y w ∈ high f j.val) ∧
      vecB c x y w ∈ low f (l.val + 1) := by
  classical
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  -- one coordinate of `x` that is not zero
  obtain ⟨a₀, ha₀⟩ : ∃ a, spCoord f a x ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : x ∈ low f 0 := (mem_low_coord f hf _ _).2 fun a _ => h a
    have h2 : x ∈ high f 0 := (mem_high_coord f hf _ _).2 fun a ha => absurd ha (Nat.not_lt_zero _)
    have h3 := (mem_high_iff f hf 0 x).1 h2 x h1
    rw [hx] at h3
    exact one_ne_zero h3
  have ha₀i : a₀ < j := by
    by_contra h
    exact ha₀ ((mem_low_coord f hf _ _).1 hxl a₀ (by
      have := Fin.le_def.1 (not_lt.1 h)
      omega))
  obtain ⟨By, hBy⟩ : ∃ B, B = comb g fun a => l ≤ a := ⟨_, rfl⟩
  obtain ⟨Bw, hBw⟩ : ∃ B, B = comb g fun a => a ≤ j := ⟨_, rfl⟩
  have cy : Continuous fun v : ({a // l ≤ a} → ℂ) × ({a // a ≤ j} → ℂ) => By v.1 :=
    By.continuous_of_finiteDimensional.comp continuous_fst
  have cw : Continuous fun v : ({a // l ≤ a} → ℂ) × ({a // a ≤ j} → ℂ) => Bw v.2 :=
    Bw.continuous_of_finiteDimensional.comp continuous_snd
  have cs : ∀ a, Continuous (spCoord f a) := fun a =>
    (spCoord f a).continuous_of_finiteDimensional
  have hcI : Fintype.card (Option {a : Fin k // a < j ∧ a ≠ a₀}) = j.val := by
    rw [Fintype.card_option, Fintype.card_of_subtype ((Finset.Iio j).erase a₀) (fun a => by
      rw [Finset.mem_erase, Finset.mem_Iio, and_comm]),
      Finset.card_erase_of_mem (Finset.mem_Iio.2 ha₀i), Fin.card_Iio]
    omega
  have hcJ : Fintype.card {a : Fin k // l < a} = k - 1 - l.val := by
    rw [Fintype.card_of_subtype (Finset.Ioi l) (fun a => Finset.mem_Ioi), Fin.card_Ioi]
  have hcV : Fintype.card {a : Fin k // l ≤ a} = k - l.val := by
    rw [Fintype.card_of_subtype (Finset.Ici l) (fun a => Finset.mem_Ici), Fin.card_Ici]
  have hcW : Fintype.card {a : Fin k // a ≤ j} = j.val + 1 := by
    rw [Fintype.card_of_subtype (Finset.Iic j) (fun a => Finset.mem_Iic), Fin.card_Iic]
  obtain ⟨y, w, hy, hw, h1, h2⟩ := two_proj (V := {a // l ≤ a} → ℂ) (W := {a // a ≤ j} → ℂ)
    (I := Option {a : Fin k // a < j ∧ a ≠ a₀}) (J := {a : Fin k // l < a})
    (fun o v => o.elim (ip (lkD c *ᵥ x) (Bw v.2))
      fun a => spCoord f a.1 (vecA c x (By v.1) (Bw v.2)))
    (fun a v => spCoord f a.1 (vecB c x (By v.1) (Bw v.2)))
    (fun o => by
      rcases o with _ | a
      · exact ip_cont continuous_const cw
      · exact (cs a.1).comp (vecA_cont c x cy cw))
    (fun a => (cs a.1).comp (vecB_cont c x cy cw))
    (fun o y w => by
      rcases o with _ | a
      · rfl
      · show spCoord f a.1 (vecA c x (By (-y)) (Bw w)) = spCoord f a.1 (vecA c x (By y) (Bw w))
        rw [map_neg, vecA_neg_y])
    (fun o y w => by
      rcases o with _ | a
      · show ip (lkD c *ᵥ x) (Bw (-w)) = -ip (lkD c *ᵥ x) (Bw w)
        rw [map_neg, ip_neg_right]
      · show spCoord f a.1 (vecA c x (By y) (Bw (-w))) = -spCoord f a.1 (vecA c x (By y) (Bw w))
        rw [map_neg, vecA_neg_w, map_neg])
    (fun a y w => by
      show spCoord f a.1 (vecB c x (By (-y)) (Bw w)) = -spCoord f a.1 (vecB c x (By y) (Bw w))
      rw [map_neg, vecB_neg_y, map_neg])
    (fun a y w => by
      show spCoord f a.1 (vecB c x (By y) (Bw (-w))) = spCoord f a.1 (vecB c x (By y) (Bw w))
      rw [map_neg, vecB_neg_w])
    (by
      rw [real_dim, hcI, hcW]
      omega)
    (by
      rw [real_dim, hcJ, hcV]
      have := l.2
      omega)
  refine ⟨By y, Bw w, ?_, ?_, ?_, ?_, h1 none, fun hxA => ?_, ?_⟩
  · rw [hBy]
    exact comb_ne g hg _ y hy
  · rw [hBw]
    exact comb_ne g hg _ w hw
  · refine (mem_high_coord g hg _ _).2 fun a ha => ?_
    rw [hBy, comb_coord g hg]
    exact dif_neg fun h => absurd (Fin.le_def.1 h) (not_le.2 ha)
  · refine (mem_low_coord g hg _ _).2 fun a ha => ?_
    rw [hBw, comb_coord g hg]
    exact dif_neg fun h => absurd (Fin.le_def.1 h) (by omega)
  · refine (mem_high_coord f hf _ _).2 fun a ha => ?_
    have h3 : ∀ b, b < j → b ≠ a₀ → spCoord f b (vecA c x (By y) (Bw w)) = 0 :=
      fun b hb hb0 => h1 (some ⟨b, hb, hb0⟩)
    by_cases haa : a = a₀
    · subst haa
      -- `x` pairs only with coordinates below `j`
      have h4 : ip x (vecA c x (By y) (Bw w)) =
          ∑ b, star (spCoord f b x) * spCoord f b (vecA c x (By y) (Bw w)) := by
        have h5 : star (fᴴ *ᵥ x) ⬝ᵥ (fᴴ *ᵥ vecA c x (By y) (Bw w)) =
            star x ⬝ᵥ vecA c x (By y) (Bw w) := by
          rw [ip_mul, conjTranspose_conjTranspose, mulVec_mulVec, mul_eq_one_comm.1 hf, one_mulVec]
        exact h5.symm
      rw [h4, Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h]
        at hxA
      · exact (mul_eq_zero.1 hxA).resolve_left (star_ne_zero.2 ha₀)
      · rcases lt_or_ge b j with hbj | hbj
        · rw [h3 b hbj hb, mul_zero]
        · rw [(mem_low_coord f hf _ _).1 hxl b (by
            have := Fin.le_def.1 hbj
            omega), star_zero, zero_mul]
    · exact h3 a (Fin.lt_def.2 ha) haa
  · exact (mem_low_coord f hf _ _).2 fun a ha => h2 ⟨a, Fin.lt_def.2 (by omega)⟩

/-- All vectors of the alternating step, for arbitrary `i < j < l`. -/
theorem mid_vectors {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1) (c : Fin k → ℝ)
    (hpos : ∀ i, 0 < c i) (c0 : ℝ) (hc : ∀ i, c0 ≤ c i) (i j l : Fin k) (hij : i < j)
    (hjl : j < l) (x : Fin k → ℂ) (hx : ip x x = 1) (hxl : x ∈ low f (i.val + 1))
    (hCx : lkD c *ᵥ x ∈ high g i.val)
    (hfar : ∀ y ∈ high g l.val, ip y y = 1 → ‖ip x (lkD c *ᵥ y)‖ < c0) :
    ∃ (y u u' w w' : Fin k → ℂ) (Z : Mat 3 3),
      (ip x x = 1 ∧ ip u u = 1 ∧ ip u' u' = 1 ∧ ip x u = 0 ∧ ip x u' = 0 ∧ ip u u' = 0) ∧
      (ip y y = 1 ∧ ip w w = 1 ∧ ip w' w' = 1 ∧ ip y w = 0 ∧ ip y w' = 0 ∧ ip w w' = 0) ∧
      (u ∈ low f (l.val + 1) ∧ u' ∈ high f j.val ∧ y ∈ high g l.val ∧ w ∈ high g i.val ∧
        w' ∈ low g (j.val + 1)) ∧
      ip u' (lkD c *ᵥ y) = 0 ∧ ip w' (lkD c *ᵥ x) = 0 ∧
      lkD c * colsOf ![x, u, u'] = colsOf ![y, w, w'] * Z := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  obtain ⟨y₀, w₀, hy0, hw0, hyh, hwl, hxw, hA, hB⟩ := mid_solution f g hf hg c i j l hij x hx hxl
  have hyw : ip y₀ w₀ = 0 :=
    ip_symm_zero ((mem_high_iff g hg _ y₀).1 (high_anti g hjl' hyh) w₀ hwl)
  obtain ⟨t, ht, hy⟩ := normalize y₀ hy0
  have hyh' : (t : ℂ) • y₀ ∈ high g l.val := Submodule.smul_mem _ _ hyh
  obtain ⟨hω, hsep, hD⟩ := far_sep c hpos c0 hc x y₀ t ht hx hy (by
    rw [← ip_diag c, ip_swap x, norm_star]
    exact hfar _ hyh' hy)
  obtain ⟨a0, b0, a1, a2, b1, b2⟩ := mid_core c hpos x y₀ w₀ hx hyw hxw hw0 hsep hD
  have hA' := hA a1
  have hCA := c_vecA c hpos x y₀ w₀
  have hCB := c_vecB c hpos x y₀ w₀
  obtain ⟨p, hp⟩ : ∃ p, p = vecA c x y₀ w₀ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = vecB c x y₀ w₀ := ⟨_, rfl⟩
  rw [← hp] at a0 a1 a2 b2 hA' hCA hCB
  rw [← hq] at b0 b1 b2 hB hCB
  obtain ⟨y, hydef⟩ : ∃ y, y = (t : ℂ) • y₀ := ⟨_, rfl⟩
  rw [← hydef] at hy hyh' hω
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = lkD c *ᵥ x - ip y (lkD c *ᵥ x) • y := ⟨_, rfl⟩
  rw [← hωdef] at hω
  obtain ⟨r, hr, hu⟩ := normalize q b0
  obtain ⟨r', hr', hu'⟩ := normalize p a0
  obtain ⟨s, hs, hw⟩ := normalize ω hω
  obtain ⟨s', hs', hw'⟩ := normalize w₀ hw0
  have inv : ∀ (a : ℝ), 0 < a → ∀ v : Fin k → ℂ, v = (a : ℂ)⁻¹ • ((a : ℂ) • v) := fun a ha v => by
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul]
  have hyw' : ip y w₀ = 0 := by rw [hydef, ip_smul_left_real, hyw, mul_zero]
  have hyω : ip y ω = 0 := by rw [hωdef, ip_sub_smul, hy, mul_one, sub_self]
  have hωw : ip ω w₀ = 0 := by
    refine ip_symm_zero ?_
    rw [hωdef, ip_sub_smul, ip_symm_zero hxw, ip_symm_zero hyw', mul_zero, sub_zero]
  have sc : ∀ (a b : ℝ) (v z : Fin k → ℂ), ip v z = 0 → ip ((a : ℂ) • v) ((b : ℂ) • z) = 0 :=
    fun a b v z h => by rw [ip_smul_left_real, ip_smul_right, h, mul_zero, mul_zero]
  -- the span of the second triple
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.range
      (colsOf ![y, (s : ℂ) • ω, (s' : ℂ) • w₀]).mulVecLin := ⟨_, rfl⟩
  have col : ∀ b, (![y, (s : ℂ) • ω, (s' : ℂ) • w₀] : Fin 3 → Fin k → ℂ) b ∈ R := by
    intro b
    rw [hR]
    exact ⟨Pi.single b 1, mulVec_e _ _⟩
  have ry : y ∈ R := col 0
  have rω : ω ∈ R := by
    rw [inv s hs ω]
    exact R.smul_mem _ (col 1)
  have rw0 : w₀ ∈ R := by
    rw [inv s' hs' w₀]
    exact R.smul_mem _ (col 2)
  have ry0 : y₀ ∈ R := by
    rw [inv t ht y₀, ← hydef]
    exact R.smul_mem _ ry
  have rCx : lkD c *ᵥ x ∈ R := by
    have h : lkD c *ᵥ x = ω + ip y (lkD c *ᵥ x) • y := by rw [hωdef, sub_add_cancel]
    rw [h]
    exact R.add_mem rω (R.smul_mem _ ry)
  have rCp : lkD c *ᵥ p ∈ R := by
    rw [hCA]
    exact R.add_mem (R.sub_mem (R.smul_mem _ rw0) (R.smul_mem _ rCx)) (R.smul_mem _ ry0)
  have rCq : lkD c *ᵥ q ∈ R := by
    rw [hCB]
    exact R.sub_mem (R.smul_mem _ (R.sub_mem ry0 (R.smul_mem _ rCx))) (R.smul_mem _ rCp)
  have rall : ∀ b, ∃ z : Fin 3 → ℂ, colsOf ![y, (s : ℂ) • ω, (s' : ℂ) • w₀] *ᵥ z =
      lkD c *ᵥ (![x, (r : ℂ) • q, (r' : ℂ) • p] : Fin 3 → Fin k → ℂ) b := by
    intro b
    have h : lkD c *ᵥ (![x, (r : ℂ) • q, (r' : ℂ) • p] : Fin 3 → Fin k → ℂ) b ∈ R := by
      fin_cases b
      · exact rCx
      · show lkD c *ᵥ ((r : ℂ) • q) ∈ R
        rw [mulVec_smul]
        exact R.smul_mem _ rCq
      · show lkD c *ᵥ ((r' : ℂ) • p) ∈ R
        rw [mulVec_smul]
        exact R.smul_mem _ rCp
    rw [hR] at h
    exact h
  choose z hz using rall
  refine ⟨y, (r : ℂ) • q, (r' : ℂ) • p, (s : ℂ) • ω, (s' : ℂ) • w₀, Matrix.of fun a b => z b a,
    ⟨hx, hu, hu', ?_, ?_, sc _ _ _ _ (ip_symm_zero b2)⟩, ⟨hy, hw, hw', ?_, ?_, sc _ _ _ _ hωw⟩,
    ⟨Submodule.smul_mem _ _ hB, Submodule.smul_mem _ _ hA', hyh', Submodule.smul_mem _ _ ?_,
      Submodule.smul_mem _ _ hwl⟩, ?_, ?_, colsOf_factor c _ _ _ fun b => ?_⟩
  · rw [ip_smul_right, b1, mul_zero]
  · rw [ip_smul_right, a1, mul_zero]
  · rw [ip_smul_right, hyω, mul_zero]
  · rw [ip_smul_right, hyw', mul_zero]
  · rw [hωdef]
    exact Submodule.sub_mem _ hCx
      (Submodule.smul_mem _ _ (high_anti g (hij'.trans hjl').le hyh'))
  · rw [hydef, mulVec_smul]
    exact sc _ _ _ _ (ip_symm_zero a2)
  · rw [ip_smul_left_real, ip_symm_zero hxw, mul_zero]
  · rw [← hz b, colsOf_mulVec]
    rfl

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.mid_vectors
