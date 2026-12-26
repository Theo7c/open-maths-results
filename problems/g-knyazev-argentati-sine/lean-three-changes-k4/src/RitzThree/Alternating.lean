import RitzThree.ThreeCert
import RitzThree.SignTwo
import RitzThree.EndVectors

/-!
The alternating pattern: `|Δᵢ - Δⱼ + Δₗ| ≤ R₃` for `i < j < l` when `i` is the first or `l` the last
index, every `k` and `d`. The case `k = 3` (`RegistryK3`) is a hypothesis here.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. The case of a large cosine -/

theorem eig_one {d k : ℕ} (A : Mat d d) (X : Mat d k) (v : Fin k → ℂ)
    (h : ((X * colsOf ![v])ᴴ * A * (X * colsOf ![v])).IsHermitian) :
    (eigs _ h).getD 0 0 = (star v ⬝ᵥ ((Xᴴ * A * X) *ᵥ v)).re := by
  have h1 := sp_trace_eq_eigs _ h
  rw [Finset.sum_range_one] at h1
  have h2 : (X * colsOf ![v])ᴴ * A * (X * colsOf ![v]) =
      (colsOf ![v])ᴴ * ((Xᴴ * A * X) * colsOf ![v]) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h3 : ((colsOf ![v])ᴴ * ((Xᴴ * A * X) * colsOf ![v])).trace =
      star v ⬝ᵥ ((Xᴴ * A * X) *ᵥ v) := by
    unfold Matrix.trace
    rw [Fin.sum_univ_one, Matrix.diag_apply]
    rfl
  rw [← h1, h2, h3]

theorem low_form {k : ℕ} (H f : Mat k k) (η : Fin k → ℝ) (hη : Antitone η) (hf : fᴴ * f = 1)
    (hH : H = f * lkD η * fᴴ) (i : Fin k) (x : Fin k → ℂ) (hx : x ∈ low f (i.val + 1)) :
    η i * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
  have h := sp_window_lower (spCoord f) η hη x i fun a ha =>
    (mem_low_coord f hf _ _).1 hx a (Fin.lt_def.1 (Finset.mem_Ioi.1 ha))
  rwa [sp_coord_norm f (mul_eq_one_comm.1 hf), sp_coord_form H f η hH] at h

theorem high_form {k : ℕ} (H f : Mat k k) (η : Fin k → ℝ) (hη : Antitone η) (hf : fᴴ * f = 1)
    (hH : H = f * lkD η * fᴴ) (i : Fin k) (x : Fin k → ℂ) (hx : x ∈ high f i.val) :
    (star x ⬝ᵥ (H *ᵥ x)).re ≤ η i * (star x ⬝ᵥ x).re := by
  have h := sp_window_upper (spCoord f) η hη x i fun a ha =>
    (mem_high_coord f hf _ _).1 hx a (Fin.lt_def.1 (Finset.mem_Iio.1 ha))
  rwa [sp_coord_norm f (mul_eq_one_comm.1 hf), sp_coord_form H f η hH] at h

theorem iso_comp {d k n : ℕ} (X : Mat d k) (J : Mat k n) (hX : Xᴴ * X = 1) (hJ : Jᴴ * J = 1) :
    (X * J)ᴴ * (X * J) = 1 := by
  have h : (X * J)ᴴ * (X * J) = Jᴴ * ((Xᴴ * X) * J) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, hX, Matrix.one_mul, hJ]

/-- Two unit vectors with a large cosine: one-dimensional sine bound. -/
theorem one_dim {d k : ℕ} (hk : 1 ≤ k) (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ)
    (hA : A.IsHermitian) (hP : Principal X Y c) (x y : Fin k → ℂ) (hx : ip x x = 1)
    (hy : ip y y = 1) (hn : c ⟨0, hk⟩ ≤ ‖ip x (lkD c *ᵥ y)‖) :
    (star x ⬝ᵥ ((Xᴴ * A * X) *ᵥ x)).re - (star y ⬝ᵥ ((Yᴴ * A * Y) *ᵥ y)).re ≤ Rm A hA c 1 := by
  have hX : Xᴴ * X = 1 := hP.1
  have hY : Yᴴ * Y = 1 := hP.2.1
  have hXY : Xᴴ * Y = lkD c := hP.2.2.1
  obtain ⟨θ, hθ, hθz⟩ := phase (ip x (lkD c *ᵥ y))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖ip x (lkD c *ᵥ y)‖ := ⟨_, rfl⟩
  rw [← hρ] at hθz hn
  have hx0 : star x ⬝ᵥ x = 1 := hx
  have hx' : ip (θ • x) (θ • x) = 1 := by
    unfold ip
    rw [star_smul, smul_dotProduct, dotProduct_smul, hx0, smul_eq_mul, smul_eq_mul, mul_one,
      sp_star_mul, hθ, one_pow, Complex.ofReal_one]
  have hr : ip (θ • x) (lkD c *ᵥ y) = (ρ : ℂ) := by
    unfold ip
    rw [star_smul, smul_dotProduct, smul_eq_mul]
    exact hθz
  have hρ1 : ρ ≤ 1 := by
    have h1 := quad_fix (1 : Mat d d) isHermitian_one (X *ᵥ (θ • x)) (Y *ᵥ y) 1 (-1) ρ
      (by rw [sp_isometry X hX]; exact hx') (one_mulVec _)
      (by rw [ip_mul, mulVec_mulVec, hXY]; exact hr)
    have hy' : star y ⬝ᵥ y = 1 := hy
    rw [one_mulVec, one_mulVec, sp_isometry Y hY, hy', Complex.one_re, sp_norm_dot] at h1
    have h2 : 0 ≤ (1 : ℝ) ^ 2 + 2 * 1 * -1 * ρ + (-1) ^ 2 * 1 := by
      rw [← h1]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hP1 : Principal (X * colsOf ![θ • x]) (Y * colsOf ![y]) (fun _ : Fin 1 => ρ) := by
    refine ⟨iso_comp X _ hX (col_gram _ hx'), iso_comp Y _ hY (col_gram _ hy), ?_,
      monotone_const, fun _ => by rw [hρ]; exact norm_nonneg _, fun _ => hρ1⟩
    have h1 : (X * colsOf ![θ • x])ᴴ * (Y * colsOf ![y]) =
        (colsOf ![θ • x])ᴴ * ((Xᴴ * Y) * colsOf ![y]) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, hXY]
    ext p q
    fin_cases p
    fin_cases q
    refine Eq.trans ?_ ((hr.trans ?_))
    · rfl
    · exact (Matrix.diagonal_apply_eq (fun _ : Fin 1 => (ρ : ℂ)) 0).symm
  have hX1 := isHermitian_conjTranspose_mul_mul (X * colsOf ![θ • x]) hA
  have hY1 := isHermitian_conjTranspose_mul_mul (Y * colsOf ![y]) hA
  have hM1 := isHermitian_conjTranspose_mul_self ((X * colsOf ![θ • x])ᴴ * (Y * colsOf ![y]))
  have h := same_sign_partial A _ _ hA hX1 hY1 hM1 hP1.1 hP1.2.1 {0}
  rw [Finset.sum_singleton, Finset.card_singleton, rhs_eq_Rm A _ _ _ hA hP1 hM1 1 le_rfl] at h
  have h2 : change hX1 hY1 0 = (star x ⬝ᵥ ((Xᴴ * A * X) *ᵥ x)).re -
      (star y ⬝ᵥ ((Yᴴ * A * Y) *ᵥ y)).re := by
    have e1 := eig_one A X (θ • x) hX1
    have e2 := eig_one A Y y hY1
    rw [form_smul, hθ, one_pow, one_mul] at e1
    rw [← e1, ← e2]
    rfl
  rw [h2] at h
  refine ((le_abs_self _).trans h).trans
    (Rm_mono hk A hA c (fun _ => ρ) hP.2.2.2.2.1 (fun a => ?_) 1)
  have ha : Fin.castLE hk a = ⟨0, hk⟩ := Fin.ext (by
    show a.val = 0
    omega)
  rw [ha]
  exact hn

theorem Rm_le {d k : ℕ} (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ) {m n : ℕ}
    (h : m ≤ n) : Rm A hA c m ≤ Rm A hA c n := by
  unfold Rm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ =>
    mul_nonneg (sp_spread_nonneg A hA _) (sn_nonneg c j)

/-! ## 2. The certificate in the coordinates of `B₀` and `E` -/

theorem good_conj (V M : Mat 3 3) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (e : Fin 3 → ℂ)
    (h : Good M (Vᴴ *ᵥ e)) : Good (V * M * Vᴴ) e := by
  have hV : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose, h2]
  refine ⟨isHermitian_mul_mul_conjTranspose V h.herm, ?_, ?_, fun v w => ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, h.tr]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.fix, mulVec_mulVec, h2, one_mulVec]
  · have h3 := h.bd (Vᴴ *ᵥ v) (Vᴴ *ᵥ w)
    have h4 : star (Vᴴ *ᵥ w) ⬝ᵥ (M *ᵥ (Vᴴ *ᵥ v)) = star w ⬝ᵥ ((V * M * Vᴴ) *ᵥ v) := by
      rw [ip_mul, conjTranspose_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [sp_isometry Vᴴ hV, sp_isometry Vᴴ hV, h4] at h3
    exact h3

theorem engine_three (h3 : RegistryK3) {d k : ℕ} (hk : 3 ≤ k) (hd : 6 ≤ d) (A : Mat d d)
    (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hpos : ∀ i, 0 < c i) (B₀ E : Mat k 3) (hB₀ : B₀ᴴ * B₀ = 1) (hE : Eᴴ * E = 1) (Z : Mat 3 3)
    (hZ : lkD c * B₀ = E * Z) :
    ∃ S T : Mat 3 3, Good S (Pi.single 0 1) ∧ Good T (Pi.single 0 1) ∧
      (∀ z, |(star z ⬝ᵥ (diff X Y (B₀ * S * B₀ᴴ) (E * T * Eᴴ) *ᵥ z)).re| ≤
        sn c 0 * (star z ⬝ᵥ z).re) ∧
      ((Xᴴ * A * X) * (B₀ * S * B₀ᴴ)).trace.re - ((Yᴴ * A * Y) * (E * T * Eᴴ)).trace.re ≤
        Rm A hA c 3 := by
  obtain ⟨B, R, γ, hB, hR, hBr, hRr, hP', hγ⟩ := compression hk X Y c hP hpos B₀ hB₀
  obtain ⟨V, hV1, hV2, hBV⟩ := iso_factor B₀ B hB₀ hB hBr.le
  obtain ⟨Q, hQ1, hQ2, hRQ⟩ := iso_factor E R hE hR (by
    rw [hRr]
    have h : diag c * B₀ = E * Z := hZ
    rw [h]
    exact range_mul_le E Z)
  obtain ⟨M, N, hM, hN, hD⟩ := three_cert h3 hd (X * B) (Y * R) γ hP'
    (Vᴴ *ᵥ Pi.single 0 1) (Qᴴ *ᵥ Pi.single 0 1)
  have hDeq : diff (X * B) (Y * R) M N =
      diff X Y (B₀ * (V * M * Vᴴ) * B₀ᴴ) (E * (Q * N * Qᴴ) * Eᴴ) := by
    have h1 : (X * B) * M * (X * B)ᴴ = X * (B₀ * (V * M * Vᴴ) * B₀ᴴ) * Xᴴ := by
      rw [hBV, conjTranspose_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h2 : (Y * R) * N * (Y * R)ᴴ = Y * (E * (Q * N * Qᴴ) * Eᴴ) * Yᴴ := by
      rw [hRQ, conjTranspose_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    unfold diff
    rw [h1, h2]
  rw [hDeq] at hD
  refine ⟨V * M * Vᴴ, Q * N * Qᴴ, good_conj V M hV1 hV2 _ hM, good_conj Q N hQ1 hQ2 _ hN,
    fun z => (allowed_norm γ _ hD z).trans (mul_le_mul_of_nonneg_right ?_ ?_), ?_⟩
  · have e1 : sn γ 0 = sig (γ 0) := sn_fin γ 0
    have e2 : sn c 0 = sig (c (Fin.castLE hk 0)) := sn_fin c (Fin.castLE hk 0)
    rw [e1, e2]
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (hpos _).le (hγ 0) 2) 1)
  · rw [sp_norm_dot]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [← diff_trace]
    exact (hD.2 A hA).trans (Rm_mono hk A hA c γ (fun i => (hpos i).le) hγ 3)

/-! ## 3. The small matrices -/

theorem good_e0 {S : Mat 3 3} (h : Good S (Pi.single 0 1)) :
    S 0 0 = 1 ∧ S 1 0 = 0 ∧ S 2 0 = 0 ∧ S 0 1 = 0 ∧ S 0 2 = 0 ∧ (S 1 1).re + (S 2 2).re = 0 := by
  have h1 := h.fix
  rw [mulVec_e] at h1
  have h00 : S 0 0 = 1 := (congrFun h1 0).trans (Pi.single_eq_same _ _)
  have h10 : S 1 0 = 0 := (congrFun h1 1).trans (Pi.single_eq_of_ne (by decide) _)
  have h20 : S 2 0 = 0 := (congrFun h1 2).trans (Pi.single_eq_of_ne (by decide) _)
  refine ⟨h00, h10, h20, ?_, ?_, ?_⟩
  · rw [← h.herm.apply 0 1, h10, star_zero]
  · rw [← h.herm.apply 0 2, h20, star_zero]
  · have h2 := congrArg Complex.re h.tr
    rw [Matrix.trace_fin_three, Complex.add_re, Complex.add_re, h00, Complex.one_re] at h2
    linarith

theorem good_form {S : Mat 3 3} (h : Good S (Pi.single 0 1)) (z : Fin 3 → ℂ) (hz : z 2 = 0) :
    (star z ⬝ᵥ (S *ᵥ z)).re = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 * (S 1 1).re := by
  obtain ⟨h00, h10, h20, h01, h02, -⟩ := good_e0 h
  have h1 : star z ⬝ᵥ (S *ᵥ z) = star (z 0) * z 0 + star (z 1) * z 1 * S 1 1 := by
    show ∑ a, star (z a) * ∑ b, S a b * z b = _
    simp only [Fin.sum_univ_three]
    rw [hz, h00, h10, h01, star_zero]
    ring
  rw [h1, sp_star_mul, sp_star_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]

theorem form_conj {k n : ℕ} (B : Mat k n) (S : Mat n n) (p : Fin k → ℂ) :
    star p ⬝ᵥ ((B * S * Bᴴ) *ᵥ p) = star (Bᴴ *ᵥ p) ⬝ᵥ (S *ᵥ (Bᴴ *ᵥ p)) := by
  have h1 := sp_compress Bᴴ S p
  rwa [conjTranspose_conjTranspose] at h1

theorem conj_fix {k : ℕ} (x u v : Fin k → ℂ) (S : Mat 3 3)
    (hB : (colsOf ![x, u, v])ᴴ * colsOf ![x, u, v] = 1) (h : Good S (Pi.single 0 1)) :
    (colsOf ![x, u, v] * S * (colsOf ![x, u, v])ᴴ) *ᵥ x = x := by
  have hx : colsOf ![x, u, v] *ᵥ (Pi.single 0 1) = x := mulVec_e _ _
  obtain ⟨B, hBd⟩ : ∃ B, B = colsOf ![x, u, v] := ⟨_, rfl⟩
  rw [← hBd] at hB hx ⊢
  have h1 : Bᴴ *ᵥ x = Pi.single 0 1 := by
    rw [← hx, mulVec_mulVec, hB, one_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h.fix, hx]

theorem trace_split (G S : Mat 3 3) (h : Good S (Pi.single 0 1)) :
    (G * S).trace = G 0 0 + (G.submatrix ![1, 2] ![1, 2] * S.submatrix ![1, 2] ![1, 2]).trace := by
  obtain ⟨h00, h10, h20, h01, h02, -⟩ := good_e0 h
  rw [trace_sub_mul, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, h00, h10, h20, h01, h02]
  ring

theorem psum_alt {k : ℕ} (i j l : Fin k) (r : ℕ) :
    (∑ a : Fin k, if a.val < r then ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0) +
      if a = l then 1 else 0) else 0) =
      (if i.val < r then 1 else 0) - (if j.val < r then 1 else 0) + if l.val < r then 1 else 0 := by
  rw [← psum_single i r, ← psum_single j r, ← psum_single l r, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.val < r
  · simp only [if_pos h]
  · simp only [if_neg h, sub_zero, add_zero]

theorem sum_alt {k : ℕ} (i j l : Fin k) (x : Fin k → ℝ) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0) + if a = l then 1 else 0) *
      x a = x i - x j + x l := by
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)]

theorem sub_bounds {G : Mat 3 3}
    (h : ∀ x, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re ∧ (star x ⬝ᵥ (G *ᵥ x)).re ≤ (star x ⬝ᵥ x).re) (x) :
    0 ≤ (star x ⬝ᵥ (G.submatrix ![1, 2] ![1, 2] *ᵥ x)).re ∧
      (star x ⬝ᵥ (G.submatrix ![1, 2] ![1, 2] *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  obtain ⟨y, h1, h2⟩ := sub_form G ![1, 2] (inj_pair 1 2 (by decide)) x
  rw [h2, ← h1]
  exact h y

/-- Lower bounds for the partial traces on the side of `X`. -/
theorem alt_lower {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (x u u' : Fin k → ℂ) (i j l : Fin k)
    (hij : i < j) (hjl : j < l) (hl : l.val + 1 = k)
    (hB : (colsOf ![x, u, u'])ᴴ * colsOf ![x, u, u'] = 1) (hx : x ∈ low f (i.val + 1))
    (hu : u' ∈ high f j.val) (S : Mat 3 3) (hS : Good S (Pi.single 0 1)) (hS1 : 0 ≤ (S 1 1).re)
    (r : ℕ) (hr : r ≤ k) :
    ((if i.val < r then 1 else 0) - (if j.val < r then 1 else 0) + if l.val < r then 1 else 0 : ℝ) ≤
      (gram f r (colsOf ![x, u, u']) * S).trace.re := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  rcases lt_or_ge l.val r with hlr | hlr
  · have hrk : r = k := by omega
    rw [hrk, gram_full f hf _ hB, Matrix.one_mul, hS.tr, if_pos i.2, if_pos j.2, if_pos l.2,
      Complex.one_re]
    norm_num
  have hhigh := fun h : r ≤ j.val => gram_high f hf r (colsOf ![x, u, u']) 2 (high_anti f h hu)
  have hlow := fun h : i.val < r =>
    gram_low f hf r (colsOf ![x, u, u']) hB 0 (low_mono f (Nat.succ_le_of_lt h) hx) 0
  have hGh := gram_herm f r (colsOf ![x, u, u'])
  have hGf := gram_form f hf r _ hB
  have hG0 := gram_diag f hf r _ hB 0
  have hG1 := gram_diag f hf r _ hB 1
  obtain ⟨G, hG⟩ : ∃ G, G = gram f r (colsOf ![x, u, u']) := ⟨_, rfl⟩
  rw [← hG] at hhigh hlow hGh hGf hG0 hG1 ⊢
  rw [trace_split G S hS, if_neg (not_lt.2 hlr), add_zero, Complex.add_re]
  rcases lt_or_ge j.val r with hj | hj
  · -- at most one eigenvalue of `-S₂` is positive
    have hTh : (-(S.submatrix ![1, 2] ![1, 2])).IsHermitian := (hS.herm.submatrix _).neg
    have h := trace_le_count (G.submatrix ![1, 2] ![1, 2]) _ hTh (fun v => (sub_bounds hGf v).1)
      (fun v => (sub_bounds hGf v).2) (fun v => by
        obtain ⟨y, h1, h2⟩ := sub_form S ![1, 2] (inj_pair 1 2 (by decide)) v
        rw [neg_mulVec, dotProduct_neg, Complex.neg_re, h2, ← h1]
        linarith [hS.form_ge y]) 1 (by norm_num) fun a ha =>
          last_eig_nonpos _ hTh 0 (by
            show (-(S 1 1)).re ≤ 0
            rw [Complex.neg_re]
            linarith) a (by omega)
    rw [Matrix.mul_neg, trace_neg, Complex.neg_re, Nat.cast_one] at h
    have h0 := (hlow (hij'.trans hj)).1
    rw [Matrix.one_apply_eq] at h0
    rw [if_pos (hij'.trans hj), if_pos hj, h0, Complex.one_re]
    linarith
  · have h2 := hhigh hj
    have hred : (G.submatrix ![1, 2] ![1, 2] * S.submatrix ![1, 2] ![1, 2]).trace.re =
        (G 1 1).re * (S 1 1).re := by
      rw [trace_sub_mul, (h2 1).1, (h2 1).2, (h2 2).1, zero_mul, zero_mul, zero_mul, add_zero,
        add_zero, add_zero, re_mul_herm _ hGh]
    have h3 := mul_nonneg hG1.1 hS1
    rw [hred, if_neg (not_lt.2 hj), sub_zero]
    rcases lt_or_ge i.val r with hi | hi
    · have h0 := (hlow hi).1
      rw [Matrix.one_apply_eq] at h0
      rw [if_pos hi, h0, Complex.one_re]
      linarith
    · rw [if_neg (not_lt.2 hi)]
      linarith [hG0.1]

/-- Upper bounds for the partial traces on the side of `Y`. -/
theorem alt_upper {k : ℕ} (g : Mat k k) (hg : gᴴ * g = 1) (y w w' : Fin k → ℂ) (i j l : Fin k)
    (hij : i < j) (hjl : j < l) (hl : l.val + 1 = k)
    (hE : (colsOf ![y, w, w'])ᴴ * colsOf ![y, w, w'] = 1) (hy : y ∈ high g l.val)
    (hw : w ∈ high g i.val) (hw' : w' ∈ low g (j.val + 1)) (T : Mat 3 3)
    (hT : Good T (Pi.single 0 1)) (hT1 : 0 ≤ (T 1 1).re) (r : ℕ) (hr : r ≤ k) :
    (gram g r (colsOf ![y, w, w']) * T).trace.re ≤
      ((if i.val < r then 1 else 0) - (if j.val < r then 1 else 0) +
        if l.val < r then 1 else 0 : ℝ) := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  obtain ⟨-, -, -, -, -, hT2⟩ := good_e0 hT
  rcases lt_or_ge l.val r with hlr | hlr
  · have hrk : r = k := by omega
    rw [hrk, gram_full g hg _ hE, Matrix.one_mul, hT.tr, if_pos i.2, if_pos j.2, if_pos l.2,
      Complex.one_re]
    norm_num
  have h00 := (gram_high g hg r (colsOf ![y, w, w']) 0 (high_anti g hlr hy) 0).1
  have hhigh := fun h : r ≤ i.val => gram_high g hg r (colsOf ![y, w, w']) 1 (high_anti g h hw)
  have hlow := fun h : j.val < r =>
    gram_low g hg r (colsOf ![y, w, w']) hE 2 (low_mono g (Nat.succ_le_of_lt h) hw')
  have hGh := gram_herm g r (colsOf ![y, w, w'])
  have hGf := gram_form g hg r _ hE
  have hG1 := gram_diag g hg r _ hE 1
  have hG2 := gram_diag g hg r _ hE 2
  obtain ⟨G, hG⟩ : ∃ G, G = gram g r (colsOf ![y, w, w']) := ⟨_, rfl⟩
  rw [← hG] at h00 hhigh hlow hGh hGf hG1 hG2 ⊢
  rw [trace_split G T hT, if_neg (not_lt.2 hlr), add_zero, h00, zero_add]
  rcases lt_or_ge i.val r with hi | hi
  · rcases lt_or_ge j.val r with hj | hj
    · have h2 := hlow hj
      rw [if_pos hi, if_pos hj, trace_sub_mul, (h2 1).1, (h2 1).2, (h2 2).1,
        Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide), Matrix.one_apply_eq,
        zero_mul, zero_mul, one_mul, add_zero, zero_add, Complex.add_re, re_mul_herm _ hGh]
      have h3 := mul_le_mul_of_nonneg_right hG1.2 hT1
      linarith
    · have hTh : (T.submatrix ![1, 2] ![1, 2]).IsHermitian := hT.herm.submatrix _
      have h := trace_le_count (G.submatrix ![1, 2] ![1, 2]) _ hTh
        (fun v => (sub_bounds hGf v).1) (fun v => (sub_bounds hGf v).2) (fun v => by
          obtain ⟨y, h1, h2⟩ := sub_form T ![1, 2] (inj_pair 1 2 (by decide)) v
          rw [h2, ← h1]
          exact hT.form_le y) 1 (by norm_num) fun a ha =>
            last_eig_nonpos _ hTh 1 (by
              show (T 2 2).re ≤ 0
              linarith) a (by omega)
      rw [Nat.cast_one] at h
      rw [if_pos hi, if_neg (not_lt.2 hj), sub_zero]
      exact h
  · have h2 := hhigh hi
    rw [if_neg (not_lt.2 hi), if_neg (by omega), sub_zero, trace_sub_mul, (h2 1).1, (h2 2).1,
      (h2 2).2, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, re_mul_herm _ hGh]
    exact mul_nonpos_of_nonneg_of_nonpos hG2.1 (by linarith)

/-! ## 4. The bound -/

theorem alt_pos (h3 : RegistryK3) {d k : ℕ} (hd : 2 * k ≤ d) (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hP : Principal X Y c) (hpos : ∀ i, 0 < c i)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) (hl : l.val + 1 = k) :
    change hX hY i - change hX hY j + change hX hY l ≤ Rm A hA c 3 := by
  have hk := three_le hij hjl
  have hk1 : 1 ≤ k := by omega
  obtain ⟨f, η, hη, hηe, hf, -, hfd⟩ := sp_diag _ hX
  obtain ⟨g, κ, hκ, hκe, hg, -, hgd⟩ := sp_diag _ hY
  obtain ⟨x₀, hx0, hx1, hx2⟩ := cross_low f g hf hg (lkD c).mulVecLin i
  have hx2' : lkD c *ᵥ x₀ ∈ high g i.val := hx2
  obtain ⟨t, -, hx⟩ := normalize x₀ hx0
  obtain ⟨x, hxdef⟩ : ∃ x, x = (t : ℂ) • x₀ := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hxl : x ∈ low f (i.val + 1) := by
    rw [hxdef]
    exact Submodule.smul_mem _ _ hx1
  have hCx : lkD c *ᵥ x ∈ high g i.val := by
    rw [hxdef, mulVec_smul]
    exact Submodule.smul_mem _ _ hx2'
  obtain ⟨y, hydef⟩ : ∃ y : Fin k → ℂ, y = fun s => g s l := ⟨_, rfl⟩
  obtain ⟨hy, hyh, -⟩ := last_col g hg l y hydef
  have hchange : change hX hY i - change hX hY j + change hX hY l =
      (η i - η j + η l) - (κ i - κ j + κ l) := by
    unfold Endpoint.change
    rw [hηe, hηe, hηe, hκe, hκe, hκe]
    ring
  rcases le_or_gt (c ⟨0, hk1⟩) ‖ip x (lkD c *ᵥ y)‖ with hnear | hfar
  · have h1 := one_dim hk1 A X Y c hA hP x y hx hy hnear
    have h2 := low_form _ f η hη hf hfd i x hxl
    have h4 := high_form _ g κ hκ hg hgd l y hyh
    have hx' : star x ⬝ᵥ x = 1 := hx
    have hy' : star y ⬝ᵥ y = 1 := hy
    rw [hx', Complex.one_re, mul_one] at h2
    rw [hy', Complex.one_re, mul_one] at h4
    have h5 := Rm_le A hA c (show 1 ≤ 3 by norm_num)
    have h6 := hκ hij.le
    have h7 := hη hjl.le
    rw [hchange]
    linarith
  · have hcmin : ∀ a, c ⟨0, hk1⟩ ≤ c a := fun a => hP.2.2.2.1 (Fin.le_def.2 (Nat.zero_le _))
    obtain ⟨u, u', w, w', Z, hBo, hEo, ⟨hu', -, hwh, hwl⟩, hz1, hz2, hZ⟩ :=
      end_vectors f g hf hg c hpos _ hcmin i j l hij hjl hl x y hydef hx hxl hCx hfar
    have hB := ortho_three x u u' hBo
    have hE := ortho_three y w w' hEo
    obtain ⟨S, T, hS, hT, hn, htr⟩ :=
      engine_three h3 hk (by omega) A X Y c hA hP hpos _ _ hB hE Z hZ
    have hs2 : sn c 0 ^ 2 = 1 - c ⟨0, hk1⟩ ^ 2 := by
      have h1 : sn c 0 = sig (c ⟨0, hk1⟩) := sn_fin c ⟨0, hk1⟩
      rw [h1]
      exact sig_sq _ (hpos _).le (hP.2.2.2.2.2 _)
    have hfar2 := pow_lt_pow_left₀ hfar (norm_nonneg _) (two_ne_zero)
    have hsign := sign_two X Y c hP.1 hP.2.1 hP.2.2.1 _ _
      (isHermitian_mul_mul_conjTranspose _ hS.herm) (isHermitian_mul_mul_conjTranspose _ hT.herm)
      x y hx hy (conj_fix x u u' S hB hS) (conj_fix y w w' T hE hT) (sn c 0) (sn_nonneg c 0)
      (by
        rw [hs2]
        change ‖star x ⬝ᵥ (lkD c *ᵥ y)‖ ^ 2 < _ at hfar2
        linarith) hn
    obtain ⟨hs1, ht1⟩ := hsign
    rw [form_conj, good_form hS _ hz1] at hs1
    rw [form_conj, good_form hT _ hz2] at ht1
    have hsw : ‖ip y (lkD c *ᵥ x)‖ = ‖ip x (lkD c *ᵥ y)‖ := by
      rw [← ip_diag c y x, ip_swap x (lkD c *ᵥ y), norm_star]
    have e1 : ((colsOf ![x, u, u'])ᴴ *ᵥ (lkD c *ᵥ y)) 0 = ip x (lkD c *ᵥ y) := rfl
    have e2 : ((colsOf ![y, w, w'])ᴴ *ᵥ (lkD c *ᵥ x)) 0 = ip y (lkD c *ᵥ x) := rfl
    rw [e1] at hs1
    rw [e2, hsw] at ht1
    have pos_of : ∀ a b q : ℝ, a ^ 2 < a ^ 2 + b ^ 2 * q → 0 ≤ q := by
      intro a b q h
      by_contra hq
      have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (not_le.1 hq).le
      linarith
    have hS1 : 0 ≤ (S 1 1).re := pos_of _ _ _ hs1
    have hT1 : 0 ≤ (T 1 1).re := pos_of _ _ _ ht1
    obtain ⟨e, he⟩ : ∃ e : Fin k → ℝ, e = fun a => (if a = i then (1 : ℝ) else 0) -
        (if a = j then 1 else 0) + if a = l then 1 else 0 := ⟨_, rfl⟩
    have hps : ∀ r, (∑ a : Fin k, if a.val < r then e a else 0) = (if i.val < r then 1 else 0) -
        (if j.val < r then 1 else 0) + if l.val < r then 1 else 0 := fun r => by
      rw [he]
      exact psum_alt i j l r
    have hsum : ∑ a, e a = 1 := by
      have h := sum_alt i j l fun _ => 1
      simp only [mul_one] at h
      rw [he, h]
      norm_num
    have h1 := trace_ge_of_partial f (colsOf ![x, u, u'] * S * (colsOf ![x, u, u'])ᴴ) η e hη
      (fun r hr => by
        rw [partialTr_gram, hps]
        exact alt_lower f hf x u u' i j l hij hjl hl hB hxl hu' S hS hS1 r hr) (by
        rw [partialTr_gram, gram_full f hf _ hB, Matrix.one_mul, hS.tr, hsum, Complex.one_re])
    have h2 := trace_le_of_partial g (colsOf ![y, w, w'] * T * (colsOf ![y, w, w'])ᴴ) κ e hκ
      (fun r hr => by
        rw [partialTr_gram, hps]
        exact alt_upper g hg y w w' i j l hij hjl hl hE hyh hwh hwl T hT hT1 r hr) (by
        rw [partialTr_gram, gram_full g hg _ hE, Matrix.one_mul, hT.tr, hsum, Complex.one_re])
    have h4 : f * diag η * fᴴ = Xᴴ * A * X := hfd.symm
    have h5 : g * diag κ * gᴴ = Yᴴ * A * Y := hgd.symm
    rw [h4] at h1
    rw [h5] at h2
    have hsw' : ∀ v : Fin k → ℝ, ∑ a, v a * e a = v i - v j + v l := by
      intro v
      rw [← sum_alt i j l v, he]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hsw' η] at h1
    rw [hsw' κ] at h2
    rw [hchange]
    linarith

theorem alt_last_up (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) (hl : l.val + 1 = k) :
    change hX hY i - change hX hY j + change hX hY l ≤ rhs hA hM 3 := by
  have hk := three_le hij hjl
  have hup := transfer_pos hk (fun a => (if a = i then (1 : ℝ) else 0) -
      (if a = j then 1 else 0) + if a = l then 1 else 0) (by
        intro d A X Y c hA hX hY hM hd hP hc
        rw [rhs_eq_Rm A X Y c hA hP hM _ hk]
        beta_reduce
        rw [sum_alt]
        exact alt_pos h3 hd A X Y c hA hX hY hP hc i j l hij hjl hl)
    A X Y hA hX hY hM hXX hYY
  beta_reduce at hup
  rwa [sum_alt] at hup

theorem alt_last (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) (hl : l.val + 1 = k) :
    |change hX hY i - change hX hY j + change hX hY l| ≤ rhs hA hM 3 := by
  have h1 := alt_last_up h3 A X Y hA hX hY hM hXX hYY i j l hij hjl hl
  have hM' := isHermitian_conjTranspose_mul_self (Yᴴ * X)
  have h2 := alt_last_up h3 A Y X hA hY hX hM' hYY hXX i j l hij hjl hl
  rw [change_swap hX hY, change_swap hX hY, change_swap hX hY,
    rhs_swap hA hXX hYY hM hM' 3 (three_le hij hjl)] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **The pattern `(+,-,+)` and its negative when `i` is the first or `l` the last index.** -/
theorem alt_end (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) (hend : i.val = 0 ∨ l.val + 1 = k) :
    |change hX hY i - change hX hY j + change hX hY l| ≤ rhs hA hM 3 := by
  rcases hend with hi | hl
  · have hA' : (-A).IsHermitian := hA.neg
    have hX' := isHermitian_conjTranspose_mul_mul X hA'
    have hY' := isHermitian_conjTranspose_mul_mul Y hA'
    have h := alt_last h3 (-A) X Y hA' hX' hY' hM hXX hYY (Fin.rev l) (Fin.rev j) (Fin.rev i)
      (Fin.rev_lt_rev.2 hjl) (Fin.rev_lt_rev.2 hij) (by
        have := i.2
        rw [Fin.val_rev]
        omega)
    rw [change_neg hX hY hX' hY', change_neg hX hY hX' hY', change_neg hX hY hX' hY', Fin.rev_rev,
      Fin.rev_rev, Fin.rev_rev, rhs_neg hA hA'] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact alt_last h3 A X Y hA hX hY hM hXX hYY i j l hij hjl hl

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.engine_three
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.alt_pos
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.alt_end
