/-
LINK 3, part F. First variation of `F - L R` at an extremiser along two independent unitary
curves, and the resulting multipliers.
-/
import RitzK3.MultipliersE

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix Filter Topology
open scoped ComplexOrder

theorem ml_tr_diag {n : ℕ} (e : Fin n → ℝ) (Z : LkM n n) :
    (lkD e * Z).trace.re = ∑ i, e i * (Z i i).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.re_ofReal_mul]

/-- With distinct diagonal entries, a diagonalising frame is a permutation up to phases. -/
theorem ml_simple (a b : Fin 3 → ℝ) (W Z : LkM 3 3) (hW : Wᴴ * W = 1)
    (hinj : ∀ i j, a i = a j → i = j) (hb : ∀ i, b i = a (Fin.rev i))
    (h : lkD a = W * lkD b * Wᴴ) (i : Fin 3) :
    (Wᴴ * Z * W) i i = Z (Fin.rev i) (Fin.rev i) := by
  have h1 : lkD a * W = W * lkD b := by
    rw [h, Matrix.mul_assoc, hW, Matrix.mul_one]
  have h2 : ∀ p, p ≠ Fin.rev i → W p i = 0 := by
    intro p hp
    have h3 := congrFun (congrFun h1 p) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hb] at h3
    by_contra hne
    have h4 : (a p : ℂ) = a (Fin.rev i) := mul_right_cancel₀ hne (by rw [h3, mul_comm])
    exact hp (hinj _ _ (Complex.ofReal_inj.1 h4))
  have h5 : Star.star (W (Fin.rev i) i) * W (Fin.rev i) i = 1 := by
    have h6 := congrFun (congrFun hW i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i), Matrix.one_apply_eq] at h6
    · exact h6
    · intro p _ hp; rw [h2 p hp, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i), Matrix.mul_apply,
    Finset.sum_eq_single (Fin.rev i)]
  · rw [conjTranspose_apply]
    linear_combination Z (Fin.rev i) (Fin.rev i) * h5
  · intro p _ hp; rw [conjTranspose_apply, h2 p hp, star_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro p _ hp; rw [h2 p hp, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Derivative of a sine along a curve of Gram matrices with simple spectrum. -/
theorem ml_sine_quot {t : ℕ → ℝ} (htp : ∀ m, 0 < t m) (ht0 : Tendsto t atTop (𝓝 0))
    (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hinj : ∀ i j, c i = c j → i = j)
    (X Y : LkM 6 3) (hXY : Xᴴ * Y = lkD c) (Xm Ym : ℕ → LkM 6 3) (C1 : LkM 3 3)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hMm : ∀ m, (((Xm m)ᴴ * Ym m)ᴴ * ((Xm m)ᴴ * Ym m)).IsHermitian)
    (hD : MlD t (fun m => (Xm m)ᴴ * Ym m) (Xᴴ * Y) C1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : Fin 3, c j < 1 →
      Tendsto (fun m => ((sines (Xm (φ m)) (Ym (φ m)) (hMm (φ m))).getD (j : ℕ) 0 -
        (sines X Y hM).getD (j : ℕ) 0) / t (φ m)) atTop
        (𝓝 (-(c j * (C1 j j).re) / lkTau c j)) := by
  have hG := MlD.mul ht0 hD.star hD
  obtain ⟨φ, hφ, W, hW, -, hd, hq⟩ := ml_quot _ _ hM _ hMm htp ht0 hG
  refine ⟨φ, hφ, fun j hj => ?_⟩
  have h1 : (Xᴴ * Y)ᴴ * (Xᴴ * Y) = lkD fun i => c i ^ 2 := by
    rw [hXY, lkD_star, lkD_mul]
    exact congrArg lkD (funext fun i => (sq (c i)).symm)
  have h2 : Monotone fun i => c i ^ 2 := fun a b hab => pow_le_pow_left₀ (hc0 a) (hc hab) 2
  have h3 : ∀ i : Fin 3, (eigs _ hM).getD (i : ℕ) 0 = c (Fin.rev i) ^ 2 := fun i => by
    rw [lk_eigs_congr h1 hM (lkD_herm _)]
    exact lk_eigs_diag_mono (fun i => c i ^ 2) h2 (lkD_herm _) i
  have hrev : ((Fin.rev j : Fin 3) : ℕ) = 3 - 1 - (j : ℕ) := by
    rw [Fin.val_rev]; omega
  have hpos : 0 < 1 - c j ^ 2 := by nlinarith [hc0 j]
  have hs := ml_simple (fun i => c i ^ 2) _ W (C1ᴴ * (Xᴴ * Y) + (Xᴴ * Y)ᴴ * C1) hW
    (fun a b hab => hinj a b ((pow_left_inj₀ (hc0 a) (hc0 b) two_ne_zero).1 hab)) h3
    (h1.symm.trans hd) (Fin.rev j)
  rw [Fin.rev_rev] at hs
  have hval : ((C1ᴴ * (Xᴴ * Y) + (Xᴴ * Y)ᴴ * C1) j j).re = 2 * c j * (C1 j j).re := by
    rw [hXY, lkD_star, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      conjTranspose_apply, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul,
      Complex.star_def, Complex.conj_re]
    ring
  have hq1 := hq (Fin.rev j)
  rw [hs, hval, h3, Fin.rev_rev] at hq1
  have hq2 := ml_sqrt_quot (t := fun m => t (φ m)) (a0 := 1 - c j ^ 2)
    (a := fun m => 1 - (eigs _ (hMm (φ m))).getD ((Fin.rev j : Fin 3) : ℕ) 0)
    (q := -(2 * c j * (C1 j j).re)) hpos (fun m => htp _) (ht0.comp hφ.tendsto_atTop)
    (hq1.neg.congr fun m => by rw [← neg_div]; congr 1; ring)
  have e1 : -(2 * c j * (C1 j j).re) / (2 * Real.sqrt (1 - c j ^ 2)) =
      -(c j * (C1 j j).re) / lkTau c j := by
    rw [lkTau_of_lt c j j.2, show -(2 * c j * (C1 j j).re) = 2 * -(c j * (C1 j j).re) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [e1] at hq2
  refine hq2.congr fun m => ?_
  rw [lk_sines_principal X Y c hc hc0 hXY hM j, lk_sines_getD _ _ (hMm (φ m)) j j.2, hrev]

/-- **First variation.** -/
theorem ml_var (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (c : Fin 3 → ℝ) (L : ℝ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : StrictMono c)
    (hL : 0 ≤ L) (hs3 : spread A hA 3 = 0) (hmax : TotalBound 6 L)
    (hatt : total A X Y hX hY = L * bound A X Y hA hM) (h kap e : Fin 3 → ℝ)
    (hh : h = fun i : Fin 3 => (eigs _ hX).getD (i : ℕ) 0)
    (hk : kap = fun i : Fin 3 => (eigs _ hY).getD (i : ℕ) 0)
    (he : ∀ i, e i * e i = 1) (hsg : ∀ i, e i * (h i - kap i) = |h i - kap i|)
    (U V : LkM 3 3) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hHU : Xᴴ * A * X = U * lkD h * Uᴴ) (hKV : Yᴴ * A * Y = V * lkD kap * Vᴴ)
    (S S' : LkM 6 6) (hS : Sᴴ = -S) (hS' : S'ᴴ = -S') :
    ∃ M N : LkM 3 3, MlAdm (Xᴴ * A * X) U h e M ∧ MlAdm (Yᴴ * A * Y) V kap e N ∧
      (M * (Xᴴ * (A * S - S * A) * X)).trace.re - (N * (Yᴴ * (A * S' - S' * A) * Y)).trace.re +
        (lkD (fun l : Fin 3 => L * spread A hA ((l : ℕ) + 1) * c l / lkTau c l) *
          (Xᴴ * (S' - S) * Y)).trace.re ≤ 0 := by
  obtain ⟨t, htp, ht0⟩ : ∃ t : ℕ → ℝ, (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) :=
    ⟨fun m => 1 / ((m : ℝ) + 1), fun m => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨Q, hQ, hQD⟩ := ml_cayley S hS ht0
  obtain ⟨Q', hQ', hQD'⟩ := ml_cayley S' hS' ht0
  obtain ⟨Xm, hXm⟩ : ∃ Xm : ℕ → LkM 6 3, Xm = fun m => Q m * X := ⟨_, rfl⟩
  obtain ⟨Ym, hYm⟩ : ∃ Ym : ℕ → LkM 6 3, Ym = fun m => Q' m * Y := ⟨_, rfl⟩
  have dX : MlD t Xm X (S * X) := by
    have h1 := MlD.mul ht0 hQD (MlD.const X)
    rw [Matrix.one_mul, Matrix.mul_zero, add_zero] at h1
    rw [hXm]; exact h1
  have dY : MlD t Ym Y (S' * Y) := by
    have h1 := MlD.mul ht0 hQD' (MlD.const Y)
    rw [Matrix.one_mul, Matrix.mul_zero, add_zero] at h1
    rw [hYm]; exact h1
  have uX : ∀ m, (Xm m)ᴴ * Xm m = 1 := fun m => by
    rw [hXm]
    show (Q m * X)ᴴ * (Q m * X) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q m)ᴴ, hQ, Matrix.one_mul, hXX]
  have uY : ∀ m, (Ym m)ᴴ * Ym m = 1 := fun m => by
    rw [hYm]
    show (Q' m * Y)ᴴ * (Q' m * Y) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q' m)ᴴ, hQ', Matrix.one_mul, hYY]
  have dform : ∀ (Z : LkM 6 3) (R : LkM 6 6) (Zm : ℕ → LkM 6 3), Rᴴ = -R → MlD t Zm Z (R * Z) →
      MlD t (fun m => (Zm m)ᴴ * A * Zm m) (Zᴴ * A * Z) (Zᴴ * (A * R - R * A) * Z) := by
    intro Z R Zm hR hZ
    have h1 := MlD.mul ht0 (MlD.mul ht0 hZ.star (MlD.const A)) hZ
    have h2 : ((R * Z)ᴴ * A + Zᴴ * (0 : LkM 6 6)) * Z + Zᴴ * A * (R * Z) = Zᴴ * (A * R - R * A) * Z := by
      rw [conjTranspose_mul, hR, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [h2] at h1
    exact h1
  have dH := dform X S Xm hS dX
  have dK := dform Y S' Ym hS' dY
  have dC : MlD t (fun m => (Xm m)ᴴ * Ym m) (Xᴴ * Y) (Xᴴ * (S' - S) * Y) := by
    have h1 := MlD.mul ht0 dX.star dY
    have h2 : (S * X)ᴴ * Y + Xᴴ * (S' * Y) = Xᴴ * (S' - S) * Y := by
      rw [conjTranspose_mul, hS, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [h2] at h1
    exact h1
  have hHm : ∀ m, ((Xm m)ᴴ * A * Xm m).IsHermitian := fun m =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hKm : ∀ m, ((Ym m)ᴴ * A * Ym m).IsHermitian := fun m =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hMm : ∀ m, (((Xm m)ᴴ * Ym m)ᴴ * ((Xm m)ᴴ * Ym m)).IsHermitian := fun m =>
    isHermitian_conjTranspose_mul_self _
  obtain ⟨φ, hφ, U', hU', -, hHU', qH⟩ := ml_quot _ _ hX _ hHm htp ht0 dH
  obtain ⟨ψ, hψ, V', hV', -, hKV', qK⟩ := ml_quot _ _ hY _ (fun m => hKm (φ m))
    (fun m => htp (φ m)) (ht0.comp hφ.tendsto_atTop) (dK.comp hφ)
  obtain ⟨χ, hχ, qS⟩ := ml_sine_quot (t := fun m => t (φ (ψ m))) (fun m => htp _)
    ((ht0.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) c hc.monotone hc0
    (fun i j hij => hc.injective hij) X Y hXY (fun m => Xm (φ (ψ m))) (fun m => Ym (φ (ψ m)))
    _ hM (fun m => hMm _) ((dC.comp hφ).comp hψ)
  refine ⟨U' * lkD e * U'ᴴ, V' * lkD e * V'ᴴ,
    ml_adm_mem _ U U' h e he hU hU' hHU (by rw [hh]; exact hHU'),
    ml_adm_mem _ V V' kap e he hV hV' hKV (by rw [hk]; exact hKV'), ?_⟩
  have c01 : c 0 < 1 := (hc (by decide : (0 : Fin 3) < 2)).trans_le (hc1 2)
  have c11 : c 1 < 1 := (hc (by decide : (1 : Fin 3) < 2)).trans_le (hc1 2)
  have q0 := qS 0 c01
  have q1 := qS 1 c11
  -- limit of the quotients of `F - L R`
  have lH := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    ((((qH i).comp hψ.tendsto_atTop).comp hχ.tendsto_atTop).sub
      ((qK i).comp hχ.tendsto_atTop)).const_mul (e i)
  have lB := ((q0.const_mul (spread A hA 1)).add (q1.const_mul (spread A hA 2))).const_mul L
  have hle := le_of_tendsto' (lH.sub lB) (b := (0 : ℝ)) fun m => ?_
  · -- identify the limit
    have trM : ∀ (P : LkM 3 3) (Z : LkM 3 3), (P * lkD e * Pᴴ * Z).trace.re =
        ∑ i, e i * ((Pᴴ * Z * P) i i).re := by
      intro P Z
      rw [← ml_tr_diag, ml_tr_cyc, trace_mul_comm]
    rw [trM, trM, ml_tr_diag]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at hle ⊢
    rw [show (2 + 1 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl, hs3]
    refine le_trans (le_of_eq ?_) hle
    ring
  · -- the inequality at each step
    obtain ⟨n, hn⟩ : ∃ n, n = φ (ψ (χ m)) := ⟨_, rfl⟩
    have hT := hmax A (Xm n) (Ym n) hA (hHm n) (hKm n) (hMm n) (uX n) (uY n)
    have h1 : ∑ i : Fin 3, e i * ((eigs _ (hHm n)).getD (i : ℕ) 0 -
        (eigs _ (hKm n)).getD (i : ℕ) 0) ≤ total A (Xm n) (Ym n) (hHm n) (hKm n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases mul_self_eq_one_iff.1 (he i) with h | h
      · rw [h, one_mul]; exact le_abs_self _
      · rw [h, neg_one_mul]; exact neg_le_abs _
    have h2 : ∑ i : Fin 3, e i * (h i - kap i) = total A X Y hX hY := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsg, hh, hk]
    have h3 : ∀ (X Y : LkM 6 3) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), bound A X Y hA hM =
        spread A hA 1 * (sines X Y hM).getD 0 0 + spread A hA 2 * (sines X Y hM).getD 1 0 := by
      intro X Y hM
      unfold bound
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hs3, zero_mul,
        add_zero]
    have h4 := (h1.trans hT).trans_eq (congrArg (L * ·) (h3 _ _ _))
    have h5 := h2.trans (hatt.trans (congrArg (L * ·) (h3 _ _ _)))
    have htn := htp n
    have key : (∑ i : Fin 3, e i * ((eigs _ (hHm n)).getD (i : ℕ) 0 -
        (eigs _ (hKm n)).getD (i : ℕ) 0) - ∑ i : Fin 3, e i * (h i - kap i) -
        L * (spread A hA 1 * (sines _ _ (hMm n)).getD 0 0 +
          spread A hA 2 * (sines _ _ (hMm n)).getD 1 0) +
        L * (spread A hA 1 * (sines X Y hM).getD 0 0 +
          spread A hA 2 * (sines X Y hM).getD 1 0)) / t n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) htn.le
    refine le_trans (le_of_eq ?_) key
    subst hn
    rw [hh, hk]
    simp only [Function.comp, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

/-- **Multipliers and equations (E).** -/
theorem ml_mult (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (c : Fin 3 → ℝ) (L : ℝ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : StrictMono c)
    (hL : 0 ≤ L) (hs3 : spread A hA 3 = 0) (hmax : TotalBound 6 L)
    (hatt : total A X Y hX hY = L * bound A X Y hA hM) (h kap e g : Fin 3 → ℝ)
    (hh : h = fun i : Fin 3 => (eigs _ hX).getD (i : ℕ) 0)
    (hk : kap = fun i : Fin 3 => (eigs _ hY).getD (i : ℕ) 0)
    (he : ∀ i, e i * e i = 1) (hsg : ∀ i, e i * (h i - kap i) = |h i - kap i|)
    (hg : ∀ i : Fin 3, g i = L / 2 * spread A hA ((i : ℕ) + 1) * lkTau c i)
    (U V : LkM 3 3) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hHU : Xᴴ * A * X = U * lkD h * Uᴴ) (hKV : Yᴴ * A * Y = V * lkD kap * Vᴴ) :
    ∃ M N : LkM 3 3, MlAdm (Xᴴ * A * X) U h e M ∧ MlAdm (Yᴴ * A * Y) V kap e N ∧
      Yᴴ * A * X * M = lkD c * (Xᴴ * A * X * M - lkD g) ∧
      N * (Yᴴ * A * X) = (N * (Yᴴ * A * Y) + lkD g) * lkD c := by
  obtain ⟨M, N, aM, aN, h1, h2⟩ := ml_sep A hA X Y
    (fun l : Fin 3 => L * spread A hA ((l : ℕ) + 1) * c l / lkTau c l)
    {M | MlAdm (Xᴴ * A * X) U h e M} {N | MlAdm (Yᴴ * A * Y) V kap e N}
    (ml_adm_convex _ _ _ _) (ml_adm_convex _ _ _ _) (ml_adm_compact _ _ _ _)
    (ml_adm_compact _ _ _ _) (fun M hM => MlAdm.herm hM) (fun M hM => MlAdm.herm hM)
    (fun S S' hS hS' => ml_var A hA X Y c L hX hY hM hXX hYY hXY hc0 hc1 hc hL hs3 hmax hatt
      h kap e hh hk he hsg U V hU hV hHU hKV S S' hS hS')
  have aM : MlAdm (Xᴴ * A * X) U h e M := aM
  have aN : MlAdm (Yᴴ * A * Y) V kap e N := aN
  have hYX := lk_cos_symm X Y c hXY
  have hcg : ∀ l : Fin 3, c l * g l =
      L * spread A hA ((l : ℕ) + 1) * c l / lkTau c l * (1 - c l ^ 2) / 2 := by
    intro l
    have h3 : lkTau c l ^ 2 = 1 - c l ^ 2 := by
      rw [lkTau_of_lt c l l.2]
      exact Real.sq_sqrt (by nlinarith [hc0 l, hc1 l])
    rw [hg, ← h3]
    by_cases h4 : lkTau c l = 0
    · rw [h4]; simp
    · field_simp
  exact ⟨M, N, aM, aN, ml_eqX A X Y M _ c g hXX hYY hYX hcg aM.comm h1,
    ml_eqY A X Y N _ c g hXX hYY hYX hcg aN.comm h2⟩

end OMA.S_g_knyazev_argentati_sine.K3
