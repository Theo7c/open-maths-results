/- Step 16a (odd value tied on both sides): normalised data, the mirror symmetry,
inverse multipliers, identity (I). Indices 0,1,2 are the paper's 1,2,3. -/
import RitzK3.CoreTiedA

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- Normal form of step 16a: `H = -r + P f f*`, `K = -Q h h*`, `Y` stands for `T`. -/
structure BothData where
  c : Fin 3 → ℝ
  g : Fin 3 → ℝ
  f : Fin 3 → ℂ
  h : Fin 3 → ℂ
  M : Fin 3 → Fin 3 → ℂ
  N : Fin 3 → Fin 3 → ℂ
  Y : Fin 3 → Fin 3 → ℂ
  r : ℝ
  P : ℝ
  Q : ℝ
  c0 : 0 ≤ c 0
  c01 : c 0 < c 1
  c12 : c 1 < c 2
  g01 : g 1 < g 0
  g1 : 0 < g 1
  g2 : g 2 = 0
  r_pos : 0 < r
  P_pos : 0 < P
  Q_pos : 0 < Q
  val : P + Q - r = 2 * (g 0 + g 1)
  Mh : ∀ i j, conj (M i j) = M j i
  Nh : ∀ i j, conj (N i j) = N j i
  trM : M 0 0 + M 1 1 + M 2 2 = 1
  trN : N 0 0 + N 1 1 + N 2 2 = 1
  hf : conj (f 0) * f 0 + conj (f 1) * f 1 + conj (f 2) * f 2 = 1
  hh : conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1
  Mf : ∀ i, M i 0 * f 0 + M i 1 * f 1 + M i 2 * f 2 = f i
  Nf : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i
  eqX : ∀ i j, Y i 0 * M 0 j + Y i 1 * M 1 j + Y i 2 * M 2 j =
    c i * (-(r : ℂ) * M i j + P * f i * conj (f j)) - if i = j then (c j : ℂ) * g j else 0
  eqY : ∀ i j, N i 0 * Y 0 j + N i 1 * Y 1 j + N i 2 * Y 2 j =
    (-(Q : ℂ) * h i * conj (h j)) * c j + if i = j then (c j : ℂ) * g j else 0
  nodec : ∀ i, (∀ j, j ≠ i → f i * conj (f j) = 0 ∧ h i * conj (h j) = 0 ∧
    Y i j = 0 ∧ Y j i = 0) → False

/-- A Hermitian `N` with `N h = h`, `tr N = 1` that kills a nonzero vector is `h h*`. -/
theorem both_rank_one (N : Fin 3 → Fin 3 → ℂ) (h u : Fin 3 → ℂ)
    (Nh : ∀ i j, conj (N i j) = N j i) (tr : N 0 0 + N 1 1 + N 2 2 = 1)
    (hh : conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1)
    (Nf : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i)
    (u0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hu : ∀ i, N i 0 * u 0 + N i 1 * u 1 + N i 2 * u 2 = 0) (i j : Fin 3) :
    N i j = h i * conj (h j) := by
  have h0 : ¬ (h 0 = 0 ∧ h 1 = 0 ∧ h 2 = 0) := by
    rintro ⟨a, b, c⟩
    simp [a, b, c] at hh
  have f (k : Fin 3) := congrArg conj (Nf k)
  simp only [map_add, map_mul, Nh] at f
  have ho : conj (h 0) * u 0 + conj (h 1) * u 1 + conj (h 2) * u 2 = 0 := by
    linear_combination conj (h 0) * hu 0 + conj (h 1) * hu 1 + conj (h 2) * hu 2 -
      u 0 * f 0 - u 1 * f 1 - u 2 * f 2
  let P : Fin 3 → Fin 3 → ℂ := fun i j => N i j - h i * conj (h j)
  have Pu (i : Fin 3) : P i 0 * u 0 + P i 1 * u 1 + P i 2 * u 2 = 0 := by
    simp only [P]; linear_combination hu i - h i * ho
  have Ph (i : Fin 3) : P i 0 * h 0 + P i 1 * h 1 + P i 2 * h 2 = 0 := by
    simp only [P]; linear_combination Nf i - h i * hh
  have Pc (i j : Fin 3) : conj (P i j) = P j i := by
    simp only [P, map_sub, map_mul, Nh, Complex.conj_conj]; ring
  have Pt : P 0 0 + P 1 1 + P 2 2 = 0 := by
    simp only [P]; linear_combination tr - hh
  have m01 := TiedData.minor_zero (P 0) (P 1) h u 0 1 2 (Ph 0) (Ph 1) (Pu 0) (Pu 1) ho h0 u0
  have m02 := TiedData.minor_zero (P 0) (P 2) h u 0 2 1 (by linear_combination Ph 0)
    (by linear_combination Ph 2) (by linear_combination Pu 0) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => h0 ⟨t.1, t.2.2, t.2.1⟩)
    (fun t => u0 ⟨t.1, t.2.2, t.2.1⟩)
  have m12 := TiedData.minor_zero (P 1) (P 2) h u 1 2 0 (by linear_combination Ph 1)
    (by linear_combination Ph 2) (by linear_combination Pu 1) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => h0 ⟨t.2.2, t.1, t.2.1⟩)
    (fun t => u0 ⟨t.2.2, t.1, t.2.1⟩)
  have hs : ∑ i, ∑ j, conj (P i j) * P i j = 0 := by
    simp only [Fin.sum_univ_three, Pc]
    linear_combination (P 0 0 + P 1 1 + P 2 2) * Pt - 2 * m01 - 2 * m02 - 2 * m12
  simp only [← Complex.normSq_eq_conj_mul_self] at hs
  have hr : ∑ i, ∑ j, Complex.normSq (P i j) = 0 := by exact_mod_cast hs
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (P i j))).mp hr i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Complex.normSq_nonneg (P i j))).mp h1 j (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)

/-- Either `N = h h*`, or `N` has a Hermitian inverse `V` with `V h = h`, `tr V = 1`. -/
theorem both_inverse (N : Fin 3 → Fin 3 → ℂ) (h : Fin 3 → ℂ)
    (Nh : ∀ i j, conj (N i j) = N j i) (tr : N 0 0 + N 1 1 + N 2 2 = 1)
    (hh : conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1)
    (Nf : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i) :
    (∀ i j, N i j = h i * conj (h j)) ∨
    ∃ V : Fin 3 → Fin 3 → ℂ, (∀ i j, conj (V i j) = V j i) ∧ V 0 0 + V 1 1 + V 2 2 = 1 ∧
      (∀ i, V i 0 * h 0 + V i 1 * h 1 + V i 2 * h 2 = h i) ∧
      (∀ i j, N i 0 * V 0 j + N i 1 * V 1 j + N i 2 * V 2 j = if i = j then 1 else 0) ∧
      (∀ i j, V i 0 * N 0 j + V i 1 * N 1 j + V i 2 * N 2 j = if i = j then 1 else 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of N
  by_cases hd : A.det = 0
  · left
    obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    refine both_rank_one N h u Nh tr hh Nf ?_ ?_
    · rintro ⟨a, b, c⟩
      apply u0
      funext i
      fin_cases i
      exacts [a, b, c]
    · intro i
      have := congrFun hu i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      exact this
  right
  have hun : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have r1 := Matrix.mul_nonsing_inv A hun
  have r2 := Matrix.nonsing_inv_mul A hun
  have hA : A.IsHermitian := by
    ext i j
    exact Nh j i
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → Fin 3 → ℂ, ∀ i j, B i j = (A⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) i j :=
    ⟨fun i j => (A⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) i j, fun _ _ => rfl⟩
  have e1 (i j : Fin 3) : N i 0 * B 0 j + N i 1 * B 1 j + N i 2 * B 2 j =
      if i = j then 1 else 0 := by
    have := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ => B i j) r1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    simp only [hB]
    exact this
  have e2 (i j : Fin 3) : B i 0 * N 0 j + B i 1 * N 1 j + B i 2 * N 2 j =
      if i = j then 1 else 0 := by
    have := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ => B i j) r2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    simp only [hB]
    exact this
  refine ⟨B, fun i j => ?_, ?_, fun i => ?_, e1, e2⟩
  · rw [hB, hB]
    exact congrFun (congrFun hA.inv.eq j) i
  · -- `det (1 - N) = 0` gives `e2 = det`, and the trace of the adjugate is `e2`
    have hz : (1 - A).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨h, ?_, ?_⟩
      · intro hz
        simp [hz] at hh
      · funext i
        have := Nf i
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact this.symm
    have ht : B 0 0 + B 1 1 + B 2 2 =
        A.det⁻¹ * (A.adjugate 0 0 + A.adjugate 1 1 + A.adjugate 2 2) := by
      simp only [hB]
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have ha : A.adjugate 0 0 + A.adjugate 1 1 + A.adjugate 2 2 = A.det := by
      rw [Matrix.det_fin_three] at hz ⊢
      rw [Matrix.adjugate_fin_three]
      simp [A, Matrix.sub_apply] at hz ⊢
      linear_combination hz + tr
    rw [ht, ha, inv_mul_cancel₀ hd]
  · have d := TiedData.delta_sum h i 1
    have fl (k : Fin 3) := e2 i k
    simp only [eq_comm (a := i)] at fl
    linear_combination -(B i 0 * Nf 0 + B i 1 * Nf 1 + B i 2 * Nf 2) +
      h 0 * fl 0 + h 1 * fl 1 + h 2 * fl 2 + d

namespace BothData

variable (D : BothData)

theorem conjY (i j : Fin 3) (x : ℂ) :
    conj (if i = j then x else 0) = if j = i then conj x else 0 := by
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- The mirror `(X, Y, A) -> (Y, X, -A - r)`. -/
noncomputable def mirror : BothData where
  c := D.c
  g := D.g
  f := D.h
  h := D.f
  M := D.N
  N := D.M
  Y := fun i j => -conj (D.Y j i) - if i = j then (D.r : ℂ) * D.c j else 0
  r := D.r
  P := D.Q
  Q := D.P
  c0 := D.c0
  c01 := D.c01
  c12 := D.c12
  g01 := D.g01
  g1 := D.g1
  g2 := D.g2
  r_pos := D.r_pos
  P_pos := D.Q_pos
  Q_pos := D.P_pos
  val := by linarith [D.val]
  Mh := D.Nh
  Nh := D.Mh
  trM := D.trN
  trN := D.trM
  hf := D.hh
  hh := D.hf
  Mf := D.Nf
  Nf := D.Mf
  eqX := by
    intro i j
    have e := congrArg conj (D.eqY j i)
    simp only [map_add, map_mul, map_neg, D.Nh, Complex.conj_conj, Complex.conj_ofReal, conjY] at e
    have d := TiedData.delta_sum (fun k => D.N k j) i (D.r * D.c i)
    have fl (k : Fin 3) : (if i = k then (D.r : ℂ) * D.c k else 0) =
        if k = i then (D.r : ℂ) * D.c i else 0 := by
      by_cases h : i = k
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    have fl2 : (if i = j then (D.c i : ℂ) * D.g i else 0) =
        if i = j then (D.c j : ℂ) * D.g j else 0 := by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [fl2] at e
    beta_reduce at d
    simp only [fl]
    linear_combination -e - d
  eqY := by
    intro i j
    have e := congrArg conj (D.eqX j i)
    simp only [map_add, map_sub, map_mul, map_neg, D.Mh, Complex.conj_conj, Complex.conj_ofReal,
      conjY] at e
    have d := TiedData.delta_sum (fun k => D.M i k) j (D.r * D.c j)
    have fl2 : (if i = j then (D.c i : ℂ) * D.g i else 0) =
        if i = j then (D.c j : ℂ) * D.g j else 0 := by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [fl2] at e
    beta_reduce at d
    linear_combination -e - d
  nodec := by
    intro i hi
    apply D.nodec i
    intro j hj
    obtain ⟨a, b, c, d⟩ := hi j hj
    simp only [if_neg hj, if_neg (Ne.symm hj), sub_zero, neg_eq_zero] at c d
    exact ⟨b, a, TiedData.conjz d, TiedData.conjz c⟩

theorem c1pos : 0 < D.c 1 := D.c0.trans_lt D.c01
theorem c2pos : 0 < D.c 2 := D.c1pos.trans D.c12
theorem g0pos : 0 < D.g 0 := D.g1.trans D.g01
theorem c1ne : (D.c 1 : ℂ) ≠ 0 := by exact_mod_cast D.c1pos.ne'
theorem c2ne : (D.c 2 : ℂ) ≠ 0 := by exact_mod_cast D.c2pos.ne'
theorem g0ne : (D.g 0 : ℂ) ≠ 0 := by exact_mod_cast D.g0pos.ne'
theorem g1ne : (D.g 1 : ℂ) ≠ 0 := by exact_mod_cast D.g1.ne'
theorem g2c : (D.g 2 : ℂ) = 0 := by rw [D.g2, Complex.ofReal_zero]
theorem valc : (D.P : ℂ) + D.Q - D.r = 2 * (D.g 0 + D.g 1) := by exact_mod_cast D.val
theorem csq_ne : (D.c 1 : ℂ) ^ 2 - (D.c 0 : ℂ) ^ 2 ≠ 0 := by
  have h : D.c 1 ^ 2 - D.c 0 ^ 2 ≠ 0 := by nlinarith [D.c0, D.c01]
  exact_mod_cast h

/-- First equation applied to `f`. -/
theorem Yf (i : Fin 3) : D.Y i 0 * D.f 0 + D.Y i 1 * D.f 1 + D.Y i 2 * D.f 2 =
    D.c i * (D.P - D.r - D.g i) * D.f i := by
  have d := TiedData.delta_sum D.f i (D.c i * D.g i)
  have fl (k : Fin 3) : (if i = k then (D.c k : ℂ) * D.g k else 0) =
      if k = i then (D.c i : ℂ) * D.g i else 0 := by
    by_cases h : i = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have e (k : Fin 3) := D.eqX i k
  simp only [fl] at e
  linear_combination -(D.Y i 0 * D.Mf 0 + D.Y i 1 * D.Mf 1 + D.Y i 2 * D.Mf 2) +
    D.f 0 * e 0 + D.f 1 * e 1 + D.f 2 * e 2 - D.c i * D.r * D.Mf i +
    D.c i * D.P * D.f i * D.hf - d

theorem hY (j : Fin 3) :
    conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j + conj (D.h 2) * D.Y 2 j =
      conj (D.h j) * D.c j * (D.g j - D.Q) := by
  have f (k : Fin 3) := congrArg conj (D.Nf k)
  simp only [map_add, map_mul, D.Nh] at f
  have d := TiedData.delta_sum (fun k => conj (D.h k)) j (D.c j * D.g j)
  beta_reduce at d
  linear_combination conj (D.h 0) * D.eqY 0 j + conj (D.h 1) * D.eqY 1 j +
    conj (D.h 2) * D.eqY 2 j - D.Y 0 j * f 0 - D.Y 1 j * f 1 - D.Y 2 j * f 2 + d -
    D.Q * conj (D.h j) * D.c j * D.hh

/-- (I). -/
theorem idI : D.g 1 * D.c 0 * (conj (D.h 0) * D.f 0) + D.g 0 * D.c 1 * (conj (D.h 1) * D.f 1) +
    (D.g 0 + D.g 1) * D.c 2 * (conj (D.h 2) * D.f 2) = 0 := by
  have g2 := D.g2c
  linear_combination (conj (D.h 0) * D.Yf 0 + conj (D.h 1) * D.Yf 1 + conj (D.h 2) * D.Yf 2 -
    D.f 0 * D.hY 0 - D.f 1 * D.hY 1 - D.f 2 * D.hY 2) * (-1 / 2 : ℂ) -
    (D.c 0 * conj (D.h 0) * D.f 0 + D.c 1 * conj (D.h 1) * D.f 1 +
      D.c 2 * conj (D.h 2) * D.f 2) / 2 * D.valc + D.c 2 * conj (D.h 2) * D.f 2 * g2

/-- Case 3(b): `M = f f*`. -/
theorem singularM (hM : ∀ i j, D.M i j = D.f i * conj (D.f j)) : False := by
  have key (i j : Fin 3) : (D.c i : ℂ) * D.g i * D.f i * conj (D.f j) =
      if i = j then (D.c j : ℂ) * D.g j else 0 := by
    have e := D.eqX i j
    simp only [hM] at e
    linear_combination conj (D.f j) * D.Yf i - e
  have k11 := key 1 1
  rw [if_pos rfl] at k11
  have n11 := D.c1ne
  have hcg := mul_ne_zero D.c1ne D.g1ne
  have hne : (D.c 1 : ℂ) * D.g 1 * D.f 1 * conj (D.f 1) ≠ 0 := by rw [k11]; exact hcg
  have f1b := right_ne_zero_of_mul hne
  have f1' := left_ne_zero_of_mul hne
  have f1 := right_ne_zero_of_mul f1'
  have fb (j : Fin 3) (hj : j ≠ 1) : conj (D.f j) = 0 := by
    have k := key 1 j
    rw [if_neg (Ne.symm hj)] at k
    exact (mul_eq_zero.mp k).resolve_left f1'
  have f0 := TiedData.conjz (fb 0 (by decide))
  have f2 := TiedData.conjz (fb 2 (by decide))
  have c0 : (D.c 0 : ℂ) = 0 := by
    have k := key 0 0
    rw [if_pos rfl, f0, mul_zero, zero_mul] at k
    exact (mul_eq_zero.mp k.symm).resolve_right D.g0ne
  have h1 : conj (D.h 1) = 0 := by
    have i := D.idI
    rw [f0, f2] at i
    apply (mul_eq_zero.mp (_ : _ * (D.g 0 * D.c 1 * D.f 1) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero D.g0ne D.c1ne) f1)
    linear_combination i
  have Yc (i : Fin 3) (hi : i ≠ 1) : D.Y i 1 = 0 := by
    have y := D.Yf i
    have fi : D.f i = 0 := TiedData.conjz (fb i hi)
    rw [f0, f2, fi] at y
    simp only [mul_zero, zero_add, add_zero] at y
    exact (mul_eq_zero.mp y).resolve_right f1
  have e1 (i : Fin 3) : D.N i 1 * D.Y 1 1 = if i = 1 then (D.c 1 : ℂ) * D.g 1 else 0 := by
    have e := D.eqY i 1
    rw [Yc 0 (by decide), Yc 2 (by decide), h1] at e
    linear_combination e
  have e11 := e1 1
  rw [if_pos rfl] at e11
  have hne2 : D.N 1 1 * D.Y 1 1 ≠ 0 := by rw [e11]; exact hcg
  have N1 (i : Fin 3) (hi : i ≠ 1) : D.N 1 i = 0 := by
    have e := e1 i
    rw [if_neg hi] at e
    rw [← D.Nh i 1, (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul hne2), map_zero]
  apply D.nodec 1
  intro j hj
  refine ⟨by rw [fb j hj, mul_zero], by rw [TiedData.conjz h1, zero_mul], ?_, Yc j hj⟩
  have e := D.eqY 1 j
  rw [if_neg (Ne.symm hj), N1 0 (by decide), N1 2 (by decide), TiedData.conjz h1] at e
  apply (mul_eq_zero.mp (_ : D.N 1 1 * _ = 0)).resolve_left (left_ne_zero_of_mul hne2)
  linear_combination e

end BothData
end OMA.S_g_knyazev_argentati_sine.K3
