/- Step 15 (odd value tied on exactly one side): normalised entry-level data and the
identities (a), (R), (Sym), (e), (f), (Z), then case 15C. Indices 0,1,2 are the paper's 1,2,3. -/
import RitzK3.CoreTied

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- Normal form of step 15 after the shift: `M = 1 - 2 a a*`, `H a = -r a`, `K = q h h*`.
`q = 0` is the triple tie, where `h` carries no information. -/
structure TiedData where
  c : Fin 3 → ℝ
  g : Fin 3 → ℝ
  H : Fin 3 → Fin 3 → ℂ
  N : Fin 3 → Fin 3 → ℂ
  a : Fin 3 → ℂ
  h : Fin 3 → ℂ
  r : ℝ
  q : ℝ
  Y : Fin 3 → Fin 3 → ℂ
  c0 : 0 ≤ c 0
  c01 : c 0 < c 1
  c12 : c 1 < c 2
  g01 : g 1 < g 0
  g1 : 0 < g 1
  g2 : g 2 = 0
  r_pos : 0 < r
  qr : q + r ≠ 0
  Hh : ∀ i j, conj (H i j) = H j i
  Nh : ∀ i j, conj (N i j) = N j i
  /-- `Y = T = C (H - G M)` -/
  Yeq : ∀ i j, Y i j = c i * (H i j - g i * ((if i = j then 1 else 0) - 2 * a i * conj (a j)))
  ha : conj (a 0) * a 0 + conj (a 1) * a 1 + conj (a 2) * a 2 = 1
  Ha : ∀ i, H i 0 * a 0 + H i 1 * a 1 + H i 2 * a 2 = -(r : ℂ) * a i
  key : ∀ i j, N i 0 * Y 0 j + N i 1 * Y 1 j + N i 2 * Y 2 j =
    q * h i * (conj (h j) * c j) + if i = j then (c j : ℂ) * g j else 0
  trN : N 0 0 + N 1 1 + N 2 2 = 1
  val : H 0 0 + H 1 1 + H 2 2 + 2 * r - q = 2 * (g 0 + g 1)
  Ndiag : ∀ i, (N i i).re ≤ 1
  hn : q ≠ 0 → conj (h 0) * h 0 + conj (h 1) * h 1 + conj (h 2) * h 2 = 1
  Nfix : q ≠ 0 → ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i
  low : q < 0 → ∃ (l : ℝ) (w : Fin 3 → ℂ), l < -r ∧ (∃ i, w i ≠ 0) ∧
    ∀ i, H i 0 * w 0 + H i 1 * w 1 + H i 2 * w 2 = (l : ℂ) * w i
  nodec : ∀ i, (∀ j, j ≠ i → H i j = 0 ∧ q * h i * conj (h j) = 0 ∧ Y i j = 0 ∧ Y j i = 0) → False

namespace TiedData

variable (D : TiedData)

theorem c1pos : 0 < D.c 1 := D.c0.trans_lt D.c01
theorem c2pos : 0 < D.c 2 := D.c1pos.trans D.c12
theorem g0pos : 0 < D.g 0 := D.g1.trans D.g01
theorem c1ne : (D.c 1 : ℂ) ≠ 0 := by exact_mod_cast D.c1pos.ne'
theorem c2ne : (D.c 2 : ℂ) ≠ 0 := by exact_mod_cast D.c2pos.ne'
theorem g0ne : (D.g 0 : ℂ) ≠ 0 := by exact_mod_cast D.g0pos.ne'
theorem g1ne : (D.g 1 : ℂ) ≠ 0 := by exact_mod_cast D.g1.ne'
theorem g2c : (D.g 2 : ℂ) = 0 := by rw [D.g2, Complex.ofReal_zero]
theorem csq_ne : (D.c 1 : ℂ) ^ 2 - (D.c 0 : ℂ) ^ 2 ≠ 0 := by
  have h : D.c 1 ^ 2 - D.c 0 ^ 2 ≠ 0 := by nlinarith [D.c0, D.c01]
  exact_mod_cast h

theorem Yoff {i j : Fin 3} (hij : i ≠ j) :
    D.Y i j = D.c i * (D.H i j + 2 * D.g i * D.a i * conj (D.a j)) := by
  rw [D.Yeq, if_neg hij]; ring

theorem Ydiag (i : Fin 3) :
    D.Y i i = D.c i * (D.H i i - D.g i + 2 * D.g i * D.a i * conj (D.a i)) := by
  rw [D.Yeq, if_pos rfl]; ring

theorem conjz {x : ℂ} (h : conj x = 0) : x = 0 := (map_eq_zero (starRingEnd ℂ)).mp h

theorem Hrev {i j : Fin 3} (h : D.H i j = 0) : D.H j i = 0 := by
  rw [← D.Hh i j, h, map_zero]

theorem delta_sum (y : Fin 3 → ℂ) (j : Fin 3) (x : ℂ) :
    y 0 * (if 0 = j then x else 0) + y 1 * (if 1 = j then x else 0) +
      y 2 * (if 2 = j then x else 0) = y j * x := by
  fin_cases j <;> simp

/-- (R), adjoint form. -/
theorem idR (hq : D.q ≠ 0) (j : Fin 3) :
    conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j + conj (D.h 2) * D.Y 2 j =
      (D.q + D.g j) * (conj (D.h j) * D.c j) := by
  have f (k : Fin 3) := congrArg conj (D.Nfix hq k)
  simp only [map_add, map_mul, D.Nh] at f
  have d := delta_sum (fun k => conj (D.h k)) j (D.c j * D.g j)
  beta_reduce at d
  linear_combination conj (D.h 0) * D.key 0 j + conj (D.h 1) * D.key 1 j +
    conj (D.h 2) * D.key 2 j - D.Y 0 j * f 0 - D.Y 1 j * f 1 - D.Y 2 j * f 2 + d +
    D.q * (conj (D.h j) * D.c j) * D.hn hq

/-- `T a = C (G - r) a`. -/
theorem Ya (i : Fin 3) :
    D.Y i 0 * D.a 0 + D.Y i 1 * D.a 1 + D.Y i 2 * D.a 2 = D.c i * (D.g i - D.r) * D.a i := by
  have d := delta_sum D.a i 1
  have e (j : Fin 3) : (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 := by
    simp only [eq_comm]
  simp only [D.Yeq, e]
  linear_combination D.c i * D.Ha i - D.c i * D.g i * d + 2 * D.c i * D.g i * D.a i * D.ha

/-- (a): `h* C a = 0`. -/
theorem idA (hq : D.q ≠ 0) :
    conj (D.h 0) * D.c 0 * D.a 0 + conj (D.h 1) * D.c 1 * D.a 1 +
      conj (D.h 2) * D.c 2 * D.a 2 = 0 := by
  have hqr : (D.q : ℂ) + D.r ≠ 0 := by exact_mod_cast D.qr
  apply (mul_eq_zero.mp _).resolve_left hqr
  linear_combination conj (D.h 0) * D.Ya 0 + conj (D.h 1) * D.Ya 1 + conj (D.h 2) * D.Ya 2 -
    D.a 0 * D.idR hq 0 - D.a 1 * D.idR hq 1 - D.a 2 * D.idR hq 2

/-- (Sym). -/
theorem sym {i j : Fin 3} (hij : i ≠ j) :
    D.H i j * (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) +
      2 * D.a i * conj (D.a j) * (D.g j * (D.g j * D.c j ^ 2) - D.g i * (D.g i * D.c i ^ 2)) +
      D.q * (D.g i - D.g j) * (D.c i * D.h i) * (D.c j * conj (D.h j)) = 0 := by
  have k1 (k : Fin 3) := D.key k j
  have k2 (k : Fin 3) := congrArg conj (D.key k i)
  simp only [map_add, map_mul, D.Nh, Complex.conj_conj, Complex.conj_ofReal, apply_ite conj,
    map_zero] at k2
  have d1 := delta_sum (fun k => conj (D.Y k i)) j (D.c j * D.g j)
  have d2 := delta_sum (fun k => D.Y k j) i (D.c i * D.g i)
  beta_reduce at d1 d2
  have r1 : (D.q : ℂ) * (conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j +
      conj (D.h 2) * D.Y 2 j) = D.q * ((D.q + D.g j) * (conj (D.h j) * D.c j)) := by
    by_cases hq : D.q = 0
    · simp [hq]
    · rw [D.idR hq j]
  have r2 : (D.q : ℂ) * (D.h 0 * conj (D.Y 0 i) + D.h 1 * conj (D.Y 1 i) +
      D.h 2 * conj (D.Y 2 i)) = D.q * ((D.q + D.g i) * (D.h i * D.c i)) := by
    by_cases hq : D.q = 0
    · simp [hq]
    · have := congrArg conj (D.idR hq i)
      simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal] at this
      rw [this]
  have y1 : conj (D.Y j i) = D.c j * (D.H i j + 2 * D.g j * D.a i * conj (D.a j)) := by
    rw [D.Yoff (Ne.symm hij)]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat, D.Hh]
    ring
  have y2 := D.Yoff hij
  rw [y1] at d1
  rw [y2] at d2
  linear_combination -(conj (D.Y 0 i) * k1 0 + conj (D.Y 1 i) * k1 1 + conj (D.Y 2 i) * k1 2) +
    (D.Y 0 j * k2 0 + D.Y 1 j * k2 1 + D.Y 2 j * k2 2) - d1 + d2 -
    (conj (D.h j) * D.c j) * r2 + (D.h i * D.c i) * r1

/-- (e), without division: `c_i^2 T_i2 = c_i q p_i conj p_2`. -/
theorem idE {i : Fin 3} (hi : i ≠ 2) :
    (D.c i : ℂ) ^ 2 * (D.H i 2 + 2 * D.g i * D.a i * conj (D.a 2)) =
      D.q * (D.c i * D.h i) * (D.c 2 * conj (D.h 2)) := by
  have hg : (D.g i : ℂ) ≠ 0 := by
    fin_cases i
    · exact D.g0ne
    · exact D.g1ne
    · exact (hi rfl).elim
  have s := D.sym hi
  rw [D.g2c] at s
  apply mul_left_cancel₀ hg
  linear_combination -s

theorem idE' {i : Fin 3} (hi : i ≠ 2) :
    (D.c i : ℂ) ^ 2 * (D.H 2 i + 2 * D.g i * D.a 2 * conj (D.a i)) =
      D.q * (D.c i * conj (D.h i)) * (D.c 2 * D.h 2) := by
  have h := congrArg conj (D.idE hi)
  simp only [map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal, map_ofNat,
    D.Hh] at h
  linear_combination h

/-- Two rows killing two orthogonal nonzero vectors are parallel. -/
theorem minor_zero (x y h u : Fin 3 → ℂ) (i j k : Fin 3)
    (hx : x i * h i + x j * h j + x k * h k = 0) (hy : y i * h i + y j * h j + y k * h k = 0)
    (ux : x i * u i + x j * u j + x k * u k = 0) (uy : y i * u i + y j * u j + y k * u k = 0)
    (ho : conj (h i) * u i + conj (h j) * u j + conj (h k) * u k = 0)
    (h0 : ¬ (h i = 0 ∧ h j = 0 ∧ h k = 0)) (u0 : ¬ (u i = 0 ∧ u j = 0 ∧ u k = 0)) :
    x i * y j - x j * y i = 0 := by
  by_contra hm
  set m := x i * y j - x j * y i with hmdef
  set mi := x j * y k - x k * y j with hmi
  set mj := x k * y i - x i * y k with hmj
  have hi : h i * m = h k * mi := by rw [hmdef, hmi]; linear_combination y j * hx - x j * hy
  have hj : h j * m = h k * mj := by rw [hmdef, hmj]; linear_combination x i * hy - y i * hx
  have ui : u i * m = u k * mi := by rw [hmdef, hmi]; linear_combination y j * ux - x j * uy
  have uj : u j * m = u k * mj := by rw [hmdef, hmj]; linear_combination x i * uy - y i * ux
  have hk0 : h k ≠ 0 := fun hz => h0 ⟨by simpa [hz, hm] using hi, by simpa [hz, hm] using hj, hz⟩
  have uk0 : u k ≠ 0 := fun hz => u0 ⟨by simpa [hz, hm] using ui, by simpa [hz, hm] using uj, hz⟩
  have ci := congrArg conj hi
  have cj := congrArg conj hj
  simp only [map_mul] at ci cj
  have hs : conj (h k) * u k * (conj mi * mi + conj mj * mj + conj m * m) = 0 := by
    linear_combination conj m * m * ho - conj (h i) * conj m * ui - conj (h j) * conj m * uj -
      u k * mi * ci - u k * mj * cj
  have hs' := (mul_eq_zero.mp hs).resolve_left
    (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hk0) uk0)
  simp only [← Complex.normSq_eq_conj_mul_self] at hs'
  have hr : Complex.normSq mi + Complex.normSq mj + Complex.normSq m = 0 := by exact_mod_cast hs'
  have := Complex.normSq_pos.mpr hm
  linarith [Complex.normSq_nonneg mi, Complex.normSq_nonneg mj]

theorem h_ne (hq : D.q ≠ 0) : ¬ (D.h 0 = 0 ∧ D.h 1 = 0 ∧ D.h 2 = 0) := by
  rintro ⟨a, b, c⟩
  simpa [a, b, c] using D.hn hq

/-- If `N` kills a nonzero vector then `N = h h*`. -/
theorem N_rank_one (hq : D.q ≠ 0) (u : Fin 3 → ℂ) (u0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hu : ∀ i, D.N i 0 * u 0 + D.N i 1 * u 1 + D.N i 2 * u 2 = 0) (i j : Fin 3) :
    D.N i j = D.h i * conj (D.h j) := by
  have f (k : Fin 3) := congrArg conj (D.Nfix hq k)
  simp only [map_add, map_mul, D.Nh] at f
  have ho : conj (D.h 0) * u 0 + conj (D.h 1) * u 1 + conj (D.h 2) * u 2 = 0 := by
    linear_combination conj (D.h 0) * hu 0 + conj (D.h 1) * hu 1 + conj (D.h 2) * hu 2 -
      u 0 * f 0 - u 1 * f 1 - u 2 * f 2
  let P : Fin 3 → Fin 3 → ℂ := fun i j => D.N i j - D.h i * conj (D.h j)
  have Pu (i : Fin 3) : P i 0 * u 0 + P i 1 * u 1 + P i 2 * u 2 = 0 := by
    simp only [P]; linear_combination hu i - D.h i * ho
  have Ph (i : Fin 3) : P i 0 * D.h 0 + P i 1 * D.h 1 + P i 2 * D.h 2 = 0 := by
    simp only [P]; linear_combination D.Nfix hq i - D.h i * D.hn hq
  have Pc (i j : Fin 3) : conj (P i j) = P j i := by
    simp only [P, map_sub, map_mul, D.Nh, Complex.conj_conj]; ring
  have Pt : P 0 0 + P 1 1 + P 2 2 = 0 := by
    simp only [P]; linear_combination D.trN - D.hn hq
  have m01 := minor_zero (P 0) (P 1) D.h u 0 1 2 (Ph 0) (Ph 1) (Pu 0) (Pu 1) ho (D.h_ne hq) u0
  have m02 := minor_zero (P 0) (P 2) D.h u 0 2 1 (by linear_combination Ph 0)
    (by linear_combination Ph 2) (by linear_combination Pu 0) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => D.h_ne hq ⟨t.1, t.2.2, t.2.1⟩)
    (fun t => u0 ⟨t.1, t.2.2, t.2.1⟩)
  have m12 := minor_zero (P 1) (P 2) D.h u 1 2 0 (by linear_combination Ph 1)
    (by linear_combination Ph 2) (by linear_combination Pu 1) (by linear_combination Pu 2)
    (by linear_combination ho) (fun t => D.h_ne hq ⟨t.2.2, t.1, t.2.1⟩)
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

/-- (f): then `h` is a multiple of `e_1`, and this needs `c_0 = 0`. -/
theorem idF (hq : D.q ≠ 0) (u : Fin 3 → ℂ) (u0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hu : ∀ i, D.N i 0 * u 0 + D.N i 1 * u 1 + D.N i 2 * u 2 = 0) :
    D.h 0 = 0 ∧ D.h 2 = 0 ∧ D.c 0 = 0 := by
  have hN := D.N_rank_one hq u u0 hu
  let s : Fin 3 → ℂ := fun j => conj (D.h 0) * D.Y 0 j + conj (D.h 1) * D.Y 1 j +
    conj (D.h 2) * D.Y 2 j - D.q * (conj (D.h j) * D.c j)
  have hs (i j : Fin 3) : D.h i * s j = if i = j then (D.c j : ℂ) * D.g j else 0 := by
    have k := D.key i j
    simp only [hN] at k
    simp only [s]
    linear_combination k
  have h11 := hs 1 1
  rw [if_pos rfl] at h11
  have hne : D.h 1 * s 1 ≠ 0 := by rw [h11]; exact mul_ne_zero D.c1ne D.g1ne
  have s1 := right_ne_zero_of_mul hne
  have h1 := left_ne_zero_of_mul hne
  have h01 := hs 0 1
  rw [if_neg (by decide)] at h01
  have h21 := hs 2 1
  rw [if_neg (by decide)] at h21
  have z0 := (mul_eq_zero.mp h01).resolve_right s1
  refine ⟨z0, (mul_eq_zero.mp h21).resolve_right s1, ?_⟩
  have h00 := hs 0 0
  rw [if_pos rfl, z0, zero_mul] at h00
  exact_mod_cast (mul_eq_zero.mp h00.symm).resolve_right D.g0ne

/-- Decoupling at a coordinate where `a_i conj a_j` vanishes. -/
theorem dec (i : Fin 3) (H1 : ∀ j, j ≠ i → D.H i j = 0)
    (H2 : ∀ j, j ≠ i → (D.q : ℂ) * D.h i * conj (D.h j) = 0)
    (H3 : ∀ j, j ≠ i → D.a i * conj (D.a j) = 0) : False := by
  apply D.nodec i
  intro j hj
  have e := congrArg conj (H3 j hj)
  simp only [map_mul, map_zero, Complex.conj_conj] at e
  refine ⟨H1 j hj, H2 j hj, ?_, ?_⟩
  · rw [D.Yoff (Ne.symm hj), H1 j hj]; linear_combination 2 * D.c i * D.g i * H3 j hj
  · rw [D.Yoff hj, D.Hrev (H1 j hj)]; linear_combination 2 * D.c j * D.g j * e

theorem qh_zero {i : Fin 3} (hc : (D.c i : ℂ) ≠ 0)
    (h : D.q ≠ 0 → conj (D.h i) * D.c i * D.a i = 0) (ha : D.a i ≠ 0) :
    (D.q : ℂ) * D.h i = 0 := by
  by_cases hq : D.q = 0
  · simp [hq]
  · have := (mul_eq_zero.mp ((mul_eq_zero.mp (h hq)).resolve_right ha)).resolve_right hc
    rw [conjz this, mul_zero]

/-- `a` is supported at one coordinate with nonzero cosine. -/
theorem single (i : Fin 3) (hc : (D.c i : ℂ) ≠ 0) (hz : ∀ j, j ≠ i → D.a j = 0) : False := by
  have hsum (f : Fin 3 → ℂ) : f 0 * D.a 0 + f 1 * D.a 1 + f 2 * D.a 2 = f i * D.a i := by
    have : ∑ j, f j * D.a j = f i * D.a i :=
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero])
        (fun h => (h (Finset.mem_univ i)).elim)
    rwa [Fin.sum_univ_three] at this
  have hai : D.a i ≠ 0 := by
    intro h0
    have := (hsum (fun j => conj (D.a j))).symm.trans D.ha
    simp [h0] at this
  have qh := D.qh_zero hc (fun hq => (hsum (fun j => conj (D.h j) * D.c j)).symm.trans (D.idA hq)) hai
  have hH (j : Fin 3) (hj : j ≠ i) : D.H j i = 0 := by
    have := (hsum (D.H j)).symm.trans (D.Ha j)
    rw [hz j hj, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hai
  exact D.dec i (fun j hj => D.Hrev (hH j hj)) (fun j _ => by rw [qh, zero_mul])
    (fun j hj => by rw [hz j hj, map_zero, mul_zero])

/-- 15C, zero at coordinate 2. -/
theorem case15C_two (hc : (D.c 0 : ℂ) ≠ 0) (h2 : D.a 2 = 0) : False := by
  by_cases a0 : D.a 0 = 0
  · exact D.single 1 D.c1ne (fun j hj => by fin_cases j <;> first | exact a0 | exact h2 | exact (hj rfl).elim)
  by_cases a1 : D.a 1 = 0
  · exact D.single 0 hc (fun j hj => by fin_cases j <;> first | exact a1 | exact h2 | exact (hj rfl).elim)
  have e0 := D.idE' (by decide : (0 : Fin 3) ≠ 2)
  have e1 := D.idE' (by decide : (1 : Fin 3) ≠ 2)
  simp only [h2, mul_zero, zero_mul, add_zero] at e0 e1
  have hp (i : Fin 3) (hi : i ≠ 2) : (D.q : ℂ) * D.h 2 * conj (D.h i) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    have ia := D.idA hq
    have row := D.Ha 2
    simp only [h2, mul_zero, add_zero] at ia row
    have hz : (D.q : ℂ) * D.h 2 * conj (D.h 0) * (D.c 0 * D.a 0 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2)) = 0 := by
      linear_combination D.c 0 ^ 2 * D.c 1 ^ 2 * row - D.c 1 ^ 2 * D.a 0 * e0 -
        D.c 0 ^ 2 * D.a 1 * e1 - D.q * D.h 2 * D.c 2 * D.c 0 ^ 2 * ia
    have h0 := (mul_eq_zero.mp hz).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc a0) D.c2ne) D.csq_ne)
    have h1 : (D.q : ℂ) * D.h 2 * conj (D.h 1) = 0 := by
      apply (mul_eq_zero.mp (_ : _ * (D.c 1 * D.a 1) = 0)).resolve_right (mul_ne_zero D.c1ne a1)
      linear_combination D.q * D.h 2 * ia - D.c 0 * D.a 0 * h0
    fin_cases i
    · exact h0
    · exact h1
    · exact (hi rfl).elim
  apply D.dec 2 _ hp (fun j _ => by rw [h2, zero_mul])
  intro j hj
  fin_cases j
  · change D.H 2 0 = 0
    apply (mul_eq_zero.mp (_ : (D.c 0 : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hc)
    linear_combination e0 + D.c 0 * D.c 2 * hp 0 (by decide)
  · change D.H 2 1 = 0
    apply (mul_eq_zero.mp (_ : (D.c 1 : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 D.c1ne)
    linear_combination e1 + D.c 1 * D.c 2 * hp 1 (by decide)
  · exact (hj rfl).elim

/-- 15C, zero at coordinate `i = 0` or `1`; `j` is the other one. -/
theorem case15C_low (i j : Fin 3) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (hc : (D.c 0 : ℂ) ≠ 0) (hi : D.a i = 0) (hj : D.a j ≠ 0) (h2 : D.a 2 ≠ 0) : False := by
  have i2 : i ≠ 2 := by rcases hij with h | h <;> rw [h.1] <;> decide
  have ne : i ≠ j := by rcases hij with h | h <;> rw [h.1, h.2] <;> decide
  have ci : (D.c i : ℂ) ≠ 0 := by rcases hij with h | h <;> rw [h.1]; exacts [hc, D.c1ne]
  have cj : (D.c j : ℂ) ≠ 0 := by rcases hij with h | h <;> rw [h.2]; exacts [D.c1ne, hc]
  have gj : (D.g j : ℂ) ≠ 0 := by rcases hij with h | h <;> rw [h.2]; exacts [D.g1ne, D.g0ne]
  have cd : (D.c j : ℂ) ^ 2 - D.c i ^ 2 ≠ 0 := by
    rcases hij with h | h <;> rw [h.1, h.2]
    · exact D.csq_ne
    · intro h0; exact D.csq_ne (by linear_combination -h0)
  have cover (k : Fin 3) (hk : k ≠ i) : k = j ∨ k = 2 := by
    rcases hij with h | h <;> rw [h.1] at hk <;> rw [h.2] <;> revert hk <;> revert k <;> decide
  have e := D.idE i2
  have s := D.sym ne
  have row : D.H i j * D.a j + D.H i 2 * D.a 2 = 0 := by
    have := D.Ha i
    rcases hij with h | h <;> rw [h.1] at this hi ⊢ <;> rw [h.2] <;> rw [hi] at this <;>
      linear_combination this
  simp only [hi, mul_zero, zero_mul, add_zero] at e s
  have hp : (D.q : ℂ) * D.h i * conj (D.h j) = 0 ∧ (D.q : ℂ) * D.h i * conj (D.h 2) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    have ia : conj (D.h j) * D.c j * D.a j + conj (D.h 2) * D.c 2 * D.a 2 = 0 := by
      have := D.idA hq
      rcases hij with h | h <;> rw [h.1] at hi <;> rw [h.2] <;> rw [hi] at this <;>
        linear_combination this
    have hz : (D.q : ℂ) * D.h i * conj (D.h j) *
        (D.c i * D.c j * D.a j * D.g j * (D.c j ^ 2 - D.c i ^ 2)) = 0 := by
      linear_combination D.c i ^ 2 * D.a j * s -
        (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) * D.c i ^ 2 * row +
        (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) * D.a 2 * e +
        (D.g j * D.c j ^ 2 - D.g i * D.c i ^ 2) * D.q * D.c i * D.h i * ia
    have h1 := (mul_eq_zero.mp hz).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ci cj) hj) gj) cd)
    refine ⟨h1, ?_⟩
    apply (mul_eq_zero.mp (_ : _ * (D.c 2 * D.a 2) = 0)).resolve_right (mul_ne_zero D.c2ne h2)
    linear_combination D.q * D.h i * ia - D.c j * D.a j * h1
  have H2 : D.H i 2 = 0 := by
    apply (mul_eq_zero.mp (_ : (D.c i : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 ci)
    linear_combination e + D.c i * D.c 2 * hp.2
  have Hj : D.H i j = 0 := by
    rw [H2, zero_mul, add_zero] at row
    exact (mul_eq_zero.mp row).resolve_right hj
  apply D.dec i _ _ (fun j _ => by rw [hi, zero_mul])
  · intro k hk
    rcases cover k hk with rfl | rfl
    exacts [Hj, H2]
  · intro k hk
    rcases cover k hk with rfl | rfl
    exacts [hp.1, hp.2]

/-- 15C: with `c_0 > 0` every `a_i` is nonzero. -/
theorem case15C (hc : (D.c 0 : ℂ) ≠ 0) (i : Fin 3) : D.a i ≠ 0 := by
  intro hi
  have h2 : D.a 2 ≠ 0 := D.case15C_two hc
  by_cases h0 : D.a 0 = 0
  · by_cases h1 : D.a 1 = 0
    · exact D.single 2 D.c2ne (fun j hj => by
        fin_cases j <;> first | exact h0 | exact h1 | exact (hj rfl).elim)
    · exact D.case15C_low 0 1 (Or.inl ⟨rfl, rfl⟩) hc h0 h1 h2
  · by_cases h1 : D.a 1 = 0
    · exact D.case15C_low 1 0 (Or.inr ⟨rfl, rfl⟩) hc h1 h0 h2
    · fin_cases i
      exacts [h0 hi, h1 hi, h2 hi]

end TiedData
end OMA.S_g_knyazev_argentati_sine.K3
