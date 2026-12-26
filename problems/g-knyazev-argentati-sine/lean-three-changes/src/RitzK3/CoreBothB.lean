/- Step 16a with invertible multipliers: relation (5), cases 1, 2 and 3(a). -/
import RitzK3.CoreBothA

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- `BothData` with `U = M⁻¹`, `V = N⁻¹`, through `T = C (H - G U) = (K + V G) C`. -/
structure RegData extends BothData where
  U : Fin 3 → Fin 3 → ℂ
  V : Fin 3 → Fin 3 → ℂ
  Uh : ∀ i j, conj (U i j) = U j i
  Vh : ∀ i j, conj (V i j) = V j i
  trU : U 0 0 + U 1 1 + U 2 2 = 1
  trV : V 0 0 + V 1 1 + V 2 2 = 1
  Uf : ∀ i, U i 0 * f 0 + U i 1 * f 1 + U i 2 * f 2 = f i
  Vf : ∀ i, V i 0 * h 0 + V i 1 * h 1 + V i 2 * h 2 = h i
  Y1 : ∀ i j, Y i j = c i * (P * f i * conj (f j) - g i * U i j) -
    if i = j then (r : ℂ) * c j else 0
  Y2 : ∀ i j, Y i j = c j * (-(Q : ℂ) * h i * conj (h j) + g j * V i j)

theorem both_reg (D : BothData) (hM : ¬ ∀ i j, D.M i j = D.f i * conj (D.f j))
    (hN : ¬ ∀ i j, D.N i j = D.h i * conj (D.h j)) : ∃ R : RegData, R.toBothData = D := by
  obtain ⟨U, Uh, trU, Uf, MU, -⟩ :=
    (both_inverse D.M D.f D.Mh D.trM D.hf D.Mf).resolve_left hM
  obtain ⟨V, Vh, trV, Vf, -, VN⟩ :=
    (both_inverse D.N D.h D.Nh D.trN D.hh D.Nf).resolve_left hN
  refine ⟨{ D with
    U := U, V := V, Uh := Uh, Vh := Vh, trU := trU, trV := trV, Uf := Uf, Vf := Vf
    Y1 := ?_, Y2 := ?_ }, rfl⟩
  · intro i j
    have d1 := TiedData.delta_sum (fun k => D.Y i k) j 1
    have d2 := TiedData.delta_sum (fun k => U k j) i (D.c i * D.g i)
    beta_reduce at d1 d2
    have fl (k : Fin 3) : (if i = k then (D.c k : ℂ) * D.g k else 0) =
        if k = i then (D.c i : ℂ) * D.g i else 0 := by
      by_cases h : i = k
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    have fr : (if i = j then (D.r : ℂ) * D.c j else 0) = D.r * D.c i * if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    have e (k : Fin 3) := D.eqX i k
    simp only [fl] at e
    have uf := congrArg conj (Uf j)
    simp only [map_add, map_mul, Uh] at uf
    rw [fr]
    linear_combination U 0 j * e 0 + U 1 j * e 1 + U 2 j * e 2 - D.Y i 0 * MU 0 j -
      D.Y i 1 * MU 1 j - D.Y i 2 * MU 2 j - d1 - d2 - D.r * D.c i * MU i j +
      D.c i * D.P * D.f i * uf
  · intro i j
    have d1 := TiedData.delta_sum (fun k => D.Y k j) i 1
    have d2 := TiedData.delta_sum (fun k => V i k) j (D.c j * D.g j)
    beta_reduce at d1 d2
    have vn (k : Fin 3) := VN i k
    simp only [eq_comm (a := i)] at vn
    linear_combination V i 0 * D.eqY 0 j + V i 1 * D.eqY 1 j + V i 2 * D.eqY 2 j -
      D.Y 0 j * vn 0 - D.Y 1 j * vn 1 - D.Y 2 j * vn 2 - d1 + d2 -
      D.Q * conj (D.h j) * D.c j * Vf i

namespace RegData

variable (D : RegData)

noncomputable def mirror : RegData where
  toBothData := D.toBothData.mirror
  U := D.V
  V := D.U
  Uh := D.Vh
  Vh := D.Uh
  trU := D.trV
  trV := D.trU
  Uf := D.Vf
  Vf := D.Uf
  Y1 := by
    intro i j
    change -conj (D.Y j i) - (if i = j then (D.r : ℂ) * D.c j else 0) =
      D.c i * (D.Q * D.h i * conj (D.h j) - D.g i * D.V i j) -
        if i = j then (D.r : ℂ) * D.c j else 0
    rw [D.Y2 j i]
    simp only [map_add, map_mul, map_neg, D.Vh, Complex.conj_conj, Complex.conj_ofReal]
    ring
  Y2 := by
    intro i j
    change -conj (D.Y j i) - (if i = j then (D.r : ℂ) * D.c j else 0) =
      D.c j * (-(D.P : ℂ) * D.f i * conj (D.f j) + D.g j * D.U i j)
    have fr : (if i = j then (D.r : ℂ) * D.c i else 0) =
        if i = j then (D.r : ℂ) * D.c j else 0 := by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [D.Y1 j i]
    simp only [map_sub, map_mul, D.Uh, Complex.conj_conj, Complex.conj_ofReal, BothData.conjY, fr]
    ring

/-- (5), off the diagonal. -/
theorem rel {i j : Fin 3} (hij : i ≠ j) : D.c i * D.g i * D.U i j + D.c j * D.g j * D.V i j =
    D.P * D.c i * D.f i * conj (D.f j) + D.Q * D.c j * D.h i * conj (D.h j) := by
  have a := D.Y1 i j
  rw [if_neg hij] at a
  linear_combination a - D.Y2 i j

theorem rel' {i j : Fin 3} (hij : i ≠ j) : D.c j * D.g j * D.U i j + D.c i * D.g i * D.V i j =
    D.P * D.c j * D.f i * conj (D.f j) + D.Q * D.c i * D.h i * conj (D.h j) := by
  have a := congrArg conj (D.rel (Ne.symm hij))
  simp only [map_add, map_mul, D.Uh, D.Vh, Complex.conj_conj, Complex.conj_ofReal] at a
  linear_combination a

theorem relD (i : Fin 3) (hc : (D.c i : ℂ) ≠ 0) : D.g i * (D.U i i + D.V i i) =
    D.P * (conj (D.f i) * D.f i) + D.Q * (conj (D.h i) * D.h i) - D.r := by
  have a := D.Y1 i i
  rw [if_pos rfl] at a
  apply mul_left_cancel₀ hc
  linear_combination a - D.Y2 i i

theorem E2 : D.P * (conj (D.f 2) * D.f 2) + D.Q * (conj (D.h 2) * D.h 2) = D.r := by
  have a := D.relD 2 D.c2ne
  rw [D.g2c] at a
  linear_combination -a

theorem Pne : (D.P : ℂ) ≠ 0 := by exact_mod_cast D.P_pos.ne'
theorem Qne : (D.Q : ℂ) ≠ 0 := by exact_mod_cast D.Q_pos.ne'
theorem rne : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'

/-- `f` a coordinate vector `e_i` and `h_i = 0`: plane `i` decouples. -/
theorem single (i : Fin 3) (hz : ∀ j, j ≠ i → D.f j = 0) (hi : D.h i = 0) : False := by
  have hsum (y : Fin 3 → ℂ) : y 0 * D.f 0 + y 1 * D.f 1 + y 2 * D.f 2 = y i * D.f i := by
    have : ∑ j, y j * D.f j = y i * D.f i :=
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero])
        (fun h => (h (Finset.mem_univ i)).elim)
    rwa [Fin.sum_univ_three] at this
  have fi : D.f i ≠ 0 := by
    intro h0
    have := (hsum (fun j => conj (D.f j))).symm.trans D.hf
    simp [h0] at this
  apply D.nodec i
  intro j hj
  have u : D.U j i = 0 := by
    have := (hsum (D.U j)).symm.trans (D.Uf j)
    rw [hz j hj] at this
    exact (mul_eq_zero.mp this).resolve_right fi
  have u' : D.U i j = 0 := by rw [← D.Uh j i, u, map_zero]
  refine ⟨by rw [hz j hj, map_zero, mul_zero], by rw [hi, zero_mul], ?_, ?_⟩
  · rw [D.Y1, if_neg (Ne.symm hj), u', hz j hj, map_zero]; ring
  · rw [D.Y1, if_neg hj, u, hz j hj]; ring

/-- `f_2 = 0` and `f`, `h` with disjoint supports. -/
theorem disjoint (f2 : D.f 2 = 0) (w0 : conj (D.h 0) * D.f 0 = 0)
    (w1 : conj (D.h 1) * D.f 1 = 0) : False := by
  by_cases f0 : D.f 0 = 0
  · by_cases f1 : D.f 1 = 0
    · simpa [f0, f1, f2] using D.hf
    · refine D.single 1 ?_ (TiedData.conjz ((mul_eq_zero.mp w1).resolve_right f1))
      intro j hj; fin_cases j; exacts [f0, (hj rfl).elim, f2]
  have h0 := TiedData.conjz ((mul_eq_zero.mp w0).resolve_right f0)
  by_cases f1 : D.f 1 = 0
  · refine D.single 0 ?_ h0
    intro j hj; fin_cases j; exacts [(hj rfl).elim, f1, f2]
  have h1 := TiedData.conjz ((mul_eq_zero.mp w1).resolve_right f1)
  apply D.nodec 2
  intro j hj
  have hz : D.h j = 0 := by fin_cases j; exacts [h0, h1, (hj rfl).elim]
  refine ⟨by rw [f2, zero_mul], by rw [hz, map_zero, mul_zero], ?_, ?_⟩
  · rw [D.Y1, if_neg (Ne.symm hj), f2, D.g2c]; ring
  · rw [D.Y2, hz, D.g2c]; ring

/-- Cases 2 and 3(a) with `f_2 = 0`. -/
theorem f2_zero (f2 : D.f 2 = 0) : False := by
  have i := D.idI
  rw [f2] at i
  have h2 : conj (D.h 2) ≠ 0 := by
    intro h
    have e := D.E2
    rw [f2, h] at e
    exact D.rne (by linear_combination -e)
  by_cases hc : (D.c 0 : ℂ) = 0
  · have e02 := D.rel' (by decide : (0 : Fin 3) ≠ 2)
    have e02' := D.rel (by decide : (0 : Fin 3) ≠ 2)
    have h0 : D.h 0 = 0 := by
      apply (mul_eq_zero.mp (_ : _ * (D.Q * D.c 2 * conj (D.h 2)) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero D.Qne D.c2ne) h2)
      rw [hc, D.g2c] at e02'
      linear_combination -e02'
    apply D.disjoint f2 (by rw [h0, map_zero, zero_mul])
    apply (mul_eq_zero.mp (_ : ((D.g 0 : ℂ) * D.c 1) * _ = 0)).resolve_left
      (mul_ne_zero D.g0ne D.c1ne)
    rw [hc] at i
    linear_combination i
  have u0 := D.rel (by decide : (0 : Fin 3) ≠ 2)
  have u1 := D.rel (by decide : (1 : Fin 3) ≠ 2)
  have c0 := congrArg conj u0
  have c1 := congrArg conj u1
  simp only [map_add, map_mul, D.Uh, D.Vh, Complex.conj_conj, Complex.conj_ofReal, D.g2c, f2, map_zero] at c0 c1
  have row := D.Uf 2
  rw [f2] at row
  have s : D.c 1 * D.g 1 * (conj (D.h 0) * D.f 0) + D.c 0 * D.g 0 * (conj (D.h 1) * D.f 1) = 0 := by
    apply (mul_eq_zero.mp (_ : (D.Q * D.c 2 * D.h 2) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero D.Qne D.c2ne) (fun h => h2 (by rw [h, map_zero])))
    linear_combination D.c 0 * D.c 1 * D.g 0 * D.g 1 * row - D.c 1 * D.g 1 * D.f 0 * c0 -
      D.c 0 * D.g 0 * D.f 1 * c1
  apply D.disjoint f2
  · apply (mul_eq_zero.mp (_ : (D.g 0 * D.g 1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero D.g0ne D.g1ne) D.csq_ne)
    linear_combination D.g 0 * D.c 1 * s - D.c 0 * D.g 0 * i
  · apply (mul_eq_zero.mp (_ : (D.g 0 * D.g 1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero D.g0ne D.g1ne) D.csq_ne)
    linear_combination D.g 1 * D.c 1 * i - D.g 1 * D.c 0 * s

/-- Case 3(a) with `f_2 h_2 ≠ 0`. -/
theorem c0_zero (hc : (D.c 0 : ℂ) = 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0) : False := by
  have a := D.rel (by decide : (0 : Fin 3) ≠ 2)
  have b := D.rel' (by decide : (0 : Fin 3) ≠ 2)
  rw [hc, D.g2c] at a b
  have h0 : D.h 0 = 0 := by
    apply (mul_eq_zero.mp (_ : _ * (D.Q * D.c 2 * conj (D.h 2)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero D.Qne D.c2ne) ((map_ne_zero (starRingEnd ℂ)).mpr h2))
    linear_combination -a
  have f0 : D.f 0 = 0 := by
    apply (mul_eq_zero.mp (_ : _ * (D.P * D.c 2 * conj (D.f 2)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero D.Pne D.c2ne) ((map_ne_zero (starRingEnd ℂ)).mpr f2))
    linear_combination -b
  apply D.nodec 0
  intro j hj
  refine ⟨by rw [f0, zero_mul], by rw [h0, zero_mul], ?_, ?_⟩
  · rw [D.Y1, if_neg (Ne.symm hj), hc]; ring
  · rw [D.Y2, hc]; ring

/-- The (I)-(II) pair, solved: `h_i* f_i` is a real multiple of `h_2* f_2`. -/
theorem idII (hc : (D.c 0 : ℂ) ≠ 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0) :
    D.c 2 * (D.c 1 * D.g 1 * (conj (D.h 0) * D.f 0) + D.c 0 * D.g 0 * (conj (D.h 1) * D.f 1)) +
      D.c 0 * D.c 1 * (D.g 0 + D.g 1) * (conj (D.h 2) * D.f 2) = 0 := by
  have F2 := (map_ne_zero (starRingEnd ℂ)).mpr f2
  have H2 := (map_ne_zero (starRingEnd ℂ)).mpr h2
  have u0 := congrArg conj (D.rel (by decide : (0 : Fin 3) ≠ 2))
  have u1 := congrArg conj (D.rel (by decide : (1 : Fin 3) ≠ 2))
  have v0 := congrArg conj (D.rel' (by decide : (0 : Fin 3) ≠ 2))
  have v1 := congrArg conj (D.rel' (by decide : (1 : Fin 3) ≠ 2))
  simp only [map_add, map_mul, D.Uh, D.Vh, Complex.conj_conj, Complex.conj_ofReal, D.g2c, map_zero] at u0 u1 v0 v1
  set A := D.c 1 * D.g 1 * (conj (D.h 0) * D.f 0) + D.c 0 * D.g 0 * (conj (D.h 1) * D.f 1) with hA
  set A' := D.c 1 * D.g 1 * (D.h 0 * conj (D.f 0)) + D.c 0 * D.g 0 * (D.h 1 * conj (D.f 1)) with hA'
  have a1 : D.U 2 2 * (conj (D.f 2) * D.f 2) * (D.c 0 * D.c 1 * D.g 0 * D.g 1) +
      D.P * (conj (D.f 2) * D.f 2) * D.c 0 * D.c 1 * (conj (D.f 0) * D.f 0 * D.g 1 +
        conj (D.f 1) * D.f 1 * D.g 0) + D.Q * D.c 2 * (D.h 2 * conj (D.f 2)) * A =
      conj (D.f 2) * D.f 2 * (D.c 0 * D.c 1 * D.g 0 * D.g 1) := by
    rw [hA]
    linear_combination conj (D.f 2) * D.c 0 * D.c 1 * D.g 0 * D.g 1 * D.Uf 2 -
      conj (D.f 2) * D.f 0 * D.c 1 * D.g 1 * u0 - conj (D.f 2) * D.f 1 * D.c 0 * D.g 0 * u1
  have a2 : D.V 2 2 * (conj (D.h 2) * D.h 2) * (D.c 0 * D.c 1 * D.g 0 * D.g 1) +
      D.Q * (conj (D.h 2) * D.h 2) * D.c 0 * D.c 1 * (conj (D.h 0) * D.h 0 * D.g 1 +
        conj (D.h 1) * D.h 1 * D.g 0) + D.P * D.c 2 * (conj (D.h 2) * D.f 2) * A' =
      conj (D.h 2) * D.h 2 * (D.c 0 * D.c 1 * D.g 0 * D.g 1) := by
    rw [hA']
    linear_combination conj (D.h 2) * D.c 0 * D.c 1 * D.g 0 * D.g 1 * D.Vf 2 -
      conj (D.h 2) * D.h 0 * D.c 1 * D.g 1 * v0 - conj (D.h 2) * D.h 1 * D.c 0 * D.g 0 * v1
  have ca : conj A = A' := by
    simp only [hA, hA', map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have a1' := congrArg conj a1
  simp only [map_add, map_mul, D.Uh, Complex.conj_conj, Complex.conj_ofReal, ca] at a1'
  have hr : (D.h 2 * conj (D.f 2)) * A = (conj (D.h 2) * D.f 2) * A' := by
    apply mul_left_cancel₀ (mul_ne_zero D.Qne D.c2ne)
    linear_combination a1 - a1'
  have d0 := D.relD 0 hc
  have d1 := D.relD 1 D.c1ne
  apply (mul_eq_zero.mp (_ : (D.r * (D.h 2 * conj (D.f 2))) * _ = 0)).resolve_left
    (mul_ne_zero D.rne (mul_ne_zero h2 F2))
  linear_combination (conj (D.h 2) * D.h 2) * a1 + (conj (D.f 2) * D.f 2) * a2 +
    D.P * D.c 2 * (conj (D.f 2) * D.f 2) * hr -
    (conj (D.f 2) * D.f 2 * conj (D.h 2) * D.h 2 * (D.c 0 * D.c 1 * D.g 0 * D.g 1)) *
      (D.trU + D.trV) +
    (conj (D.f 2) * D.f 2 * conj (D.h 2) * D.h 2 * D.c 0 * D.c 1) * (D.g 1 * d0 + D.g 0 * d1) -
    D.c 2 * (D.h 2 * conj (D.f 2)) * A * D.E2

/-- Rows `i` of `U f = f` and `V h = h`, combined; `l_i`, `l_j` are the real ratios. -/
theorem rowEq (i j : Fin 3) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) (hc : (D.c i : ℂ) ≠ 0)
    (li lj : ℝ) (hl : (li : ℂ) ≠ 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0)
    (wi : conj (D.h i) * D.f i = li * (conj (D.h 2) * D.f 2))
    (wj : conj (D.h j) * D.f j = lj * (conj (D.h 2) * D.f 2)) :
    (((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) * (D.c i * li + D.c 2) +
        D.c i * D.g i * (D.c i * D.c j * (D.g i - D.g j)) * lj) *
        (D.P * (conj (D.f i) * D.f i) + D.Q * (conj (D.h i) * D.h i)) +
      D.c i * D.g i * li * (D.c i ^ 2 * D.g i - D.c j ^ 2 * D.g j) *
        (D.P * (conj (D.f j) * D.f j) + D.Q * (conj (D.h j) * D.h j)) =
      2 * D.c i * D.g i * li * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) := by
  have ne : i ≠ j := by rcases hij with h | h <;> rw [h.1, h.2] <;> decide
  have i2 : i ≠ 2 := by rcases hij with h | h <;> rw [h.1] <;> decide
  have F2 := (map_ne_zero (starRingEnd ℂ)).mpr f2
  have H2 := (map_ne_zero (starRingEnd ℂ)).mpr h2
  have ru : D.U i i * D.f i + D.U i j * D.f j + D.U i 2 * D.f 2 = D.f i := by
    have := D.Uf i
    rcases hij with h | h <;> rw [h.1] at this ⊢ <;> rw [h.2] <;> linear_combination this
  have rv : D.V i i * D.h i + D.V i j * D.h j + D.V i 2 * D.h 2 = D.h i := by
    have := D.Vf i
    rcases hij with h | h <;> rw [h.1] at this ⊢ <;> rw [h.2] <;> linear_combination this
  have r1 := D.rel ne
  have r2 := D.rel' ne
  have u2 := D.rel i2
  have v2 := D.rel' i2
  rw [D.g2c] at u2 v2
  have dg := D.relD i hc
  have cwi := congrArg conj wi
  have cwj := congrArg conj wj
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at cwi cwj
  have X : (D.c i * D.g i * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2)) *
        (2 * ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i)))) =
      ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) * D.c i *
        ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i))) *
        (D.P * (conj (D.f i) * D.f i) + D.Q * (conj (D.h i) * D.h i)) +
      D.c i * D.g i * ((D.c i ^ 2 * D.g i - D.c j ^ 2 * D.g j) *
          ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i))) *
          (D.P * (conj (D.f j) * D.f j) + D.Q * (conj (D.h j) * D.h j)) +
        (D.c i * D.c j * (D.g i - D.g j)) *
          (D.P * (conj (D.f i) * D.f i) * ((conj (D.h i) * D.f i) * (D.h j * conj (D.f j))) +
           D.Q * (conj (D.h i) * D.h i) * ((D.h i * conj (D.f i)) * (conj (D.h j) * D.f j)))) +
      ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) * D.c 2 *
        (D.Q * (conj (D.h i) * D.h i) * ((D.h i * conj (D.f i)) * (conj (D.h 2) * D.f 2)) +
         D.P * (conj (D.f i) * D.f i) * ((conj (D.h i) * D.f i) * (D.h 2 * conj (D.f 2)))) := by
    linear_combination
      -(D.c i * D.g i * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2)) *
        (conj (D.f i) * (conj (D.h i) * D.h i) * ru + conj (D.h i) * (conj (D.f i) * D.f i) * rv) +
      (D.c i * ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2)) *
        ((conj (D.h i) * D.f i) * (D.h i * conj (D.f i))) * (dg + D.E2) +
      D.c i * D.g i * (D.f j * conj (D.f i) * (conj (D.h i) * D.h i)) *
        (D.c i * D.g i * r1 - D.c j * D.g j * r2) +
      D.c i * D.g i * (D.h j * conj (D.h i) * (conj (D.f i) * D.f i)) *
        (D.c i * D.g i * r2 - D.c j * D.g j * r1) +
      ((D.c i : ℂ) ^ 2 * D.g i ^ 2 - D.c j ^ 2 * D.g j ^ 2) *
        (conj (D.f i) * (conj (D.h i) * D.h i) * D.f 2 * u2 +
         conj (D.h i) * (conj (D.f i) * D.f i) * D.h 2 * v2)
  rw [wi, wj, cwi, cwj] at X
  apply mul_left_cancel₀ (mul_ne_zero hl (mul_ne_zero (mul_ne_zero H2 f2) (mul_ne_zero h2 F2)))
  linear_combination -X

/-- The real contradiction at the end of case 1. -/
theorem final_real (c0 c1 c2 g0 g1 l0 l1 E0 E1 : ℝ) (hc0 : 0 < c0) (h01 : c0 < c1)
    (hg1 : 0 < g1) (hg0 : 0 < g0) (h0 : 0 < l0) (h1 : l1 < 0) (e0 : 0 ≤ E0) (e1 : 0 ≤ E1)
    (hE : E0 + E1 = 2 * (g0 + g1))
    (A : ((c0 ^ 2 * g0 ^ 2 - c1 ^ 2 * g1 ^ 2) * (c0 * l0 + c2) +
        c0 * g0 * (c0 * c1 * (g0 - g1)) * l1) * E0 +
      c0 * g0 * l0 * (c0 ^ 2 * g0 - c1 ^ 2 * g1) * E1 =
      2 * c0 * g0 * l0 * (c0 ^ 2 * g0 ^ 2 - c1 ^ 2 * g1 ^ 2))
    (B : ((c1 ^ 2 * g1 ^ 2 - c0 ^ 2 * g0 ^ 2) * (c1 * l1 + c2) +
        c1 * g1 * (c1 * c0 * (g1 - g0)) * l0) * E1 +
      c1 * g1 * l1 * (c1 ^ 2 * g1 - c0 ^ 2 * g0) * E0 =
      2 * c1 * g1 * l1 * (c1 ^ 2 * g1 ^ 2 - c0 ^ 2 * g0 ^ 2)) : False := by
  have hc1 := hc0.trans h01
  have hd : 0 < c1 ^ 2 - c0 ^ 2 := by nlinarith
  set q := (c0 ^ 2 * g0 ^ 2 - c1 ^ 2 * g1 ^ 2) * (c0 * l0 + c2) +
    c0 * g0 * (c0 * c1 * (g0 - g1)) * l1 - (c0 ^ 2 * g0 - c1 ^ 2 * g1) * c0 * g0 * l0 with hq
  have A' : E0 * q = 2 * (c0 * g0 * l0 * (g0 * g1 * (c1 ^ 2 - c0 ^ 2))) := by
    rw [hq]
    linear_combination A - c0 * g0 * l0 * (c0 ^ 2 * g0 - c1 ^ 2 * g1) * hE
  have B' : E1 * q = 2 * (c1 * g1 * l1 * (g0 * g1 * (c1 ^ 2 - c0 ^ 2))) := by
    rw [hq]
    linear_combination -B - c1 * g1 * l1 * (c0 ^ 2 * g0 - c1 ^ 2 * g1) * hE
  have k : 0 < g0 * g1 * (c1 ^ 2 - c0 ^ 2) := by positivity
  have p0 : 0 < E0 * q := by rw [A']; positivity
  have qpos : 0 < q := by
    by_contra h
    have := mul_nonneg e0 (neg_nonneg.mpr (not_lt.mp h))
    linarith
  have p1 : 0 ≤ E1 * q := mul_nonneg e1 qpos.le
  have n1 : c1 * g1 * l1 * (g0 * g1 * (c1 ^ 2 - c0 ^ 2)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc1 hg1) h1) k
  linarith

/-- Case 1. -/
theorem case1 (hc : 0 < D.c 0) (f2 : D.f 2 ≠ 0) (h2 : D.h 2 ≠ 0) : False := by
  have hcc : (D.c 0 : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have I := D.idI
  have II := D.idII hcc f2 h2
  have c1 := D.c1pos
  have c2 := D.c2pos
  have g0 := D.g0pos
  have g1 := D.g1
  have d1 : 0 < D.c 1 ^ 2 - D.c 0 ^ 2 := by nlinarith [D.c01]
  have d2 : 0 < D.c 2 ^ 2 - D.c 1 ^ 2 := by nlinarith [D.c12]
  let l0 := D.c 0 * (D.g 0 + D.g 1) * (D.c 2 ^ 2 - D.c 1 ^ 2) /
    (D.g 1 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2))
  let m1 := D.c 1 * (D.g 0 + D.g 1) * ((D.c 2 ^ 2 - D.c 1 ^ 2) + (D.c 1 ^ 2 - D.c 0 ^ 2)) /
    (D.g 0 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2))
  have p0 : 0 < l0 := by positivity
  have p1 : 0 < m1 := by positivity
  have e0 : l0 * (D.g 1 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2)) =
    D.c 0 * (D.g 0 + D.g 1) * (D.c 2 ^ 2 - D.c 1 ^ 2) := div_mul_cancel₀ _ (by positivity)
  have e1 : m1 * (D.g 0 * D.c 2 * (D.c 1 ^ 2 - D.c 0 ^ 2)) =
    D.c 1 * (D.g 0 + D.g 1) * ((D.c 2 ^ 2 - D.c 1 ^ 2) + (D.c 1 ^ 2 - D.c 0 ^ 2)) :=
      div_mul_cancel₀ _ (by positivity)
  have e0c := congrArg (fun x : ℝ => (x : ℂ)) e0
  have e1c := congrArg (fun x : ℝ => (x : ℂ)) e1
  push_cast at e0c e1c
  have w0 : conj (D.h 0) * D.f 0 = (l0 : ℂ) * (conj (D.h 2) * D.f 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.g1ne D.c2ne) D.csq_ne)
    linear_combination D.c 1 * II - D.c 0 * D.c 2 * I - conj (D.h 2) * D.f 2 * e0c
  have w1 : conj (D.h 1) * D.f 1 = ((-m1 : ℝ) : ℂ) * (conj (D.h 2) * D.f 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.g0ne D.c2ne) D.csq_ne)
    push_cast
    linear_combination -D.c 0 * II + D.c 1 * D.c 2 * I + conj (D.h 2) * D.f 2 * e1c
  have A := D.rowEq 0 1 (Or.inl ⟨rfl, rfl⟩) hcc l0 (-m1) (by exact_mod_cast p0.ne') f2 h2 w0 w1
  have B := D.rowEq 1 0 (Or.inr ⟨rfl, rfl⟩) D.c1ne (-m1) l0
    (by exact_mod_cast (neg_neg_of_pos p1).ne) f2 h2 w1 w0
  have hE : D.P * (conj (D.f 0) * D.f 0) + D.Q * (conj (D.h 0) * D.h 0) +
      (D.P * (conj (D.f 1) * D.f 1) + D.Q * (conj (D.h 1) * D.h 1)) =
      2 * ((D.g 0 : ℂ) + D.g 1) := by
    linear_combination D.P * D.hf + D.Q * D.hh - D.E2 + D.valc
  simp only [← Complex.normSq_eq_conj_mul_self] at A B hE
  exact final_real (D.c 0) (D.c 1) (D.c 2) (D.g 0) (D.g 1) l0 (-m1)
    (D.P * Complex.normSq (D.f 0) + D.Q * Complex.normSq (D.h 0))
    (D.P * Complex.normSq (D.f 1) + D.Q * Complex.normSq (D.h 1))
    hc D.c01 g1 g0 p0 (neg_neg_of_pos p1)
    (add_nonneg (mul_nonneg D.P_pos.le (Complex.normSq_nonneg _))
      (mul_nonneg D.Q_pos.le (Complex.normSq_nonneg _)))
    (add_nonneg (mul_nonneg D.P_pos.le (Complex.normSq_nonneg _))
      (mul_nonneg D.Q_pos.le (Complex.normSq_nonneg _)))
    (by exact_mod_cast hE) (by exact_mod_cast A) (by exact_mod_cast B)

theorem impossible (D : RegData) : False := by
  by_cases f2 : D.f 2 = 0
  · exact D.f2_zero f2
  by_cases h2 : D.h 2 = 0
  · exact D.mirror.f2_zero h2
  rcases D.c0.eq_or_lt with hc | hc
  · exact D.c0_zero (by exact_mod_cast hc.symm) f2 h2
  · exact D.case1 hc f2 h2

end RegData

theorem BothData.impossible (D : BothData) : False := by
  by_cases hM : ∀ i j, D.M i j = D.f i * conj (D.f j)
  · exact D.singularM hM
  by_cases hN : ∀ i j, D.N i j = D.h i * conj (D.h j)
  · exact D.mirror.singularM hN
  obtain ⟨R, -⟩ := both_reg D hM hN
  exact R.impossible

end OMA.S_g_knyazev_argentati_sine.K3
