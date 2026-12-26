/- Step 15D: the right-angle case `c 0 = 0`. -/
import RitzK3.CoreTiedA

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

namespace TiedData

variable (D : TiedData)

theorem all0 {P : Fin 3 → Prop} (h1 : P 1) (h2 : P 2) : ∀ j, j ≠ 0 → P j := by
  intro j hj; fin_cases j; exacts [(hj rfl).elim, h1, h2]
theorem all1 {P : Fin 3 → Prop} (h0 : P 0) (h2 : P 2) : ∀ j, j ≠ 1 → P j := by
  intro j hj; fin_cases j; exacts [h0, (hj rfl).elim, h2]
theorem all2 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, j ≠ 2 → P j := by
  intro j hj; fin_cases j; exacts [h0, h1, (hj rfl).elim]

theorem fne : (D.g 1 : ℂ) * (D.c 1 : ℂ) ^ 2 ≠ 0 := mul_ne_zero D.g1ne (pow_ne_zero 2 D.c1ne)

theorem dH01 (hc : (D.c 0 : ℂ) = 0) : D.H 0 1 = -2 * D.a 0 * conj (D.a 1) * D.g 1 := by
  have s := D.sym (by decide : (0 : Fin 3) ≠ 1)
  rw [hc] at s
  apply mul_right_cancel₀ D.fne
  linear_combination s

theorem dH10 (hc : (D.c 0 : ℂ) = 0) : D.H 1 0 = -2 * D.a 1 * conj (D.a 0) * D.g 1 := by
  rw [← D.Hh 0 1, D.dH01 hc]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem dH12 : (D.c 1 : ℂ) * (D.H 1 2 + 2 * D.g 1 * D.a 1 * conj (D.a 2)) =
    D.q * D.h 1 * (D.c 2 * conj (D.h 2)) := by
  apply mul_left_cancel₀ D.c1ne
  linear_combination D.idE (by decide : (1 : Fin 3) ≠ 2)

/-- Column 0. -/
theorem dcol0 (hc : (D.c 0 : ℂ) = 0) (i : Fin 3) : D.H 2 0 * D.N i 2 = 0 := by
  have k := D.key i 0
  have hif : (if i = 0 then (D.c 0 : ℂ) * D.g 0 else 0) = 0 := by rw [hc]; simp
  rw [hif, D.Ydiag 0, D.Yoff (by decide : (1 : Fin 3) ≠ 0), D.Yoff (by decide : (2 : Fin 3) ≠ 0),
    D.dH10 hc, D.g2c, hc] at k
  apply mul_left_cancel₀ D.c2ne
  linear_combination k

/-- Column 2. -/
theorem dcol2 (hc : (D.c 0 : ℂ) = 0) (i : Fin 3) :
    D.N i 1 * (D.q * D.h 1 * conj (D.h 2)) + D.N i 2 * D.H 2 2 = D.q * D.h i * conj (D.h 2) := by
  have k := D.key i 2
  have hif : (if i = 2 then (D.c 2 : ℂ) * D.g 2 else 0) = 0 := by rw [D.g2c]; simp
  rw [hif, D.Ydiag 2, D.Yoff (by decide : (0 : Fin 3) ≠ 2), D.Yoff (by decide : (1 : Fin 3) ≠ 2),
    D.dH12, D.g2c, hc] at k
  apply mul_left_cancel₀ D.c2ne
  linear_combination k

/-- Fact (Z). -/
theorem factZ (hc : (D.c 0 : ℂ) = 0) (hq : D.q ≠ 0) (h0 : D.h 0 ≠ 0) : D.h 2 = 0 := by
  by_contra h2
  have hqc : (D.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h2' : conj (D.h 2) ≠ 0 := fun h => h2 (conjz h)
  have f (k : Fin 3) := congrArg conj (D.Nfix hq k)
  simp only [map_add, map_mul, D.Nh] at f
  have e : D.H 2 2 = D.q * (conj (D.h 0) * D.h 0 + conj (D.h 2) * D.h 2) := by
    apply mul_left_cancel₀ h2'
    linear_combination conj (D.h 0) * D.dcol2 hc 0 + conj (D.h 1) * D.dcol2 hc 1 +
      conj (D.h 2) * D.dcol2 hc 2 - (D.q * D.h 1 * conj (D.h 2)) * f 1 - D.H 2 2 * f 2
  have hu (i : Fin 3) : D.N i 2 * conj (D.h 0) - D.N i 0 * conj (D.h 2) = 0 := by
    apply (mul_eq_zero.mp (_ : (D.q * D.h 0) * _ = 0)).resolve_left (mul_ne_zero hqc h0)
    linear_combination D.dcol2 hc i - D.q * conj (D.h 2) * D.Nfix hq i - D.N i 2 * e
  exact h0 (D.idF hq ![-conj (D.h 2), 0, conj (D.h 0)]
    (by rintro ⟨a, -, -⟩; exact h2' (by simpa using a))
    (fun i => by simp; linear_combination hu i)).1

/-- Decoupling of plane 2 when `c 0 = 0`. -/
theorem dec2 (hc : (D.c 0 : ℂ) = 0) (H0 : D.H 2 0 = 0) (H1 : D.H 2 1 = 0)
    (K0 : (D.q : ℂ) * D.h 2 * conj (D.h 0) = 0) (K1 : (D.q : ℂ) * D.h 2 * conj (D.h 1) = 0)
    (A : D.a 1 * conj (D.a 2) = 0) : False := by
  apply D.nodec 2
  refine all2 ⟨H0, K0, ?_, ?_⟩ ⟨H1, K1, ?_, ?_⟩
  · rw [D.Yoff (by decide), H0, D.g2c]; ring
  · rw [D.Yoff (by decide), hc]; ring
  · rw [D.Yoff (by decide), H1, D.g2c]; ring
  · rw [D.Yoff (by decide), D.Hrev H1]; linear_combination 2 * D.c 1 * D.g 1 * A

theorem dH12z (h : (D.q : ℂ) * D.h 1 * conj (D.h 2) = 0) (A : D.a 1 * conj (D.a 2) = 0) :
    D.H 1 2 = 0 := by
  apply (mul_eq_zero.mp (_ : (D.c 1 : ℂ) * _ = 0)).resolve_left D.c1ne
  linear_combination D.dH12 + D.c 2 * h - 2 * D.c 1 * D.g 1 * A

/-- Diagonal entry 1. -/
theorem dH11 (hc : (D.c 0 : ℂ) = 0) (h1 : D.a 1 ≠ 0) :
    D.H 1 1 = -(D.r : ℂ) + 2 * D.g 1 * (1 - conj (D.a 1) * D.a 1) +
      D.q * (conj (D.h 1) * D.h 1) := by
  have ia : (D.q : ℂ) * (conj (D.h 1) * D.c 1 * D.a 1 + conj (D.h 2) * D.c 2 * D.a 2) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    · have := D.idA hq
      rw [hc] at this
      linear_combination D.q * this
  have row := D.Ha 1
  rw [D.dH10 hc] at row
  apply mul_right_cancel₀ (mul_ne_zero D.c1ne h1)
  linear_combination D.c 1 * row - D.a 2 * D.dH12 - D.h 1 * ia +
    2 * D.g 1 * D.a 1 * D.c 1 * D.ha

/-- `N e_2 = 0`. -/
theorem case15D_kill (hc : (D.c 0 : ℂ) = 0) (hN : ∀ i, D.N i 2 = 0) : False := by
  have main (a1 : D.a 1 = 0) (hh : (D.q : ℂ) * D.h 0 = 0 ∧ (D.q : ℂ) * D.h 2 = 0) : False := by
    have k0 := congrArg conj hh.1
    have k2 := congrArg conj hh.2
    simp only [map_mul, map_zero, Complex.conj_ofReal] at k0 k2
    refine D.dec 1 (all1 ?_ (D.dH12z ?_ ?_)) (all1 ?_ ?_) (fun j _ => by rw [a1, zero_mul])
    · rw [D.dH10 hc, a1]; ring
    · linear_combination D.h 1 * k2
    · rw [a1, zero_mul]
    · linear_combination D.h 1 * k0
    · linear_combination D.h 1 * k2
  by_cases hq : D.q = 0
  · by_cases a1 : D.a 1 = 0
    · exact main a1 (by simp [hq])
    have k := D.key 1 1
    rw [if_pos rfl, hN 1, D.Ydiag 1, D.dH11 hc a1, D.Yeq 0 1, hc, hq] at k
    have e : D.N 1 1 * ((D.g 1 : ℂ) - D.r) = D.g 1 := by
      apply mul_left_cancel₀ D.c1ne
      push_cast at k
      linear_combination k
    have hreal : ((D.N 1 1).re : ℂ) = D.N 1 1 := Complex.conj_eq_iff_re.mp (D.Nh 1 1)
    rw [← hreal] at e
    have e' : (D.N 1 1).re * (D.g 1 - D.r) = D.g 1 := by exact_mod_cast e
    have t := congrArg Complex.re D.trN
    rw [hN 2] at t
    simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at t
    have b0 := D.Ndiag 0
    have b1 := D.Ndiag 1
    have p1 := mul_nonneg (by linarith : 0 ≤ (D.N 1 1).re) D.r_pos.le
    have p2 := mul_nonneg (by linarith : 0 ≤ 1 - (D.N 1 1).re) D.g1.le
    have z : (D.N 1 1).re * D.r = 0 := by nlinarith
    have x0 := (mul_eq_zero.mp z).resolve_right D.r_pos.ne'
    rw [x0, zero_mul] at e'
    exact D.g1.ne e'
  · obtain ⟨h0, h2, -⟩ := D.idF hq ![0, 0, 1] (by simp) (fun i => by simp [hN i])
    have h1 : D.h 1 ≠ 0 := fun h1 => D.h_ne hq ⟨h0, h1, h2⟩
    have ia := D.idA hq
    rw [h0, h2] at ia
    simp only [map_zero, zero_mul, zero_add, add_zero] at ia
    exact main ((mul_eq_zero.mp ia).resolve_left
      (mul_ne_zero (fun h => h1 (conjz h)) D.c1ne)) (by simp [h0, h2])

/-- Some `a_i = 0`, with `H 2 0 = 0`. -/
theorem case15D_zero (hc : (D.c 0 : ℂ) = 0) (H20 : D.H 2 0 = 0)
    (hz : D.a 0 = 0 ∨ D.a 1 = 0 ∨ D.a 2 = 0) : False := by
  have H02 := D.Hrev H20
  have Z : (D.q : ℂ) * D.h 0 * conj (D.h 2) = 0 := by
    by_cases hq : D.q = 0
    · simp [hq]
    by_cases h0 : D.h 0 = 0
    · simp [h0]
    · simp [D.factZ hc hq h0]
  have Z' := congrArg conj Z
  simp only [map_mul, map_zero, Complex.conj_ofReal, Complex.conj_conj] at Z'
  have ia (hq : D.q ≠ 0) : conj (D.h 1) * D.c 1 * D.a 1 + conj (D.h 2) * D.c 2 * D.a 2 = 0 := by
    have := D.idA hq
    rw [hc] at this
    linear_combination this
  by_cases a0 : D.a 0 = 0
  · have H01 : D.H 0 1 = 0 := by rw [D.dH01 hc, a0]; ring
    by_cases K : (D.q : ℂ) * D.h 0 * conj (D.h 1) = 0
    · exact D.dec 0 (all0 H01 H02) (all0 K Z) (fun j _ => by rw [a0, zero_mul])
    have hq : D.q ≠ 0 := fun h => K (by simp [h])
    have h0 : D.h 0 ≠ 0 := fun h => K (by simp [h])
    have h1 : conj (D.h 1) ≠ 0 := fun h => K (by simp [h])
    have i := ia hq
    rw [D.factZ hc hq h0] at i
    simp only [map_zero, zero_mul, add_zero] at i
    exact D.single 2 D.c2ne (all2 a0 ((mul_eq_zero.mp i).resolve_left (mul_ne_zero h1 D.c1ne)))
  by_cases a1 : D.a 1 = 0
  · have A : D.a 1 * conj (D.a 2) = 0 := by rw [a1, zero_mul]
    by_cases a2 : D.a 2 = 0
    · by_cases K : (D.q : ℂ) * D.h 0 * conj (D.h 1) = 0
      · exact D.dec 0 (all0 (by rw [D.dH01 hc, a1, map_zero]; ring) H02) (all0 K Z)
          (all0 (by rw [a1, map_zero, mul_zero]) (by rw [a2, map_zero, mul_zero]))
      have hq : D.q ≠ 0 := fun h => K (by simp [h])
      have h0 : D.h 0 ≠ 0 := fun h => K (by simp [h])
      have h2 := D.factZ hc hq h0
      exact D.dec2 hc H20 (D.Hrev (D.dH12z (by simp [h2]) A)) (by simp [h2]) (by simp [h2]) A
    · have qh := D.qh_zero D.c2ne (fun hq => by simpa [a1] using ia hq) a2
      have qh' := congrArg conj qh
      simp only [map_mul, map_zero, Complex.conj_ofReal] at qh'
      exact D.dec2 hc H20 (D.Hrev (D.dH12z (by linear_combination D.h 1 * qh') A))
        (by rw [qh, zero_mul]) (by rw [qh, zero_mul]) A
  · have a2 : D.a 2 = 0 := by tauto
    have A : D.a 1 * conj (D.a 2) = 0 := by rw [a2, map_zero, mul_zero]
    have qh := D.qh_zero D.c1ne (fun hq => by simpa [a2] using ia hq) a1
    have qh' := congrArg conj qh
    simp only [map_mul, map_zero, Complex.conj_ofReal] at qh'
    exact D.dec2 hc H20 (D.Hrev (D.dH12z (by rw [qh, zero_mul]) A))
      (by linear_combination Z') (by linear_combination D.h 2 * qh') A

/-- All `a_i` nonzero. -/
theorem case15D_generic (hc : (D.c 0 : ℂ) = 0) (H20 : D.H 2 0 = 0) (m : Fin 3)
    (hm : D.N m 2 ≠ 0) (a0 : D.a 0 ≠ 0) (a1 : D.a 1 ≠ 0) (a2 : D.a 2 ≠ 0) : False := by
  have H02 := D.Hrev H20
  have H00 : D.H 0 0 = -(D.r : ℂ) + 2 * D.g 1 * (conj (D.a 1) * D.a 1) := by
    have row := D.Ha 0
    rw [D.dH01 hc, H02] at row
    apply mul_right_cancel₀ a0
    linear_combination row
  have H11 := D.dH11 hc a1
  have V : D.H 2 2 - D.q + D.q * (conj (D.h 1) * D.h 1) = 2 * D.g 0 := by
    linear_combination D.val - H00 - H11
  have c2 := D.dcol2 hc m
  by_cases hq : D.q = 0
  · simp only [hq, Complex.ofReal_zero, zero_mul, mul_zero, zero_add, sub_zero, add_zero] at c2 V
    rw [(mul_eq_zero.mp c2).resolve_left hm] at V
    exact D.g0ne (by linear_combination -V / 2)
  have ia := D.idA hq
  rw [hc] at ia
  by_cases h2 : D.h 2 = 0
  swap
  · have h0 : D.h 0 = 0 := by
      by_contra h0
      exact h2 (D.factZ hc hq h0)
    have nf := D.Nfix hq m
    have hn := D.hn hq
    rw [h0] at nf hn
    have e : D.H 2 2 - D.q * D.h 2 * conj (D.h 2) = 0 := by
      apply (mul_eq_zero.mp (_ : D.N m 2 * _ = 0)).resolve_left hm
      linear_combination c2 - D.q * conj (D.h 2) * nf
    exact D.g0ne (by linear_combination (e - V + D.q * hn) / 2)
  rw [h2] at c2 ia
  simp only [map_zero, mul_zero, zero_mul, zero_add, add_zero] at c2 ia
  have H22 := (mul_eq_zero.mp c2).resolve_left hm
  have h1 : D.h 1 = 0 :=
    conjz ((mul_eq_zero.mp ((mul_eq_zero.mp ia).resolve_right a1)).resolve_right D.c1ne)
  have H12 : D.H 1 2 = -2 * D.g 1 * D.a 1 * conj (D.a 2) := by
    have := D.dH12
    rw [h1] at this
    apply mul_left_cancel₀ D.c1ne
    linear_combination this
  have H21 : D.H 2 1 = -2 * D.g 1 * D.a 2 * conj (D.a 1) := by
    rw [← D.Hh 1 2, H12]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [h1, H22] at V
  simp only [mul_zero, add_zero, zero_sub] at V
  have V' : -D.q = 2 * D.g 0 := by exact_mod_cast V
  obtain ⟨l, w, hl, ⟨n, hn⟩, hw⟩ := D.low (by linarith [D.g0pos])
  set s := Complex.normSq (D.a 1) with hs
  have hsc : conj (D.a 1) * D.a 1 = (s : ℂ) := (Complex.normSq_eq_conj_mul_self).symm
  have hrc : (D.r : ℂ) = 2 * D.g 1 * s := by
    have row := D.Ha 2
    rw [H20, H21, H22] at row
    apply mul_right_cancel₀ a2
    linear_combination row + 2 * D.g 1 * D.a 2 * hsc
  have hr : D.r = 2 * D.g 1 * s := by exact_mod_cast hrc
  have hs1 : s ≤ 1 := by
    have e := D.ha
    simp only [← Complex.normSq_eq_conj_mul_self] at e
    have e' : Complex.normSq (D.a 0) + Complex.normSq (D.a 1) + Complex.normSq (D.a 2) = 1 := by
      exact_mod_cast e
    linarith [Complex.normSq_nonneg (D.a 0), Complex.normSq_nonneg (D.a 2)]
  have hl0 : l < 0 := by linarith [D.r_pos]
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  have H00' : D.H 0 0 = 0 := by rw [H00, hsc, hrc]; ring
  rw [H00', H02, D.dH01 hc] at w0
  rw [D.dH10 hc, H12, H11, h1, hsc] at w1
  rw [H20, H21, H22] at w2
  have hw1 : w 1 ≠ 0 := by
    intro h
    rw [h] at w0 w2
    have z0 : w 0 = 0 := by
      apply (mul_eq_zero.mp (_ : (l : ℂ) * w 0 = 0)).resolve_left hlc
      linear_combination -w0
    have z2 : w 2 = 0 := by
      apply (mul_eq_zero.mp (_ : (l : ℂ) * w 2 = 0)).resolve_left hlc
      linear_combination -w2
    fin_cases n
    exacts [hn z0, hn h, hn z2]
  have eq : ((l : ℂ) + 2 * D.g 1 * s) * (l - 2 * D.g 1 * (1 - s)) = 0 := by
    apply (mul_eq_zero.mp (_ : _ * w 1 = 0)).resolve_right hw1
    linear_combination -(l : ℂ) * w1 + 2 * D.g 1 * D.a 1 * conj (D.a 0) * w0 +
      2 * D.g 1 * D.a 1 * conj (D.a 2) * w2 - (l : ℂ) * w 1 * hrc +
      4 * D.g 1 ^ 2 * D.a 1 * conj (D.a 1) * w 1 * D.ha +
      (4 * D.g 1 ^ 2 * w 1 * (1 - s) - 4 * D.g 1 ^ 2 * w 1 * D.a 1 * conj (D.a 1)) * hsc
  have eq' : (l + 2 * D.g 1 * s) * (l - 2 * D.g 1 * (1 - s)) = 0 := by exact_mod_cast eq
  have p := mul_nonneg D.g1.le (by linarith : 0 ≤ 1 - s)
  rcases mul_eq_zero.mp eq' with h | h <;> linarith

/-- 15D. -/
theorem case15D (hc : D.c 0 = 0) : False := by
  have hc' : (D.c 0 : ℂ) = 0 := by exact_mod_cast hc
  by_cases hN : ∀ i, D.N i 2 = 0
  · exact D.case15D_kill hc' hN
  push_neg at hN
  obtain ⟨m, hm⟩ := hN
  have H20 := (mul_eq_zero.mp (D.dcol0 hc' m)).resolve_right hm
  by_cases a0 : D.a 0 = 0
  · exact D.case15D_zero hc' H20 (Or.inl a0)
  by_cases a1 : D.a 1 = 0
  · exact D.case15D_zero hc' H20 (Or.inr (Or.inl a1))
  by_cases a2 : D.a 2 = 0
  · exact D.case15D_zero hc' H20 (Or.inr (Or.inr a2))
  exact D.case15D_generic hc' H20 m hm a0 a1 a2

end TiedData
end OMA.S_g_knyazev_argentati_sine.K3
