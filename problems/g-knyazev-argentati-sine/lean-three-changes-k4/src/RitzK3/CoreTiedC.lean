/- Step 15A: `c 0 > 0`, `q ≠ 0`, all `a_i ≠ 0`. Everything is written in the phase-free
products `z_i = conj p_i a_i`, `Z_i = conj z_i`, `x_i = |a_i|^2`, `E_ij = conj a_i H_ij a_j`. -/
import RitzK3.CoreTiedA

namespace OMA.S_g_knyazev_argentati_sine.K3

open scoped ComplexConjugate

/-- Identity (Y). -/
theorem tied_poly_Y (q r g0 g1 z0 z1 Z0 Z1 x0 x1 C0 C1 H00 H11 H22 E E02 E12 n0 n1 n2 : ℂ)
    (dl : Z0 * z1 - z0 * Z1 = 0)
    (row0 : H00 * x0 + E + E02 + r * x0 = 0) (row1 : E + H11 * x1 + E12 + r * x1 = 0)
    (val : H00 + H11 + H22 + 2 * r - q - 2 * (g0 + g1) = 0)
    (f02 : C0 * E02 + 2 * g0 * C0 * x0 * (1 - x0 - x1) - q * Z0 * (-z0 - z1) = 0)
    (f12 : C1 * E12 + 2 * g1 * C1 * x1 * (1 - x0 - x1) - q * Z1 * (-z0 - z1) = 0)
    (h22 : H22 - q * n2 = 0) (nn : n0 + n1 + n2 - 1 = 0)
    (m0 : n0 * C0 * x0 - z0 * Z0 = 0) (m1 : n1 * C1 * x1 - z1 * Z1 = 0) :
    E * (x0 + x1) * C0 * C1 + 2 * (g0 + g1) * (x0 + x1) * x0 * x1 * C0 * C1 -
      q * Z0 * z1 * (x1 * C1 + x0 * C0) = 0 := by
  linear_combination (-1 : ℂ) * (C0 * C1 * x0 * x1 * val + (-C0 * C1 * x1) * row0 +
    (-C0 * C1 * x0) * row1 + (C1 * x1) * f02 + (C0 * x0) * f12 + (-C0 * C1 * x0 * x1) * h22 +
    (-C0 * C1 * q * x0 * x1) * nn + (C1 * q * x1) * m0 + (C0 * q * x0) * m1 +
    (C0 * q * x0) * dl)

/-- Identity (K). -/
theorem tied_poly_K (q r g0 g1 z0 z1 Z0 Z1 x0 x1 C0 C1 H00 H22 E E02 E20 E21 n0 n1 n2 : ℂ)
    (dl : Z0 * z1 - z0 * Z1 = 0)
    (row0 : H00 * x0 + E + E02 + r * x0 = 0)
    (row2 : E20 + E21 + H22 * (1 - x0 - x1) + r * (1 - x0 - x1) = 0)
    (Y : E * (x0 + x1) * C0 * C1 + 2 * (g0 + g1) * (x0 + x1) * x0 * x1 * C0 * C1 -
      q * Z0 * z1 * (x1 * C1 + x0 * C0) = 0)
    (f02 : C0 * E02 + 2 * g0 * C0 * x0 * (1 - x0 - x1) - q * Z0 * (-z0 - z1) = 0)
    (f20 : C0 * E20 + 2 * g0 * C0 * x0 * (1 - x0 - x1) - q * z0 * (-Z0 - Z1) = 0)
    (f21 : C1 * E21 + 2 * g1 * C1 * x1 * (1 - x0 - x1) - q * z1 * (-Z0 - Z1) = 0)
    (h22 : H22 - q * n2 = 0) (nn : n0 + n1 + n2 - 1 = 0)
    (m0 : n0 * C0 * x0 - z0 * Z0 = 0) (m1 : n1 * C1 * x1 - z1 * Z1 = 0)
    (RR : z0 * (H00 - g0 + 2 * g0 * x0) * x1 * (1 - x0 - x1) + z1 * E * (1 - x0 - x1) +
      2 * g1 * z1 * x0 * x1 * (1 - x0 - x1) + (-z0 - z1) * E20 * x1 -
      (q + g0) * z0 * x1 * (1 - x0 - x1) = 0) :
    q * z1 * Z0 * x0 * x1 * (C0 - C1) * (z0 + z1) = 0 := by
  linear_combination -C0 * C1 * x0 * (x0 + x1) * RR +
    (-C0*C1*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * row0 + (-C0*C1*x0*x1*z0*(x0 + x1)) * row2 +
    (-(x0*z1 - x1*z0)*(x0 + x1 - 1)) * Y + (C1*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * f02 +
    (-C1*x0*x1*z1*(x0 + x1)) * f20 + (C0*x0*x1*z0*(x0 + x1)) * f21 +
    (-C0*C1*x0*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * h22 +
    (-C0*C1*q*x0*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * nn +
    (C1*q*x1*z0*(x0 + x1)*(x0 + x1 - 1)) * m0 + (C0*q*x0*z0*(x0 + x1)*(x0 + x1 - 1)) * m1 -
    (q*x0*z1*(x0 + x1)*(C0*x0 - C0 + C1*x1)) * dl

/-- (W): if `N h = h` and `tr N = 1`, then `N` is traceless modulo `h`. -/
theorem tied_det_W (N : Fin 3 → Fin 3 → ℂ) (h u v u' v' : Fin 3 → ℂ)
    (tr : N 0 0 + N 1 1 + N 2 2 = 1)
    (hh : ∀ i, N i 0 * h 0 + N i 1 * h 1 + N i 2 * h 2 = h i)
    (hu : ∀ i, N i 0 * u 0 + N i 1 * u 1 + N i 2 * u 2 = u' i)
    (hv : ∀ i, N i 0 * v 0 + N i 1 * v 1 + N i 2 * v 2 = v' i) :
    (h 0 * (u' 1 * v 2 - u' 2 * v 1) - h 1 * (u' 0 * v 2 - u' 2 * v 0) +
      h 2 * (u' 0 * v 1 - u' 1 * v 0)) +
    (h 0 * (u 1 * v' 2 - u 2 * v' 1) - h 1 * (u 0 * v' 2 - u 2 * v' 0) +
      h 2 * (u 0 * v' 1 - u 1 * v' 0)) = 0 := by
  simp only [← hu, ← hv]
  linear_combination (h 0 * (u 1 * v 2 - u 2 * v 1) - h 1 * (u 0 * v 2 - u 2 * v 0) +
      h 2 * (u 0 * v 1 - u 1 * v 0)) * tr -
    (u 1 * v 2 - u 2 * v 1) * hh 0 + (u 0 * v 2 - u 2 * v 0) * hh 1 -
    (u 0 * v 1 - u 1 * v 0) * hh 2

namespace TiedData

variable (D : TiedData)

theorem case15A (hc : (D.c 0 : ℂ) ≠ 0) (hq : D.q ≠ 0) (ha : ∀ i, D.a i ≠ 0) : False := by
  have hqc : (D.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hA (i : Fin 3) : conj (D.a i) ≠ 0 := fun h => ha i (conjz h)
  have e02 := D.idE (by decide : (0 : Fin 3) ≠ 2)
  have e12 := D.idE (by decide : (1 : Fin 3) ≠ 2)
  have e20 := D.idE' (by decide : (0 : Fin 3) ≠ 2)
  have e21 := D.idE' (by decide : (1 : Fin 3) ≠ 2)
  -- H22
  have H22 : D.H 2 2 - D.q * (conj (D.h 2) * D.h 2) = 0 := by
    have hN : ¬ ∀ i, D.N i 2 = 0 := fun hN => hc (by
      exact_mod_cast (D.idF hq ![0, 0, 1] (by simp) (fun i => by simp [hN i])).2.2)
    push_neg at hN
    obtain ⟨m, hm⟩ := hN
    have k := D.key m 2
    have hif : (if m = 2 then (D.c 2 : ℂ) * D.g 2 else 0) = 0 := by rw [D.g2c]; simp
    have y0 : D.Y 0 2 = D.q * D.h 0 * (D.c 2 * conj (D.h 2)) := by
      rw [D.Yoff (by decide)]
      apply mul_left_cancel₀ hc
      linear_combination e02
    have y1 : D.Y 1 2 = D.q * D.h 1 * (D.c 2 * conj (D.h 2)) := by
      rw [D.Yoff (by decide)]
      apply mul_left_cancel₀ D.c1ne
      linear_combination e12
    rw [hif, y0, y1, D.Ydiag 2, D.g2c] at k
    apply (mul_eq_zero.mp (_ : (D.N m 2 * D.c 2) * _ = 0)).resolve_left (mul_ne_zero hm D.c2ne)
    linear_combination k - D.q * (D.c 2 * conj (D.h 2)) * D.Nfix hq m
  have hx2 : conj (D.a 2) * D.a 2 = 1 - conj (D.a 0) * D.a 0 - conj (D.a 1) * D.a 1 := by
    linear_combination D.ha
  have hz2 : conj (D.h 2) * D.c 2 * D.a 2 =
      -(conj (D.h 0) * D.c 0 * D.a 0) - conj (D.h 1) * D.c 1 * D.a 1 := by
    linear_combination D.idA hq
  have hZ2 : D.h 2 * D.c 2 * conj (D.a 2) =
      -(D.h 0 * D.c 0 * conj (D.a 0)) - D.h 1 * D.c 1 * conj (D.a 1) := by
    have := congrArg conj hz2
    simpa only [map_sub, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal] using this
  set z0 := conj (D.h 0) * D.c 0 * D.a 0 with dz0
  set z1 := conj (D.h 1) * D.c 1 * D.a 1 with dz1
  set Z0 := D.h 0 * D.c 0 * conj (D.a 0) with dZ0
  set Z1 := D.h 1 * D.c 1 * conj (D.a 1) with dZ1
  set x0 := conj (D.a 0) * D.a 0 with dx0
  set x1 := conj (D.a 1) * D.a 1 with dx1
  have x0ne : x0 ≠ 0 := mul_ne_zero (hA 0) (ha 0)
  have x1ne : x1 ≠ 0 := mul_ne_zero (hA 1) (ha 1)
  have xsum : x0 + x1 ≠ 0 := by
    have h : 0 < Complex.normSq (D.a 0) + Complex.normSq (D.a 1) :=
      add_pos (Complex.normSq_pos.mpr (ha 0)) (Complex.normSq_pos.mpr (ha 1))
    rw [dx0, dx1, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h.ne'
  have C0ne := pow_ne_zero 2 hc
  have C1ne := pow_ne_zero 2 D.c1ne
  let E (i j : Fin 3) := conj (D.a i) * D.H i j * D.a j
  have f02 : (D.c 0 : ℂ) ^ 2 * E 0 2 + 2 * D.g 0 * D.c 0 ^ 2 * x0 * (1 - x0 - x1) -
      D.q * Z0 * (-z0 - z1) = 0 := by
    rw [← hx2, ← hz2]; linear_combination conj (D.a 0) * D.a 2 * e02
  have f20 : (D.c 0 : ℂ) ^ 2 * E 2 0 + 2 * D.g 0 * D.c 0 ^ 2 * x0 * (1 - x0 - x1) -
      D.q * z0 * (-Z0 - Z1) = 0 := by
    rw [← hx2, ← hZ2]; linear_combination conj (D.a 2) * D.a 0 * e20
  have f12 : (D.c 1 : ℂ) ^ 2 * E 1 2 + 2 * D.g 1 * D.c 1 ^ 2 * x1 * (1 - x0 - x1) -
      D.q * Z1 * (-z0 - z1) = 0 := by
    rw [← hx2, ← hz2]; linear_combination conj (D.a 1) * D.a 2 * e12
  have f21 : (D.c 1 : ℂ) ^ 2 * E 2 1 + 2 * D.g 1 * D.c 1 ^ 2 * x1 * (1 - x0 - x1) -
      D.q * z1 * (-Z0 - Z1) = 0 := by
    rw [← hx2, ← hZ2]; linear_combination conj (D.a 2) * D.a 1 * e21
  have row0 : D.H 0 0 * x0 + E 0 1 + E 0 2 + D.r * x0 = 0 := by
    linear_combination conj (D.a 0) * D.Ha 0
  have row1 : E 1 0 + D.H 1 1 * x1 + E 1 2 + D.r * x1 = 0 := by
    linear_combination conj (D.a 1) * D.Ha 1
  have row2 : E 2 0 + E 2 1 + D.H 2 2 * (1 - x0 - x1) + D.r * (1 - x0 - x1) = 0 := by
    rw [← hx2]; linear_combination conj (D.a 2) * D.Ha 2
  have cH (i : Fin 3) := congrArg conj (D.Ha i)
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, D.Hh] at cH
  have row0' : D.H 0 0 * x0 + E 1 0 + E 2 0 + D.r * x0 = 0 := by
    linear_combination D.a 0 * cH 0
  have row2' : E 0 2 + E 1 2 + D.H 2 2 * (1 - x0 - x1) + D.r * (1 - x0 - x1) = 0 := by
    rw [← hx2]; linear_combination D.a 2 * cH 2
  have dl : Z0 * z1 - z0 * Z1 = 0 := by
    apply (mul_eq_zero.mp (_ : (D.q * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero hqc D.csq_ne)
    linear_combination (D.c 0 : ℂ) ^ 2 * D.c 1 ^ 2 * (row2 - row2') -
      (D.c 1 : ℂ) ^ 2 * (f20 - f02) - (D.c 0 : ℂ) ^ 2 * (f21 - f12)
  have hE : E 0 1 = E 1 0 := by
    apply mul_left_cancel₀ C0ne
    linear_combination (D.c 0 : ℂ) ^ 2 * (row0 - row0') - (f02 - f20) + D.q * dl
  have hn := D.hn hq
  have nn : conj (D.h 0) * D.h 0 + conj (D.h 1) * D.h 1 + conj (D.h 2) * D.h 2 - 1 = 0 := by
    linear_combination hn
  have m0 : conj (D.h 0) * D.h 0 * (D.c 0 : ℂ) ^ 2 * x0 - z0 * Z0 = 0 := by
    rw [dx0, dz0, dZ0]; ring
  have m1 : conj (D.h 1) * D.h 1 * (D.c 1 : ℂ) ^ 2 * x1 - z1 * Z1 = 0 := by
    rw [dx1, dz1, dZ1]; ring
  have hY := tied_poly_Y D.q D.r (D.g 0) (D.g 1) z0 z1 Z0 Z1 x0 x1 (D.c 0 ^ 2) (D.c 1 ^ 2)
    (D.H 0 0) (D.H 1 1) (D.H 2 2) (E 0 1) (E 0 2) (E 1 2) _ _ _ dl row0
    (by rw [hE]; exact row1) (by linear_combination D.val) f02 f12 H22 nn m0 m1
  have s01 : E 0 1 * (D.g 1 * D.c 1 ^ 2 - D.g 0 * D.c 0 ^ 2) +
      2 * x0 * x1 * (D.g 1 * (D.g 1 * D.c 1 ^ 2) - D.g 0 * (D.g 0 * D.c 0 ^ 2)) +
      D.q * (D.g 0 - D.g 1) * (Z0 * z1) = 0 := by
    linear_combination conj (D.a 0) * D.a 1 * D.sym (by decide : (0 : Fin 3) ≠ 1)
  have t0 : Z0 * z1 ≠ 0 := by
    intro t
    have hE0 : E 0 1 + 2 * (D.g 0 + D.g 1) * x0 * x1 = 0 := by
      apply (mul_eq_zero.mp (_ : ((x0 + x1) * (D.c 0 : ℂ) ^ 2 * (D.c 1 : ℂ) ^ 2) * _ = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero xsum C0ne) C1ne)
      linear_combination hY + D.q * (x1 * D.c 1 ^ 2 + x0 * D.c 0 ^ 2) * t
    have hz : 2 * x0 * x1 * D.g 0 * D.g 1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2) = 0 := by
      linear_combination (D.g 1 * D.c 1 ^ 2 - D.g 0 * D.c 0 ^ 2) * hE0 - s01 +
        D.q * (D.g 0 - D.g 1) * t
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero x0ne) x1ne)
      D.g0ne) D.g1ne) D.csq_ne hz
  have RR : z0 * (D.H 0 0 - D.g 0 + 2 * D.g 0 * x0) * x1 * (1 - x0 - x1) +
      z1 * E 0 1 * (1 - x0 - x1) + 2 * D.g 1 * z1 * x0 * x1 * (1 - x0 - x1) +
      (-z0 - z1) * E 2 0 * x1 - (D.q + D.g 0) * z0 * x1 * (1 - x0 - x1) = 0 := by
    have hR := D.idR hq 0
    rw [D.Ydiag 0, D.Yoff (by decide : (1 : Fin 3) ≠ 0), D.Yoff (by decide : (2 : Fin 3) ≠ 0),
      D.g2c] at hR
    rw [hE, ← hx2, ← hz2]
    linear_combination D.a 0 * x1 * (conj (D.a 2) * D.a 2) * hR
  have hK := tied_poly_K D.q D.r (D.g 0) (D.g 1) z0 z1 Z0 Z1 x0 x1 (D.c 0 ^ 2) (D.c 1 ^ 2)
    (D.H 0 0) (D.H 2 2) (E 0 1) (E 0 2) (E 2 0) (E 2 1) _ _ _ dl row0 row2 hY f02 f20 f21
    H22 nn m0 m1 RR
  have hs : z0 + z1 = 0 := by
    apply (mul_eq_zero.mp (_ : (D.q * (Z0 * z1) * x0 * x1 * ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hqc t0) x0ne) x1ne) D.csq_ne)
    linear_combination -hK
  have h2 : D.h 2 = 0 := by
    apply conjz
    apply (mul_eq_zero.mp (_ : _ * (D.c 2 * D.a 2) = 0)).resolve_right (mul_ne_zero D.c2ne (ha 2))
    linear_combination hz2 - hs
  have H20 : D.H 2 0 = -2 * D.g 0 * D.a 2 * conj (D.a 0) := by
    rw [h2] at e20
    apply mul_left_cancel₀ C0ne
    linear_combination e20
  have H21 : D.H 2 1 = -2 * D.g 1 * D.a 2 * conj (D.a 1) := by
    rw [h2] at e21
    apply mul_left_cancel₀ C1ne
    linear_combination e21
  have W := tied_det_W D.N D.h (fun k => D.Y k 0) (fun k => D.Y k 1) _ _ D.trN (D.Nfix hq)
    (fun i => D.key i 0) (fun i => D.key i 1)
  have y20 : D.Y 2 0 = D.c 2 * D.H 2 0 := by rw [D.Yoff (by decide), D.g2c]; ring
  have y21 : D.Y 2 1 = D.c 2 * D.H 2 1 := by rw [D.Yoff (by decide), D.g2c]; ring
  simp only [h2, y20, y21, H20, H21, Fin.isValue, if_true,
    if_neg (by decide : ¬ (1 : Fin 3) = 0), if_neg (by decide : ¬ (2 : Fin 3) = 0),
    if_neg (by decide : ¬ (0 : Fin 3) = 1), if_neg (by decide : ¬ (2 : Fin 3) = 1)] at W
  have w : D.c 0 ^ 2 * Z1 + D.c 1 ^ 2 * Z0 = 0 := by
    apply (mul_eq_zero.mp (_ : (2 * D.a 2 * D.c 2 * D.g 0 * D.g 1) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ha 2)) D.c2ne) D.g0ne) D.g1ne)
    rw [dZ0, dZ1]
    linear_combination D.c 0 * D.c 1 * W
  have hS : Z0 + Z1 = 0 := by
    have := congrArg conj hs
    simpa only [dz0, dz1, dZ0, dZ1, map_add, map_mul, map_zero, Complex.conj_conj,
      Complex.conj_ofReal] using this
  apply t0
  have : Z0 = 0 := by
    apply (mul_eq_zero.mp (_ : ((D.c 1 : ℂ) ^ 2 - D.c 0 ^ 2) * _ = 0)).resolve_left D.csq_ne
    linear_combination w - D.c 0 ^ 2 * hS
  rw [this, zero_mul]

end TiedData
end OMA.S_g_knyazev_argentati_sine.K3
