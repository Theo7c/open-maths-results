import H2ALG.Defs

/-! # The obstruction (Lemma 1 and Corollary 2 of the paper, in the case needed) -/

namespace H2ALG
universe u v w

section ring
variable {B : Type w} [Ring B] (h2 : ∀ x : B, x + x = 0 → x = 0)
include h2

theorem ring_unit {f x : B} (hf : f * f = f) (hx : f * x + x * f = x + x) :
    f * x = x ∧ x * f = x := by
  have h1 : f * x * f = f * x := by
    linear_combination (norm := noncomm_ring) f * hx - hf * x
  have h3 : f * x * f = x * f := by
    linear_combination (norm := noncomm_ring) hx * f - x * hf
  have h4 : f * x = x := by
    refine sub_eq_zero.1 (h2 _ ?_)
    linear_combination (norm := noncomm_ring) hx + h3 - h1
  exact ⟨h4, by rw [← h3, h1, h4]⟩

omit h2 in
/-- `a = φ(1 ⊗ z)` commutes with `e`. -/
theorem comm_e {e a A : B} (he : e * e = e) (hA : A + A = e * a + a * e)
    (hA' : e * A + A * e = A + A) : e * a = a * e := by
  have h1 : e * a * e + e * a * e = e * a + a * e := by
    linear_combination (norm := noncomm_ring)
      hA' + hA' - e * hA - hA * e + hA + hA - he * a - a * he
  have h5 : e * a * e = e * a := by
    linear_combination (norm := noncomm_ring) e * h1 - 2 * (he * a * e) + he * a
  have h6 : e * a * e = a * e := by
    linear_combination (norm := noncomm_ring) h1 * e - 2 * (e * a * he) + a * he
  rw [← h5, h6]

/-- `a = φ(1 ⊗ z)` commutes with `h`. -/
theorem comm_h {f h a H : B} (hh : h * h = f) (fa : f * a = a) (af : a * f = a)
    (hH : H + H = h * a + a * h) (hH' : h * H + H * h = a + a) : h * a = a * h := by
  have h1 : h * a * h = a := by
    refine sub_eq_zero.1 (h2 _ ?_)
    linear_combination (norm := noncomm_ring)
      hH' + hH' - h * hH - hH * h - hh * a - a * hh - fa - af
  calc h * a = h * (a * f) := by rw [af]
    _ = (h * a * h) * h := by rw [← hh]; noncomm_ring
    _ = a * h := by rw [h1]
end ring

/-- In a special algebra, if (in the notation of the paper) `z₁.z₂ = 0`, `{z₁,z₂} = 0`,
`z₁.m = 0` and `{z₂,m} = 0`, then `{z₂,{z₁,m}} = 0`.
Here `z₁ z₂` stand for `1 ⊗ z₁`, `1 ⊗ z₂` and `y` for `k ⊗ m`. -/
theorem obstruction {F : Type u} [Field F] [NeZero (2 : F)] {J : Type v}
    [NonAssocCommRing J] [Module F J] (hs : IsSpecial.{u, v, w} F J)
    {e h z₁ z₂ y : J} (he : e * e = e) (hh : h * h = 1) (heh : e * h + e * h = h)
    (e1 : e * (e * z₁) = e * z₁) (e2 : e * (e * z₂) = e * z₂)
    (h1 : h * (h * z₁) = z₁) (h2' : h * (h * z₂) = z₂)
    (hhy : h * y = 0)
    (u1 : (e * z₁) * (h * z₂) = 0) (u2 : (h * z₁) * (e * z₂) = 0)
    (n1 : z₁ * y = 0) (w2 : (h * z₂) * y = 0) :
    (h * z₂) * ((h * z₁) * y) = 0 := by
  obtain ⟨B, _, _, φ, hφ, hm⟩ := hs
  have two : ∀ x : B, x + x = 0 → x = 0 := fun x hx => by
    rw [← two_smul F x] at hx
    exact (smul_eq_zero.1 hx).resolve_left (NeZero.ne _)
  have M : ∀ x y : J, φ x * φ y + φ y * φ x = φ (x * y) + φ (x * y) := fun x y => by
    rw [hm, ← two_smul F, smul_smul, mul_inv_cancel₀ (NeZero.ne _), one_smul]
  apply hφ
  rw [map_zero]
  have hf : φ 1 * φ 1 = φ 1 := by
    have := M 1 1
    rw [mul_one] at this
    refine sub_eq_zero.1 (two _ ?_)
    linear_combination (norm := noncomm_ring) this
  have U : ∀ x, φ 1 * φ x = φ x ∧ φ x * φ 1 = φ x := fun x =>
    ring_unit two hf (by rw [M, one_mul])
  have dbl : ∀ x y : B, x + x = y + y → x = y := fun x y hxy =>
    sub_eq_zero.1 (two _ (by linear_combination (norm := noncomm_ring) hxy))
  have He : φ e * φ e = φ e := dbl _ _ (by rw [M, he])
  have Hh : φ h * φ h = φ 1 := dbl _ _ (by rw [M, hh])
  have Heh : φ e * φ h + φ h * φ e = φ h := by rw [M, ← map_add, heh]
  have a_e : φ e * φ z₁ = φ z₁ * φ e :=
    comm_e He (M e z₁).symm (by rw [M, e1])
  have b_e : φ e * φ z₂ = φ z₂ * φ e :=
    comm_e He (M e z₂).symm (by rw [M, e2])
  have a_h : φ h * φ z₁ = φ z₁ * φ h :=
    comm_h two Hh (U z₁).1 (U z₁).2 (M h z₁).symm (by rw [M, h1])
  have b_h : φ h * φ z₂ = φ z₂ * φ h :=
    comm_h two Hh (U z₂).1 (U z₂).2 (M h z₂).symm (by rw [M, h2'])
  have Ea : φ (e * z₁) = φ e * φ z₁ := dbl _ _ (by rw [← M, ← a_e])
  have Eb : φ (e * z₂) = φ e * φ z₂ := dbl _ _ (by rw [← M, ← b_e])
  have Ha : φ (h * z₁) = φ h * φ z₁ := dbl _ _ (by rw [← M, ← a_h])
  have Hb : φ (h * z₂) = φ h * φ z₂ := dbl _ _ (by rw [← M, ← b_h])
  have Hhy : φ h * φ y + φ y * φ h = 0 := by rw [M, hhy]; simp
  have U1 := M (e * z₁) (h * z₂)
  have U2 := M (h * z₁) (e * z₂)
  have N1 := M z₁ y
  have W2 := M (h * z₂) y
  have T1 := M (h * z₁) y
  have T2 := M (h * z₂) ((h * z₁) * y)
  rw [u1, map_zero, add_zero, Ea, Hb] at U1
  rw [u2, map_zero, add_zero, Ha, Eb] at U2
  rw [n1, map_zero, add_zero] at N1
  rw [w2, map_zero, add_zero, Hb] at W2
  rw [Ha] at T1
  rw [Hb] at T2
  have Uy := U y
  have Ua := U z₁
  have Ub := U z₂
  have Uh := U h
  generalize φ ((h * z₂) * ((h * z₁) * y)) = t at *
  generalize φ ((h * z₁) * y) = g at *
  generalize φ 1 = f at *
  generalize φ e = e' at *
  generalize φ h = h' at *
  generalize φ z₁ = a at *
  generalize φ z₂ = b at *
  generalize φ y = y' at *
  -- `e h e = 0`
  have ehe : e' * h' * e' = 0 := by
    linear_combination (norm := noncomm_ring) e' * Heh - He * h'
  have r1 : e' * h' * (a * b) + h' * e' * (b * a) = 0 := by
    linear_combination (norm := noncomm_ring) U1 + e' * a_h * b + h' * b_e * a
  have r2 : h' * e' * (a * b) + e' * h' * (b * a) = 0 := by
    linear_combination (norm := noncomm_ring) U2 + h' * a_e * b + e' * b_h * a
  have s1 : e' * h' * (a * b) = 0 := by
    linear_combination (norm := noncomm_ring) e' * r1 - He * h' * a * b - ehe * b * a
  have s1' : h' * e' * (b * a) = 0 := by rw [s1, zero_add] at r1; exact r1
  have s2 : e' * h' * (b * a) = 0 := by
    linear_combination (norm := noncomm_ring) e' * r2 - He * h' * b * a - ehe * a * b
  have s2' : h' * e' * (a * b) = 0 := by rw [s2, add_zero] at r2; exact r2
  have key : ∀ x : B, f * x = x → e' * h' * x = 0 → h' * e' * x = 0 → x = 0 := by
    intro x hx p q
    have : h' * x = 0 := by
      linear_combination (norm := noncomm_ring) p + q - Heh * x
    calc x = h' * (h' * x) := by rw [← mul_assoc, Hh, hx]
      _ = 0 := by rw [this, mul_zero]
  have ab : a * b = 0 := key _ (by rw [← mul_assoc, Ua.1]) s1 s2'
  have ba : b * a = 0 := key _ (by rw [← mul_assoc, Ub.1]) s2 s1'
  have byc : b * y' = y' * b := by
    have h3 : h' * (b * y' - y' * b) = 0 := by
      linear_combination (norm := noncomm_ring) W2 - Hhy * b + y' * b_h - y' * b_h
    have h4 : f * (b * y' - y' * b) = 0 := by
      rw [← Hh, mul_assoc, h3, mul_zero]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, Ub.1, Uy.1] at h4
    exact sub_eq_zero.1 h4
  have hg : g = h' * a * y' := dbl _ _ (by
    linear_combination (norm := noncomm_ring) -T1 + Hhy * a - h' * N1)
  refine two t ?_
  rw [← T2, hg]
  have p1 : h' * b * (h' * a * y') = 0 := by
    linear_combination (norm := noncomm_ring) h' * h' * ba * y' - h' * b_h * a * y'
  have p2 : h' * a * y' * (h' * b) = 0 := by
    linear_combination (norm := noncomm_ring)
      h' * a * Hhy * b - h' * a * h' * byc.symm - h' * (a_h.symm) * b * y' - h' * h' * ab * y'
  rw [p1, p2, add_zero]

end H2ALG
