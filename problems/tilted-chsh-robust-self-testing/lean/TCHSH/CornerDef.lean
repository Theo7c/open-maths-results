import TCHSH.Core
/-! Readable formulas for the two corners: the operator in a basis adapted to the double zero, with the small block divided by `r²`. -/
open Real
noncomputable section
namespace TCHSH
/-- the quantities the corner formulas are built from -/
structure At where
  (cg al iw c S s q r saR sdR ca cd qa qd gaR gbR : ℝ)
namespace At
variable (A : At)
def mix := A.qa + A.qd - A.r ^ 2 * (A.qa * A.qd)
def base := A.s * A.q - 3 / 4
/-- low block, first diagonal entry over `r²`, near `b = 0` -/
def l11 := A.s * (A.al * A.qa + A.mix * 2)
def l22 := A.s * (A.mix * 2 - A.al * A.qa)
def e3a := (A.c + (1 - A.S) * (1 / √2)) / 4
def e3b := A.cg * A.s * 4 - A.c / 4 - A.cg * A.iw / 2
def e2b := A.cg * A.s * 4 - A.cg * A.iw / 2
def ZI := A.c * (1 / √2 / 4) * A.gaR - A.s * A.al * A.saR
def ZX3 := A.gaR * (1 / √2 / 4) - A.s * (A.saR * A.cd) * 2
def XZ3 := A.S * A.gbR * (1 / √2 / 4) - A.s * (A.ca * A.sdR) * 2
def ZZ3 := A.s * (A.saR * A.sdR) * 2 - A.S * A.gaR * A.gbR * (1 / √2 / 4)
def YY := A.S * A.gaR * A.gbR / 4
def ZZ2 := A.s * (A.saR * A.cd) * 2 - A.S * A.gaR * (1 / √2 / 4)
def IX2 := A.c * A.gbR / 4
def XX2 := A.gbR * (1 / √2 / 4) - A.s * (A.ca * A.sdR) * 2
def ZX2 := A.gaR * A.gbR * (1 / √2 / 4) - A.s * (A.saR * A.sdR) * 2
end At
/-- a symmetric 4x4 form in block shape: low block `l`, coupling `c`, high block `h` -/
structure Bl where
  (l11 l22 l12 c11 c12 c21 c22 h1 h2 h12 : ℝ)
namespace Bl
variable (B : Bl)
def dH := B.h1 * B.h2 - B.h12 ^ 2
def E11 := B.l11 * B.dH - (B.c11 * B.c11 * B.h2 + B.c12 * B.c12 * B.h1 - (B.c11 * B.c12 + B.c12 * B.c11) * B.h12)
def E22 := B.l22 * B.dH - (B.c21 * B.c21 * B.h2 + B.c22 * B.c22 * B.h1 - (B.c21 * B.c22 + B.c22 * B.c21) * B.h12)
def E12 := B.l12 * B.dH - (B.c11 * B.c21 * B.h2 + B.c12 * B.c22 * B.h1 - (B.c11 * B.c22 + B.c12 * B.c21) * B.h12)
def dE := B.E11 * B.E22 - B.E12 ^ 2
def form (u1 u2 v1 v2 : ℝ) := B.l11 * u1 ^ 2 + 2 * B.l12 * u1 * u2 + B.l22 * u2 ^ 2 + 2 * (B.c11 * u1 * v1 + B.c12 * u1 * v2 + B.c21 * u2 * v1 + B.c22 * u2 * v2)
  + B.h1 * v1 ^ 2 + 2 * B.h12 * v1 * v2 + B.h2 * v2 ^ 2
/-- positivity of a 2x2 form -/
theorem two {p q r x y : ℝ} (hp : 0 < p) (hd : 0 < p * q - r ^ 2) (h : x ≠ 0 ∨ y ≠ 0) : 0 < p * x ^ 2 + 2 * r * x * y + q * y ^ 2 := by
  have e : p * (p * x ^ 2 + 2 * r * x * y + q * y ^ 2) = (p * x + r * y) ^ 2 + (p * q - r ^ 2) * y ^ 2 := by ring
  refine pos_of_mul_pos_right (a := p) ?_ hp.le
  rw [e]
  rcases eq_or_ne y 0 with rfl | hy
  · have hx := h.resolve_right (by simp); have := mul_ne_zero hp.ne' hx; have : 0 < (p * x) ^ 2 := by positivity
    nlinarith
  · have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg (p * x + r * y), mul_pos hd this]
/-- Schur complement: the four checked numbers make the form positive -/
theorem form_pos (h1 : 0 < B.h1) (h2 : 0 < B.dH) (h3 : 0 < B.E11) (h4 : 0 < B.dE) {u1 u2 v1 v2 : ℝ} (h : (u1 ≠ 0 ∨ u2 ≠ 0) ∨ (v1 ≠ 0 ∨ v2 ≠ 0)) :
    0 < B.form u1 u2 v1 v2 := by
  obtain ⟨w1, hw1⟩ : ∃ w, w = B.dH * v1 + (B.h2 * (B.c11 * u1 + B.c21 * u2) - B.h12 * (B.c12 * u1 + B.c22 * u2)) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w, w = B.dH * v2 + (B.h1 * (B.c12 * u1 + B.c22 * u2) - B.h12 * (B.c11 * u1 + B.c21 * u2)) := ⟨_, rfl⟩
  have e : B.dH ^ 2 * B.form u1 u2 v1 v2 = B.dH * (B.E11 * u1 ^ 2 + 2 * B.E12 * u1 * u2 + B.E22 * u2 ^ 2)
      + (B.h1 * w1 ^ 2 + 2 * B.h12 * w1 * w2 + B.h2 * w2 ^ 2) := by
    rw [hw1, hw2]; unfold E11 E12 E22 form dH; ring
  refine pos_of_mul_pos_right (a := B.dH ^ 2) ?_ (by positivity)
  rw [e]
  have nn : ∀ {p q r : ℝ}, 0 < p → 0 < p * q - r ^ 2 → ∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * r * x * y + q * y ^ 2 := by
    intro p q r hp hd x y
    by_cases hx : x ≠ 0 ∨ y ≠ 0
    · exact (two hp hd hx).le
    · push Not at hx; rw [hx.1, hx.2]; simp
  by_cases hu : u1 ≠ 0 ∨ u2 ≠ 0
  · have := two (r := B.E12) h3 h4 hu; have := nn (r := B.h12) h1 h2 w1 w2
    positivity
  · have hv := h.resolve_left hu
    push Not at hu; obtain ⟨rfl, rfl⟩ := hu
    have hw : w1 ≠ 0 ∨ w2 ≠ 0 := by
      rcases hv with hv | hv
      · left; rw [hw1]; simpa using ⟨h2.ne', hv⟩
      · right; rw [hw2]; simpa using ⟨h2.ne', hv⟩
    have := two (r := B.h12) h1 h2 hw
    simpa using this
end Bl
/-- block form near `a = 0, b = 0`; the constants of the low block enter with weight `k ≤ 1/r²` -/
def At.bl3 (A : At) (k : ℝ) : Bl where
  l11 := A.l11 + A.e3a * k
  l22 := A.l22 + A.e3b * k
  l12 := A.ZZ3 - A.YY
  c11 := A.ZI + A.ZX3
  c12 := A.XZ3
  c21 := -A.XZ3
  c22 := A.ZI - A.ZX3
  h1 := A.base - (A.c * (1 / √2 / 4) - A.s * A.al * A.ca) + A.c / 4 - (1 / √2 / 4 - A.s * (A.ca * A.cd) * 2)
  h2 := A.base + (A.c * (1 / √2 / 4) - A.s * A.al * A.ca) - A.c / 4 - (1 / √2 / 4 - A.s * (A.ca * A.cd) * 2)
  h12 := (A.ZZ3 + A.YY) * A.r ^ 2
/-- block form near `a = 0, b = π/2` -/
def At.bl2 (A : At) (k : ℝ) : Bl where
  l11 := A.l11
  l22 := A.l22 + A.e2b * k
  l12 := A.ZX2 + A.YY
  c11 := A.ZI + A.ZZ2
  c12 := A.IX2 + A.XX2
  c21 := A.IX2 - A.XX2
  c22 := A.ZI - A.ZZ2
  h1 := A.base - (A.c * (1 / √2 / 4) - A.s * A.al * A.ca) - (A.S * (1 / √2 / 4) - A.s * (A.ca * A.cd) * 2)
  h2 := A.base + (A.c * (1 / √2 / 4) - A.s * A.al * A.ca) - (A.S * (1 / √2 / 4) - A.s * (A.ca * A.cd) * 2)
  h12 := (A.ZX2 - A.YY) * A.r ^ 2
/-- `(1 - cos x) / r²` for `x = r u` -/
def vq (r u : ℝ) : ℝ := u ^ 2 * Real.sinc (r * u * (1 / 2)) ^ 2 * (1 / 2)
/-- the quantities at `(a, d) = r (cos p, sin p)`, `α = 2 cos g`; `D` is Bob's scale (`b*` or `π/2 - b*`) -/
def cAt (D r p g : ℝ) : At :=
  let w := √(Real.cos g ^ 2 + 1)
  let q := w * (2 * √2)
  let er := Real.sin p * (π / 4) * D⁻¹
  let saR := Real.cos p * Real.sinc (r * Real.cos p)
  { cg := Real.cos g, al := Real.cos g * 2, iw := w⁻¹, c := Real.cos g * w⁻¹ * √2, S := Real.sin g * w⁻¹
    s := (q + Real.cos g * 2 + 2) * (q * 3 - Real.sin g * 2 - Real.cos g * (2 * √2)) * (q * 16 * (1 - Real.cos g) ^ 2)⁻¹
    q := q, r := r, saR := saR, sdR := Real.sin p * Real.sinc (r * Real.sin p), ca := Real.cos (r * Real.cos p), cd := Real.cos (r * Real.sin p)
    qa := vq r (Real.cos p), qd := vq r (Real.sin p), gaR := (saR - r * vq r (Real.cos p)) * (1 + √2)
    gbR := (er * Real.sinc (r * er) - r * vq r er) * (1 + √2) }
def bl3 (r p g : ℝ) : Bl := (cAt (Real.arcsin (Real.sin g * (1 / √2))) r p g).bl3 11
def bl2 (r p g : ℝ) : Bl := (cAt (π / 2 - Real.arcsin (Real.sin g * (1 / √2))) r p g).bl2 11
end TCHSH
