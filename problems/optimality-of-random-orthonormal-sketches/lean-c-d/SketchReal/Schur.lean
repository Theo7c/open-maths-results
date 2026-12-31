import SketchReal.Proj

/-! Nyström approximation for general sizes: the residual `H - N` is a compression of `H`, it
dominates every `R ≤ H` with `R Ω = 0`, and its trace is a minimum. Also the scale
`ν = 1 / tr(Ω (Ω*HΩ)⁻¹ Ω*)`, which is computable from the data. -/

open Matrix WithLp Module
open scoped ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-! Quadratic forms through `app`. -/

theorem quad_eq {M Y : Matrix ι ι 𝕜} (h : M = Yᴴ * Y) (x : EuclideanSpace 𝕜 ι) :
    ⟪x, app M x⟫ = ‖app Y x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_app, app_app, h]

theorem quad_nonneg {M : Matrix ι ι 𝕜} (h : M.PosSemidef) (x : EuclideanSpace 𝕜 ι) :
    0 ≤ ⟪x, app M x⟫ := by
  obtain ⟨Y, hY⟩ := exists_sqrt h
  rw [quad_eq hY]; positivity

theorem psd_of_quad {M : Matrix ι ι 𝕜} (hM : Mᴴ = M)
    (h : ∀ x : EuclideanSpace 𝕜 ι, 0 ≤ ⟪x, app M x⟫) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  have h1 := h (toLp 2 x)
  rw [real_inner_eq, app_apply, dotProduct_comm] at h1
  have h2 : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, hM, ← dotProduct_mulVec]
  rw [RCLike.nonneg_iff]
  exact ⟨h1, RCLike.conj_eq_iff_im.1 h2⟩

theorem app_norm_le (Y : Matrix κ ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ‖app Y x‖ ^ 2 ≤ frobSq Y * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(app Y x) i‖ ≤ ∑ j, ‖Y i j‖ * ‖x j‖ := by
    rw [app_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => norm_mul _ _
  calc _ ≤ (∑ j, ‖Y i j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem frob_mul_le (X : Matrix ρ κ 𝕜) (Y : Matrix κ ι 𝕜) :
    frobSq (X * Y) ≤ frobSq X * frobSq Y := by
  have h : ∀ j, ∑ i, ‖(X * Y) i j‖ ^ 2 ≤ frobSq X * ∑ k, ‖Y k j‖ ^ 2 := by
    intro j
    have := app_norm_le X (toLp 2 fun k => Y k j)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
    exact this
  calc frobSq (X * Y) = ∑ j, ∑ i, ‖(X * Y) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, frobSq X * ∑ k, ‖Y k j‖ ^ 2 := Finset.sum_le_sum fun j _ => h j
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl

theorem trace_psd {M : Matrix ι ι 𝕜} (h : M.PosSemidef) : 0 ≤ RCLike.re M.trace :=
  (RCLike.nonneg_iff.1 h.trace_nonneg).1

theorem trace_mono {A B : Matrix ι ι 𝕜} (h : (B - A).PosSemidef) :
    RCLike.re A.trace ≤ RCLike.re B.trace := by
  have := trace_psd h
  rw [trace_sub, map_sub] at this; linarith

theorem quad_le_trace {M : Matrix ι ι 𝕜} (h : M.PosSemidef) (x : EuclideanSpace 𝕜 ι) :
    ⟪x, app M x⟫ ≤ RCLike.re M.trace * ‖x‖ ^ 2 := by
  obtain ⟨Y, hY⟩ := exists_sqrt h
  rw [quad_eq hY, hY, ← frobSq_eq, RCLike.ofReal_re]
  exact app_norm_le Y x

theorem inv_anti {K L : Matrix κ κ 𝕜} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (uK : IsUnit K.det) (uL : IsUnit L.det) (h : (K - L).PosSemidef) :
    (L⁻¹ - K⁻¹).PosSemidef := by
  have sK : (K⁻¹)ᴴ = K⁻¹ := hK.inv.isHermitian
  have sL : (L⁻¹)ᴴ = L⁻¹ := hL.inv.isHermitian
  have e : L⁻¹ - K⁻¹ = (K⁻¹ - L⁻¹)ᴴ * L * (K⁻¹ - L⁻¹) + (K⁻¹)ᴴ * (K - L) * K⁻¹ := by
    rw [conjTranspose_sub, sK, sL]
    have a1 : L⁻¹ * L = 1 := nonsing_inv_mul _ uL
    have a2 : L * L⁻¹ = 1 := mul_nonsing_inv _ uL
    have a3 : K⁻¹ * K = 1 := nonsing_inv_mul _ uK
    calc L⁻¹ - K⁻¹ = K⁻¹ * L * K⁻¹ - K⁻¹ * (L * L⁻¹) - (L⁻¹ * L) * K⁻¹ + (L⁻¹ * L) * L⁻¹ +
          ((K⁻¹ * K) * K⁻¹ - K⁻¹ * L * K⁻¹) := by
          rw [a1, a2, a3]; simp only [Matrix.mul_one, Matrix.one_mul]; abel
      _ = _ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [e]
  exact (hL.conjTranspose_mul_mul_same _).add (h.conjTranspose_mul_mul_same _)

/-- Nyström approximation, from `Ω` and `Y = H Ω`. -/
noncomputable def nys (Ω Y : Matrix ι κ 𝕜) : Matrix ι ι 𝕜 := Y * (Ωᴴ * Y)⁻¹ * Yᴴ

/-- What Nyström misses. -/
noncomputable def res (H : Matrix ι ι 𝕜) (Ω : Matrix ι κ 𝕜) : Matrix ι ι 𝕜 := H - nys Ω (H * Ω)

section
variable {H : Matrix ι ι 𝕜} {Ω : Matrix ι κ 𝕜} (hH : H.PosSemidef)
  (hK : IsUnit (Ωᴴ * (H * Ω)).det)
include hH

theorem gramK_psd : (Ωᴴ * (H * Ω)).PosSemidef := by
  have := hH.conjTranspose_mul_mul_same Ω
  rwa [Matrix.mul_assoc] at this

theorem kinv_star : ((Ωᴴ * (H * Ω))⁻¹)ᴴ = (Ωᴴ * (H * Ω))⁻¹ := (gramK_psd hH).inv.isHermitian

include hK

theorem data_res : Ωᴴ * res H Ω = 0 := by
  have h1 : Ωᴴ * nys Ω (H * Ω) = Ωᴴ * H := by
    rw [nys, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hK, Matrix.one_mul,
      conjTranspose_mul, hH.isHermitian.eq]
  rw [res, Matrix.mul_sub, h1, sub_self]

theorem res_split (X : Matrix κ ι 𝕜) :
    (1 - Ω * X)ᴴ * H * (1 - Ω * X) = res H Ω +
      (X - (Ωᴴ * (H * Ω))⁻¹ * (H * Ω)ᴴ)ᴴ * (Ωᴴ * (H * Ω)) *
        (X - (Ωᴴ * (H * Ω))⁻¹ * (H * Ω)ᴴ) := by
  have hs := kinv_star hH (Ω := Ω)
  have hZ : (H * Ω)ᴴ = Ωᴴ * H := by rw [conjTranspose_mul, hH.isHermitian.eq]
  set K := Ωᴴ * (H * Ω) with hKd
  have a1 : K⁻¹ * K = 1 := nonsing_inv_mul _ hK
  have a2 : K * K⁻¹ = 1 := mul_nonsing_inv _ hK
  have e1 : (X - K⁻¹ * (H * Ω)ᴴ)ᴴ = Xᴴ - H * Ω * K⁻¹ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hs]
  have e2 : (1 - Ω * X)ᴴ = 1 - Xᴴ * Ωᴴ := by simp [conjTranspose_mul]
  rw [e1, e2, res, nys, ← hKd, hZ]
  have b1 : (1 - Xᴴ * Ωᴴ) * H * (1 - Ω * X) =
      H - H * Ω * X - Xᴴ * (Ωᴴ * H) + Xᴴ * K * X := by
    rw [hKd]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]; abel
  have b2 : (Xᴴ - H * Ω * K⁻¹) * K * (X - K⁻¹ * (Ωᴴ * H)) =
      Xᴴ * K * X - Xᴴ * (K * K⁻¹) * (Ωᴴ * H) - H * Ω * (K⁻¹ * K) * X +
        H * Ω * (K⁻¹ * K) * K⁻¹ * (Ωᴴ * H) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [b1, b2, a1, a2]
  simp only [Matrix.mul_one]
  abel

/-- `H - N` is the compression of `H` by `W = 1 - Ω K⁻¹ (HΩ)*`. -/
theorem res_comp : (1 - Ω * ((Ωᴴ * (H * Ω))⁻¹ * (H * Ω)ᴴ))ᴴ * H *
    (1 - Ω * ((Ωᴴ * (H * Ω))⁻¹ * (H * Ω)ᴴ)) = res H Ω := by
  rw [res_split hH hK]; simp

theorem res_psd : (res H Ω).PosSemidef := by
  rw [← res_comp hH hK]; exact hH.conjTranspose_mul_mul_same _

/-- The residual dominates every `R ≤ H` that vanishes on `Ω`. -/
theorem res_ge {R : Matrix ι ι 𝕜} (hR : Rᴴ = R) (hRΩ : R * Ω = 0) (hHR : (H - R).PosSemidef) :
    (res H Ω - R).PosSemidef := by
  set W := 1 - Ω * ((Ωᴴ * (H * Ω))⁻¹ * (H * Ω)ᴴ) with hW
  have h1 : R * W = R := by rw [hW, Matrix.mul_sub, ← Matrix.mul_assoc R, hRΩ]; simp
  have h2 : Wᴴ * R * W = R := by
    rw [Matrix.mul_assoc, h1]
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hR] at this
  have h3 : res H Ω - R = Wᴴ * (H - R) * W := by
    rw [← res_comp hH hK, ← hW, Matrix.mul_sub Wᴴ H R, Matrix.sub_mul (Wᴴ * H) (Wᴴ * R) W, h2]
  rw [h3]; exact hHR.conjTranspose_mul_mul_same _

/-- The trace of the residual is a minimum. -/
theorem res_trace_min (X : Matrix κ ι 𝕜) :
    RCLike.re (res H Ω).trace ≤ RCLike.re ((1 - Ω * X)ᴴ * H * (1 - Ω * X)).trace := by
  refine trace_mono ?_
  rw [res_split hH hK X, add_sub_cancel_left]
  exact (gramK_psd hH).conjTranspose_mul_mul_same _
end

/-! The scale `ν`. -/

/-- `tr(Ω (Ω*Y)⁻¹ Ω*)`. -/
noncomputable def tau (Ω Y : Matrix ι κ 𝕜) : ℝ := RCLike.re (Ω * (Ωᴴ * Y)⁻¹ * Ωᴴ).trace

noncomputable def nu (Ω Y : Matrix ι κ 𝕜) : ℝ := (tau Ω Y)⁻¹

section
variable {H : Matrix ι ι 𝕜} {Ω : Matrix ι κ 𝕜} (hH : H.PosSemidef)
include hH

theorem tau_nonneg : 0 ≤ tau Ω (H * Ω) := by
  have := (gramK_psd hH (Ω := Ω)).inv.mul_mul_conjTranspose_same Ω
  exact trace_psd this

theorem nu_nonneg : 0 ≤ nu Ω (H * Ω) := inv_nonneg.2 (tau_nonneg hH)

theorem quad_tau (hK : IsUnit (Ωᴴ * (H * Ω)).det) (x : EuclideanSpace 𝕜 κ) (s : ℝ) :
    0 ≤ ⟪app Ω x, app H (app Ω x)⟫ - 2 * s * ‖app Ω x‖ ^ 2 +
      s ^ 2 * (tau Ω (H * Ω) * ‖app Ω x‖ ^ 2) := by
  set K := Ωᴴ * (H * Ω) with hKd
  set u := app Ω x with hu
  set b := app Ωᴴ u with hb
  set y := app K⁻¹ b with hy
  have hKs : Kᴴ = K := (gramK_psd hH).isHermitian
  have hKis : (K⁻¹)ᴴ = K⁻¹ := kinv_star hH
  have h0 := quad_nonneg (gramK_psd hH (Ω := Ω)) (x - s • y)
  rw [← hKd] at h0
  have e1 : app K y = b := by rw [hy, app_app, mul_nonsing_inv _ hK, app_one]
  have e2 : ⟪x, app K x⟫ = ⟪u, app H u⟫ := by
    rw [hu, inner_app, app_app, app_app, Matrix.mul_assoc, ← hKd]
  have e3 : ⟪x, b⟫ = ‖u‖ ^ 2 := by rw [hb, ← inner_app, ← hu, real_inner_self_eq_norm_sq]
  have e4 : ⟪y, app K x⟫ = ‖u‖ ^ 2 := by
    rw [← e3, real_inner_comm, inner_app, hKs, e1]
  have e5 : ⟪y, b⟫ ≤ tau Ω (H * Ω) * ‖u‖ ^ 2 := by
    have h1 := quad_le_trace ((gramK_psd hH (Ω := Ω)).inv.mul_mul_conjTranspose_same Ω) u
    have h2 : ⟪u, app (Ω * K⁻¹ * Ωᴴ) u⟫ = ⟪y, b⟫ := by
      rw [← app_app, ← app_app, ← hb, ← hy, real_inner_comm, inner_app, ← hb]
    rw [← h2]; exact h1
  have e6 : ⟪x - s • y, app K (x - s • y)⟫ =
      ⟪u, app H u⟫ - 2 * s * ‖u‖ ^ 2 + s ^ 2 * ⟪y, b⟫ := by
    rw [map_sub, map_smul, e1, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      e2, e3, e4]
    ring
  rw [e6] at h0
  nlinarith [mul_le_mul_of_nonneg_left e5 (sq_nonneg s)]

theorem tau_pos (hK : IsUnit (Ωᴴ * (H * Ω)).det) (x : EuclideanSpace 𝕜 κ) (hx : app Ω x ≠ 0) :
    0 < tau Ω (H * Ω) := by
  rcases (tau_nonneg hH (Ω := Ω)).eq_or_lt with h | h
  · exfalso
    have h1 := quad_tau hH hK x
    have h2 := quad_nonneg hH (app Ω x)
    have h3 : 0 < ‖app Ω x‖ ^ 2 := by positivity
    set Q := ⟪app Ω x, app H (app Ω x)⟫
    have h4 := h1 ((Q + 1) / ‖app Ω x‖ ^ 2)
    rw [← h] at h4
    have h5 : 2 * ((Q + 1) / ‖app Ω x‖ ^ 2) * ‖app Ω x‖ ^ 2 = 2 * (Q + 1) := by field_simp
    rw [h5] at h4
    linarith
  · exact h

/-- `ν` is at most every Rayleigh quotient of `H` on the range of `Ω`. -/
theorem nu_le (hK : IsUnit (Ωᴴ * (H * Ω)).det) (x : EuclideanSpace 𝕜 κ) (hx : app Ω x ≠ 0) {T : ℝ}
    (hT : ⟪app Ω x, app H (app Ω x)⟫ ≤ T * ‖app Ω x‖ ^ 2) : nu Ω (H * Ω) ≤ T := by
  have h0 := tau_pos hH hK x hx
  have h1 := quad_tau hH hK x (nu Ω (H * Ω))
  have h3 : 0 < ‖app Ω x‖ ^ 2 := by positivity
  have h4 : nu Ω (H * Ω) ^ 2 * (tau Ω (H * Ω) * ‖app Ω x‖ ^ 2) =
      nu Ω (H * Ω) * ‖app Ω x‖ ^ 2 := by
    unfold nu; field_simp
  rw [h4] at h1
  have h5 : nu Ω (H * Ω) * ‖app Ω x‖ ^ 2 ≤ T * ‖app Ω x‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right h5 h3

/-- Lower bound for `ν`. `A` is the part of `Ω` seen by `H`. -/
theorem nu_ge (hK : IsUnit (Ωᴴ * (H * Ω)).det) (A : Matrix ρ κ 𝕜) (hA : IsUnit (Aᴴ * A).det)
    {d : ℝ} (hd : 0 < d) (hle : (Ωᴴ * (H * Ω) - (d : 𝕜) • (Aᴴ * A)).PosSemidef)
    (x : EuclideanSpace 𝕜 κ) (hx : app Ω x ≠ 0) :
    d * (frobSq Ω * RCLike.re ((Aᴴ * A)⁻¹).trace)⁻¹ ≤ nu Ω (H * Ω) := by
  have hd' : (d : 𝕜) ≠ 0 := by exact_mod_cast hd.ne'
  have h0 := tau_pos hH hK x hx
  have hL : ((d : 𝕜) • (Aᴴ * A)).PosSemidef := (gram_psd A).smul (by exact_mod_cast hd.le)
  have uL : IsUnit ((d : 𝕜) • (Aᴴ * A)).det := by
    rw [det_smul]; exact ((isUnit_iff_ne_zero.2 hd').pow _).mul hA
  have h1 := inv_anti (gramK_psd hH) hL hK uL hle
  have h2 : ((d : 𝕜) • (Aᴴ * A))⁻¹ = ((d⁻¹ : ℝ) : 𝕜) • (Aᴴ * A)⁻¹ := by
    apply inv_eq_left_inv
    rw [smul_mul_smul_comm, nonsing_inv_mul _ hA, ← RCLike.ofReal_mul, inv_mul_cancel₀ hd.ne']
    simp
  have h3 := trace_mono (A := Ω * (Ωᴴ * (H * Ω))⁻¹ * Ωᴴ) (B := Ω * ((d : 𝕜) • (Aᴴ * A))⁻¹ * Ωᴴ) (by
    have := h1.mul_mul_conjTranspose_same Ω
    rwa [Matrix.mul_sub, Matrix.sub_mul] at this)
  obtain ⟨Z, hZ⟩ := exists_sqrt (inv_psd A)
  have h4 : RCLike.re (Ω * (Aᴴ * A)⁻¹ * Ωᴴ).trace ≤ frobSq Ω * RCLike.re ((Aᴴ * A)⁻¹).trace := by
    have e1 : Ω * (Aᴴ * A)⁻¹ * Ωᴴ = (Ω * Zᴴ) * (Ω * Zᴴ)ᴴ := by
      rw [hZ, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [e1, ← frobSq_eq', RCLike.ofReal_re]
    refine (frob_mul_le _ _).trans (le_of_eq ?_)
    rw [frobSq_conjTranspose, hZ, ← frobSq_eq, RCLike.ofReal_re]
  have h5 : tau Ω (H * Ω) ≤ d⁻¹ * (frobSq Ω * RCLike.re ((Aᴴ * A)⁻¹).trace) := by
    refine h3.trans ?_
    rw [h2, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 := inv_anti₀ h0 h5
  rwa [mul_inv, inv_inv] at h6
end

/-- Orthonormal complement of an injective matrix, with factorisation. -/
theorem exists_frame {l p : ℕ} (A : Matrix ι (Fin l) 𝕜) (hA : IsUnit (Aᴴ * A).det)
    (hc : p + l = Fintype.card ι) : ∃ C : Matrix ι (Fin p) 𝕜, Cᴴ * C = 1 ∧ Cᴴ * A = 0 ∧
      ∀ {τ : Type} [Fintype τ] (M : Matrix ι τ 𝕜), Cᴴ * M = 0 →
        ∃ X : Matrix (Fin l) τ 𝕜, M = A * X := by
  obtain ⟨σ, _, _, C, h1, h2, h3, h4⟩ := exists_proj' A hA
  rw [Fintype.card_fin] at h1
  let e : Fin p ≃ σ := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  refine ⟨C.submatrix id e, ?_, ?_, fun {τ} _ M hM => ?_⟩
  · ext a b
    have := congrFun (congrFun h2 (e a)) (e b)
    simp only [one_apply, e.injective.eq_iff] at this
    rw [one_apply, ← this]; rfl
  · ext a b
    exact congrFun (congrFun h3 (e a)) b
  · have hM' : Cᴴ * M = 0 := by
      ext a b
      have := congrFun (congrFun hM (e.symm a)) b
      simpa [mul_apply] using this
    have h5 : ∀ j, ∃ c, (fun i => M i j) = A *ᵥ c := by
      intro j
      obtain ⟨c, hc⟩ := h4 fun i => M i j
      have : Cᴴ *ᵥ (fun i => M i j) = 0 := by
        funext a; exact congrFun (congrFun hM' a) j
      rw [this, mulVec_zero, sub_zero] at hc
      exact ⟨c, hc⟩
    choose c hc using h5
    refine ⟨Matrix.of fun i j => c j i, ?_⟩
    ext i j
    exact congrFun (hc j) i

end SketchReal
