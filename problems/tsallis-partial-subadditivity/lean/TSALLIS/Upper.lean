import TSALLIS.Lower

/-! Upper bound: `(σ+κ)^s ≤ σ^s + (1 - a^s)` for `s ≥ 1`, `0 ≤ σ ≤ a`, `κ ≥ 0`, `a + tr κ = 1`. -/

open Matrix Set
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma tr_nn {κ : Matrix n n ℂ} (hκ : 0 ≤ κ) : 0 ≤ κ.trace.re :=
  (Complex.nonneg_iff.1 (psd.1 hκ).trace_nonneg).1

/-- `Sκ + κS ≤ cκ + eS` for `0 ≤ S ≤ c`, `0 ≤ κ ≤ e`. -/
lemma anti_le2 {S κ : Matrix n n ℂ} {c e : ℝ} (hS : 0 ≤ S) (hc : S ≤ c • 1) (hc0 : 0 ≤ c)
    (hκ : 0 ≤ κ) (he : κ ≤ e • 1) (he0 : 0 ≤ e) : S * κ + κ * S ≤ c • κ + e • S := by
  rcases hc0.eq_or_lt with h0 | h0
  · have : S = 0 := le_antisymm (by simpa [← h0] using hc) hS
    rw [this, ← h0]; simp
  have hSh := (psd.1 hS).1
  have p1 := smul_nn (inv_nonneg.2 hc0) (hconj_nn hκ ((herm_smul_one c).sub hSh))
  have p2 := smul_nn (inv_nonneg.2 hc0) (hconj_nn (sub_nonneg.2 he) hSh)
  have p3 := smul_nn (mul_nonneg (inv_nonneg.2 hc0) he0) (sub_nonneg.2 (sq_le hS hc))
  rw [← sub_nonneg]
  convert add_nonneg (add_nonneg p1 p2) p3 using 1
  have hi : c⁻¹ * c = 1 := inv_mul_cancel₀ h0.ne'
  have e1 : c⁻¹ • ((c • 1 - S) * κ * (c • 1 - S)) = c • κ - (S * κ + κ * S)
      + c⁻¹ • (S * κ * S) := by
    have : (c • 1 - S) * κ * (c • 1 - S) = (c * c) • κ - c • (S * κ + κ * S) + S * κ * S := by nc
    rw [this, smul_add, smul_sub, smul_smul, smul_smul, ← mul_assoc, hi, one_mul, one_smul]
  have e2 : (c⁻¹ * e) • (c • S - S * S) = e • S - (c⁻¹ * e) • (S * S) := by
    rw [smul_sub, smul_smul, show c⁻¹ * e * c = e by field_simp]
  rw [e1, e2]; nc

/-- Derivative estimate for `x²/(x+l)`. -/
lemma d1 {R κ : Matrix n n ℂ} {τ l : ℝ} (hR : 0 ≤ R) (hτ : R ≤ τ • 1) (hτ0 : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hl : 0 < l) :
    0 ≤ (κ.trace.re * (1 - (l / (τ + l)) ^ 2)) • 1 - (κ - (l ^ 2) • (rs l R * κ * rs l R)) := by
  obtain ⟨n1, n2⟩ := rs_bd hR hl hτ
  set Q := rs l R
  set ν := l / (τ + l) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ 1 := by rw [hν, div_le_one (by positivity)]; linarith
  set h := l • Q - ν • 1 with hh
  have hh0 : 0 ≤ h := sub_nonneg.2 n1
  have hh1 : h ≤ (1 - ν) • 1 := by
    rw [hh, sub_smul, one_smul]; exact sub_le_sub_right n2 _
  have lQ : l • Q = h + ν • 1 := by rw [hh]; abel
  have p1 := smul_nn hν0.le (ac hκ hh0 hh1)
  have p2 := hconj_nn hκ (psd.1 hh0).1
  have p3 := smul_nn (sub_nonneg.2 hν1) (sub_nonneg.2 (le_tr (psd.1 hκ)))
  convert add_nonneg (add_nonneg p1 p2) p3 using 1
  have e : (l ^ 2) • (Q * κ * Q) = (h + ν • 1) * κ * (h + ν • 1) := by
    rw [← lQ]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  rw [e]; nc

/-- Derivative estimate for `x³/(x+l)`. -/
lemma d2 {R κ : Matrix n n ℂ} {τ l : ℝ} (hR : 0 ≤ R) (hτ : R ≤ τ • 1) (hτ0 : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hl : 0 < l) :
    0 ≤ (κ.trace.re * (2 * τ - l + l * (l / (τ + l)) ^ 2)) • 1
      - (R * κ + κ * R - l • κ + (l ^ 3) • (rs l R * κ * rs l R)) := by
  obtain ⟨n1, n2⟩ := rs_bd hR hl hτ
  obtain ⟨q1, q2⟩ := rs_mul hR hl
  set e := κ.trace.re
  have he0 : 0 ≤ e := tr_nn hκ
  have he : κ ≤ e • 1 := le_tr (psd.1 hκ)
  set Q := rs l R with hQ
  set γ := 1 - l / (τ + l) with hγ
  have hγ' : τ - l * γ = τ * γ := by rw [hγ]; field_simp; ring
  have hγ0 : 0 ≤ γ := by rw [hγ, sub_nonneg, div_le_one (by positivity)]; linarith
  set G := 1 - l • Q with hG
  have hG0 : 0 ≤ G := sub_nonneg.2 n2
  have hG1 : G ≤ γ • 1 := by
    rw [hG, hγ, sub_smul, one_smul]; exact sub_le_sub_left n1 _
  have hRh := (psd.1 hR).1
  -- `Y = R G`
  have hY : R - l • G = cfc (fun x : ℝ => x * (x / (x + l))) R := by
    have := fc_J1 hR hl
    simp only [pow_one] at this
    rw [this, hG, ← hQ, smul_sub, smul_smul, sq]; abel
  have hY0 : 0 ≤ R - l • G := by
    rw [hY]; refine fc_nonneg fun x hx => ?_
    have := spec_nonneg (psd.1 hR) hx; positivity
  have hY1 : R - l • G ≤ (τ * γ) • 1 := by
    rw [hY, ← fc_const _ hRh]; refine fc_mono fun x hx => ?_
    have h0 := spec_nonneg (psd.1 hR) hx
    have h1 := spec_le hRh hτ hx
    have : γ = τ / (τ + l) := by rw [hγ]; field_simp; ring
    rw [this]
    have : x / (x + l) ≤ τ / (τ + l) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact mul_le_mul h1 this (by positivity) hτ0
  have p1 := sub_nonneg.2 (anti_le2 hY0 hY1 (mul_nonneg hτ0 hγ0) hκ he he0)
  have p2 := smul_nn (mul_nonneg hτ0 hγ0) (sub_nonneg.2 he)
  have p3 := smul_nn he0 (sub_nonneg.2 hY1)
  have p4 := smul_nn hl.le (hconj_nn (sub_nonneg.2 he) (psd.1 hG0).1)
  have p5 := smul_nn (mul_nonneg hl.le he0) (sub_nonneg.2 ((sq_le hG0 hG1).trans
    (smul_le_smul_of_nonneg_left hG1 hγ0)))
  convert add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4) p5 using 1
  have lQ : l • Q = 1 - G := by rw [hG]; abel
  have e3 : (l ^ 3) • (Q * κ * Q) = l • ((1 - G) * κ * (1 - G)) := by
    rw [← lQ]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have e4 : 2 * τ - l + l * (l / (τ + l)) ^ 2 = 2 * (τ * γ) + l * γ ^ 2 := by
    have : l / (τ + l) = 1 - γ := by rw [hγ]; ring
    rw [this]; linear_combination 2 * hγ'
  rw [e3, e4]; nc

section
open scoped Matrix.Norms.L2Operator

lemma hasDeriv_res {σ κ : Matrix n n ℂ} {l t : ℝ} (hR : 0 ≤ σ + t • κ) (hl : 0 < l) :
    HasDerivAt (fun t : ℝ => Ring.inverse (σ + t • κ + l • (1 : Matrix n n ℂ)))
      (-(rs l (σ + t • κ) * κ * rs l (σ + t • κ))) t := by
  obtain ⟨q1, q2⟩ := rs_mul hR hl
  let u : (Matrix n n ℂ)ˣ := ⟨σ + t • κ + l • 1, rs l (σ + t • κ), q2, q1⟩
  have h1 : HasDerivAt (fun t : ℝ => σ + t • κ + l • (1 : Matrix n n ℂ)) κ t := by
    have := (((hasDerivAt_id t).smul_const κ).const_add σ).add_const (l • (1 : Matrix n n ℂ))
    simpa using this
  have h2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  have h3 := HasFDerivAt.comp_hasDerivAt (x := t)
    (f := fun t : ℝ => σ + t • κ + l • (1 : Matrix n n ℂ)) h2 h1
  simpa [u, Function.comp_def] using h3

lemma inv_eq_rs {X : Matrix n n ℂ} (hX : 0 ≤ X) {l : ℝ} (hl : 0 < l) :
    Ring.inverse (X + l • (1 : Matrix n n ℂ)) = rs l X := by
  obtain ⟨q1, q2⟩ := rs_mul hX hl
  exact Ring.inverse_unit (⟨X + l • 1, rs l X, q2, q1⟩ : (Matrix n n ℂ)ˣ)

lemma mono_deriv {D D' : ℝ → Matrix n n ℂ} (h0 : (D 0).IsHermitian) (h1 : (D 1).IsHermitian)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D (D' t) t) (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ D' t) :
    D 0 ≤ D 1 := by
  refine le_of_qf h0 h1 fun x => ?_
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => qf X x
      map_add' := fun X Y => by simp [qf, add_mulVec, dotProduct_add]
      map_smul' := fun c X => by simp [qf, smul_mulVec, dotProduct_smul] }
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => qf (D t) x) (qf (D' t) x) t := fun t ht =>
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t (hD t ht)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have := qf_mono (h t (interior_subset ht)) x
  simpa [qf] using this

variable {σ κ : Matrix n n ℂ} {a l : ℝ}

lemma path_le (hσa : σ ≤ a • 1) (hκ : 0 ≤ κ) {t : ℝ} (ht : 0 ≤ t) :
    σ + t • κ ≤ (a + t * κ.trace.re) • 1 := by
  rw [add_smul, mul_smul]
  exact add_le_add hσa (smul_le_smul_of_nonneg_left (le_tr (psd.1 hκ)) ht)

lemma J1 (hσ : 0 ≤ σ) (hσa : σ ≤ a • 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hl : 0 < l) :
    cfc (fun x : ℝ => x ^ 1 * (x / (x + l))) (σ + κ) - cfc (fun x : ℝ => x ^ 1 * (x / (x + l))) σ
      ≤ ((a + κ.trace.re) ^ 1 * ((a + κ.trace.re) / (a + κ.trace.re + l))
          - a ^ 1 * (a / (a + l))) • 1 := by
  set e := κ.trace.re with he
  have he0 : 0 ≤ e := tr_nn hκ
  have hR : ∀ t : ℝ, 0 ≤ t → 0 ≤ σ + t • κ := fun t ht => add_nonneg hσ (smul_nn ht hκ)
  let D : ℝ → Matrix n n ℂ := fun t => ((a + t * e) - l + l ^ 2 * (a + t * e + l)⁻¹) • 1
    - (σ + t • κ - l • 1 + (l ^ 2) • Ring.inverse (σ + t • κ + l • 1))
  have hDe : ∀ t : ℝ, 0 ≤ t → D t = ((a + t * e) ^ 1 * ((a + t * e) / (a + t * e + l))) • 1
      - cfc (fun x : ℝ => x ^ 1 * (x / (x + l))) (σ + t • κ) := fun t ht => by
    simp only [D]
    rw [fc_J1 (hR t ht) hl, inv_eq_rs (hR t ht) hl]
    congr 2
    have : 0 < a + t * e + l := by positivity
    field_simp; ring
  have hherm : ∀ t : ℝ, 0 ≤ t → (D t).IsHermitian := fun t ht => by
    rw [hDe t ht]; exact (herm_smul_one _).sub (cfc_herm _ _)
  have := mono_deriv (D := D) (D' := fun t => (e * (1 - (l / (a + t * e + l)) ^ 2)) • 1
      - (κ - (l ^ 2) • (rs l (σ + t • κ) * κ * rs l (σ + t • κ))))
    (hherm 0 le_rfl) (hherm 1 zero_le_one) (fun t ht => by
      have hp : 0 < a + t * e + l := by have := mul_nonneg ht.1 he0; positivity
      have r1 : HasDerivAt (fun t : ℝ => a + t * e) e t := by
        simpa using ((hasDerivAt_id t).mul_const e).const_add a
      have r2 := ((r1.sub_const l).add (((r1.add_const l).inv hp.ne').const_mul (l ^ 2)))
      have m1 : HasDerivAt (fun t : ℝ => σ + t • κ) κ t := by
        simpa using ((hasDerivAt_id t).smul_const κ).const_add σ
      have m2 := (m1.sub_const (l • (1 : Matrix n n ℂ))).add
        ((hasDeriv_res (hR t ht.1) hl).const_smul (l ^ 2))
      convert (r2.smul_const (1 : Matrix n n ℂ)).sub m2 using 1
      congr 1
      · congr 1; field_simp; ring
      · rw [smul_neg]; abel)
    (fun t ht => d1 (hR t ht.1) (path_le hσa hκ ht.1) (by have := mul_nonneg ht.1 he0; positivity)
      hκ hl)
  rw [hDe 0 le_rfl, hDe 1 zero_le_one] at this
  simp only [zero_smul, one_smul, zero_mul, one_mul, add_zero] at this
  rw [sub_smul]
  rw [← sub_nonneg] at this ⊢
  convert this using 1; abel

lemma J2 (hσ : 0 ≤ σ) (hσa : σ ≤ a • 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hl : 0 < l) :
    cfc (fun x : ℝ => x ^ 2 * (x / (x + l))) (σ + κ) - cfc (fun x : ℝ => x ^ 2 * (x / (x + l))) σ
      ≤ ((a + κ.trace.re) ^ 2 * ((a + κ.trace.re) / (a + κ.trace.re + l))
          - a ^ 2 * (a / (a + l))) • 1 := by
  set e := κ.trace.re with he
  have he0 : 0 ≤ e := tr_nn hκ
  have hR : ∀ t : ℝ, 0 ≤ t → 0 ≤ σ + t • κ := fun t ht => add_nonneg hσ (smul_nn ht hκ)
  let D : ℝ → Matrix n n ℂ := fun t =>
    ((a + t * e) * (a + t * e) - l * (a + t * e) + l ^ 2 - l ^ 3 * (a + t * e + l)⁻¹) • 1
    - ((σ + t • κ) * (σ + t • κ) - l • (σ + t • κ) + (l ^ 2) • 1
        - (l ^ 3) • Ring.inverse (σ + t • κ + l • 1))
  have hDe : ∀ t : ℝ, 0 ≤ t → D t = ((a + t * e) ^ 2 * ((a + t * e) / (a + t * e + l))) • 1
      - cfc (fun x : ℝ => x ^ 2 * (x / (x + l))) (σ + t • κ) := fun t ht => by
    simp only [D]
    rw [fc_J2 (hR t ht) hl, inv_eq_rs (hR t ht) hl]
    congr 2
    have : 0 < a + t * e + l := by positivity
    field_simp; ring
  have hherm : ∀ t : ℝ, 0 ≤ t → (D t).IsHermitian := fun t ht => by
    rw [hDe t ht]; exact (herm_smul_one _).sub (cfc_herm _ _)
  have := mono_deriv (D := D) (D' := fun t =>
      (e * (2 * (a + t * e) - l + l * (l / (a + t * e + l)) ^ 2)) • 1
      - ((σ + t • κ) * κ + κ * (σ + t • κ) - l • κ
        + (l ^ 3) • (rs l (σ + t • κ) * κ * rs l (σ + t • κ))))
    (hherm 0 le_rfl) (hherm 1 zero_le_one) (fun t ht => by
      have hp : 0 < a + t * e + l := by have := mul_nonneg ht.1 he0; positivity
      have r1 : HasDerivAt (fun t : ℝ => a + t * e) e t := by
        simpa using ((hasDerivAt_id t).mul_const e).const_add a
      have r2 := (((r1.mul r1).sub (r1.const_mul l)).add_const (l ^ 2)).sub
        (((r1.add_const l).inv hp.ne').const_mul (l ^ 3))
      have m1 : HasDerivAt (fun t : ℝ => σ + t • κ) κ t := by
        simpa using ((hasDerivAt_id t).smul_const κ).const_add σ
      have m2 := (((m1.mul m1).sub (m1.const_smul l)).add_const ((l ^ 2) • (1 : Matrix n n ℂ))).sub
        ((hasDeriv_res (hR t ht.1) hl).const_smul (l ^ 3))
      convert (r2.smul_const (1 : Matrix n n ℂ)).sub m2 using 1
      congr 1
      · congr 1; field_simp; ring
      · rw [smul_neg]; abel)
    (fun t ht => d2 (hR t ht.1) (path_le hσa hκ ht.1) (by have := mul_nonneg ht.1 he0; positivity)
      hκ hl)
  rw [hDe 0 le_rfl, hDe 1 zero_le_one] at this
  simp only [zero_smul, one_smul, zero_mul, one_mul, add_zero] at this
  rw [sub_smul]
  rw [← sub_nonneg] at this ⊢
  convert this using 1; abel

end

variable {σ κ : Matrix n n ℂ} {a : ℝ}

/-- From resolvents to powers `k + s`, `k = 1, 2`. -/
lemma up_int (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hae : a + κ.trace.re = 1) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (J : ∀ l : ℝ, 0 < l → cfc (fun x : ℝ => x ^ k * (x / (x + l))) (σ + κ)
      - cfc (fun x : ℝ => x ^ k * (x / (x + l))) σ
      ≤ ((a + κ.trace.re) ^ k * ((a + κ.trace.re) / (a + κ.trace.re + l))
          - a ^ k * (a / (a + l))) • 1) :
    pw (k + s) (σ + κ) ≤ pw (k + s) σ + (1 - a ^ ((k : ℝ) + s)) • 1 := by
  refine le_of_qf (cfc_herm _ _) ((cfc_herm _ _).add (herm_smul_one _)) fun x => ?_
  have qsub : ∀ X Y : Matrix n n ℂ, qf (X - Y) x = qf X x - qf Y x := fun X Y => by
    simp [qf, sub_mulVec, dotProduct_sub]
  have qadd : ∀ X Y : Matrix n n ℂ, qf (X + Y) x = qf X x + qf Y x := fun X Y => by
    simp [qf, add_mulVec, dotProduct_add]
  have qsmul : ∀ (c : ℝ) (X : Matrix n n ℂ), qf (c • X) x = c * qf X x := fun c X => by
    simp [qf, smul_mulVec, dotProduct_smul]
  have c := (((Comb.eval zero_le_one).sub (Comb.eval ha)).smul (qf 1 x)).sub
    ((comb_qf (psd.1 (add_nonneg hσ hκ)) x).sub (comb_qf (psd.1 hσ) x))
  have := c.integral k hs (fun l hl => by
    have := qf_mono (J l hl) x
    rw [hae, qsub, qsmul] at this
    linarith)
  simp only [Real.one_rpow] at this
  rw [qadd, qsmul]; simp only [pw]; linarith

lemma up_two (hσ : 0 ≤ σ) (hσa : σ ≤ a • 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hae : a + κ.trace.re = 1) :
    pw 2 (σ + κ) ≤ pw 2 σ + (1 - a ^ (2 : ℝ)) • 1 := by
  have hR := add_nonneg hσ hκ
  have he := le_tr (psd.1 hκ)
  have he0 := tr_nn hκ
  have h2 : ∀ {X : Matrix n n ℂ}, 0 ≤ X → pw 2 X = X * X := fun {X} hX => by
    have := pw_two hX le_rfl; rw [pw_zero hX, mul_one, zero_add] at this; exact this.symm
  rw [h2 hR, h2 hσ, Real.rpow_two]
  set e := κ.trace.re with hee
  have p1 := sub_nonneg.2 (anti_le2 hσ hσa ha hκ he he0)
  have p2 := sub_nonneg.2 (sq_le hκ he)
  have p3 := smul_nn he0 (sub_nonneg.2 (add_le_add hσa he))
  have p4 := smul_nn ha (sub_nonneg.2 he)
  rw [← sub_nonneg]
  convert add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4 using 1
  have : a = 1 - e := by linarith
  rw [this]; nc

lemma up_step (hσ : 0 ≤ σ) (hσa : σ ≤ a • 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hae : a + κ.trace.re = 1)
    {s : ℝ} (hs : 1 ≤ s) (h : pw s (σ + κ) ≤ pw s σ + (1 - a ^ s) • 1) :
    pw (s + 2) (σ + κ) ≤ pw (s + 2) σ + (1 - a ^ (s + 2)) • 1 := by
  have hR := add_nonneg hσ hκ
  have hRh := (psd.1 hR).1
  have he := le_tr (psd.1 hκ)
  have he0 := tr_nn hκ
  have hσh := (psd.1 hσ).1
  have hs0 : 0 ≤ s := by linarith
  set e := κ.trace.re with hee
  have ha1 : a ≤ 1 := by linarith
  set A := a ^ s with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg ha s
  have hAa : A ≤ a := by
    have := Real.rpow_le_rpow_of_exponent_ge' ha ha1 zero_le_one hs
    rwa [Real.rpow_one] at this
  have hA2 : a ^ (s + 2) = A * (a * a) := by
    rw [Real.rpow_add_of_nonneg ha hs0 (by norm_num), Real.rpow_two, sq]
  have hR1 : σ + κ ≤ (1 : ℝ) • 1 := by
    rw [← hae, add_smul]; exact add_le_add hσa he
  set P := pw s σ with hP
  have hPA : P ≤ A • 1 := by
    rw [hP, pw, ← fc_const _ hσh]
    exact fc_mono fun x hx => Real.rpow_le_rpow (spec_nonneg (psd.1 hσ) hx) (spec_le hσh hσa hx) hs0
  set S := pw (s + 1) σ with hS
  have hS1 : P * σ = S := (pw_mul_self hσ hs0).1
  have hS2 : σ * P = S := (pw_mul_self hσ hs0).2
  have hSA : S ≤ A • σ := by
    rw [hS, pw]; nth_rw 2 [← fc_id hσh]; rw [fc_smul]
    refine fc_mono fun x hx => ?_
    have h0 := spec_nonneg (psd.1 hσ) hx
    rw [Real.rpow_add_of_nonneg h0 hs0 zero_le_one, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 (spec_le hσh hσa hx) hs0) h0
  have hSc : S ≤ (A * a) • 1 := by
    rw [mul_smul]; exact hSA.trans (smul_le_smul_of_nonneg_left hσa hA0)
  rw [← pw_two hR hs0, ← pw_two hσ hs0, hA2]
  have p1 := hconj_nn (sub_nonneg.2 h) hRh
  have p2 := hconj_nn (sub_nonneg.2 hPA) (psd.1 hκ).1
  have p3 := smul_nn hA0 (sub_nonneg.2 (sq_le hκ he))
  have p4 := sub_nonneg.2 (anti_le2 (pw_nn hσ (s + 1)) hSc (mul_nonneg hA0 ha) hκ he he0)
  have p5 := smul_nn he0 (sub_nonneg.2 hSA)
  have hRR : (σ + κ) * (σ + κ) ≤ (1 : ℝ) • 1 := (sq_le hR hR1).trans (by rw [one_smul]; exact hR1)
  have p6 := smul_nn (show 0 ≤ 1 - A - A * e by nlinarith) (sub_nonneg.2 hRR)
  have p7 := smul_nn (mul_nonneg hA0 he0) (sub_nonneg.2 (sq_le hR hR1))
  have p8 := smul_nn (show 0 ≤ 2 * (A * e) by positivity) (sub_nonneg.2 hR1)
  have p9 := smul_nn (mul_nonneg hA0 ha) (sub_nonneg.2 he)
  rw [← sub_nonneg]
  convert add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg p1 p2) p3) p4) p5) p6) p7) p8) p9 using 1
  have e1 : (σ + κ) * (P + (1 - A) • 1 - pw s (σ + κ)) * (σ + κ)
      = σ * P * σ + S * κ + κ * S + κ * P * κ + (1 - A) • ((σ + κ) * (σ + κ))
        - (σ + κ) * pw s (σ + κ) * (σ + κ) := by
    have k1 : S * κ = σ * P * κ := by rw [hS2]
    have k2 : κ * S = κ * P * σ := by rw [← hS1, mul_assoc]
    rw [k1, k2]; nc
  rw [e1]
  have : a = 1 - e := by linarith
  rw [this]; nc

/-- Lemma 3 of the paper. -/
theorem up (hσ : 0 ≤ σ) (hσa : σ ≤ a • 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hae : a + κ.trace.re = 1)
    {s : ℝ} (hs : 1 ≤ s) : pw s (σ + κ) ≤ pw s σ + (1 - a ^ s) • 1 := by
  have base : ∀ s : ℝ, 1 ≤ s → s < 3 → pw s (σ + κ) ≤ pw s σ + (1 - a ^ s) • 1 := by
    intro s h1 h3
    rcases h1.eq_or_lt with rfl | h1
    · rw [pw_one (add_nonneg hσ hκ), pw_one hσ, Real.rpow_one]
      have : 1 - a = κ.trace.re := by linarith
      rw [this]; exact add_le_add le_rfl (le_tr (psd.1 hκ))
    rcases lt_trichotomy s 2 with h | rfl | h
    · have := up_int hσ ha hκ hae 1 (s := s - 1) ⟨by linarith, by linarith⟩
        fun l hl => J1 hσ hσa ha hκ hl
      rwa [show ((1 : ℕ) : ℝ) + (s - 1) = s by push_cast; ring] at this
    · exact up_two hσ hσa ha hκ hae
    · have := up_int hσ ha hκ hae 2 (s := s - 2) ⟨by linarith, by linarith⟩
        fun l hl => J2 hσ hσa ha hκ hl
      rwa [show ((2 : ℕ) : ℝ) + (s - 2) = s by push_cast; ring] at this
  have all : ∀ (k : ℕ) (s : ℝ), 1 ≤ s → s < 3 + 2 * k → pw s (σ + κ) ≤ pw s σ + (1 - a ^ s) • 1 := by
    intro k
    induction k with
    | zero => intro s h1 h2; exact base s h1 (by simpa using h2)
    | succ k ih =>
      intro s h1 h2
      by_cases h3 : s < 3
      · exact base s h1 h3
      · have := up_step hσ hσa ha hκ hae (s := s - 2) (by linarith)
          (ih (s - 2) (by linarith) (by push_cast at h2; linarith))
        rwa [sub_add_cancel] at this
  obtain ⟨k, hk⟩ := exists_nat_gt s
  exact all k s hs (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)

end TSALLIS
