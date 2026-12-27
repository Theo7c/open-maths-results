import S56.XSpace
import S56.Omega

/-!
# Proposition 6.4: `E_n` is a bounded `n`-linear map on `X`

Each integrand of (5.3) is an element of `X`, with norm at most `ω(z) C^n ∏ ‖p_h‖`; so `D_{n,S}`
is a Bochner integral in `X`.
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b)

variable {n : ℕ} {S : Finset (Fin (n + 1))}

/-- The parameters `(θ, φ, r)`. -/
abbrev Par (n : ℕ) : Type := (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- The integrand of `D_{n,S}(v)` with different functions in the slots. -/
noncomputable def Fm (p : Fin n → ℝ → ℝ) (S : Finset (Fin (n + 1))) (z : Par n) (v : ℝ) : ℝ :=
  v ^ (S.card - 1) * (1 - v * Lam S z.1 z.2.2) ^ (Sᶜ.card - 1) *
    ∏ h, p h (tail (cutLen S z.1 z.2.1 z.2.2 v) h)

lemma tail_affine (z : Par n) (h : Fin n) (t : ℝ) :
    tail (cutLen S z.1 z.2.1 z.2.2 t) h = tail (cutLen S z.1 z.2.1 z.2.2 0) h +
      (tail (cutLen S z.1 z.2.1 z.2.2 1) h - tail (cutLen S z.1 z.2.1 z.2.2 0) h) * t := by
  unfold tail
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cutLen
  split_ifs <;> ring

/-- For good parameters the integrand is in `X`, with norm at most `2(n+1) ω K^n ∏‖x_h‖`. -/
lemma Good.exists_X {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) {z : Par n}
    (hg : Good S z.1 z.2.1 z.2.2) (hS : S.Nonempty) (hz : om δ S z ≠ ⊤) (x : Fin n → X) :
    ∃ y : X, EqOn (toFun δ y) (Fm (fun h => toFun δ (x h)) S z) (Icc 0 1) ∧
      ‖y‖ ≤ (om δ S z).toReal * (2 * (n + 1) * (KX h1 ^ n * ∏ h, ‖x h‖)) := by
  obtain ⟨hω1, hω⟩ := hg.om_bound h0 h1 hS hz
  set ω := (om δ S z).toReal
  have hω0 : 0 ≤ ω := zero_le_one.trans hω1
  have hK := KX_one h1
  have f3 : InX δ (fun v => ∏ h, toFun δ (x h) (tail (cutLen S z.1 z.2.1 z.2.2 v) h))
      (∏ h, KX h1 * ‖x h‖) ((Finset.univ : Finset (Fin n)).card * ω * ∏ h, KX h1 * ‖x h‖) := by
    refine InX.prod h1 Finset.univ fun h _ => ?_
    have h2 := (InX.toFun h1 (x h)).mono (d' := KX h1 * ‖x h‖)
      (le_mul_of_one_le_left (norm_nonneg _) hK)
    refine (h2.comp_affine h1 (tail (cutLen S z.1 z.2.1 z.2.2 0) h)
      (tail (cutLen S z.1 z.2.1 z.2.2 1) h - tail (cutLen S z.1 z.2.1 z.2.2 0) h)
      (fun t ht => ?_) (ω := ω) (fun t ht _ => ?_) hω0).congr fun t _ => ?_
    · rw [← tail_affine]; exact hg.tail_mem ht h
    · rw [← tail_affine]; exact hω h t ht
    · dsimp only; rw [← tail_affine]
  have f1 : InX δ (fun v : ℝ => ∏ _i ∈ Finset.range (S.card - 1), (0 + 1 * v))
      (∏ _i ∈ Finset.range (S.card - 1), 1)
      ((Finset.range (S.card - 1)).card * ω * ∏ _i ∈ Finset.range (S.card - 1), 1) :=
    InX.prod h1 _ fun i _ => (InX.affine h0 0 1 (fun t ht => by simpa using ht)).mono (by simpa)
  have f2 : InX δ (fun v : ℝ => ∏ _i ∈ Finset.range (Sᶜ.card - 1), (1 + -Lam S z.1 z.2.2 * v))
      (∏ _i ∈ Finset.range (Sᶜ.card - 1), 1)
      ((Finset.range (Sᶜ.card - 1)).card * ω * ∏ _i ∈ Finset.range (Sᶜ.card - 1), 1) := by
    refine InX.prod h1 _ fun i _ => (InX.affine h0 1 _ (fun t ht => ?_)).mono (by simpa)
    have := hg.one_sub ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have f := ((f1.mul h1 f2).mul h1 f3).congr (g := Fm (fun h => toFun δ (x h)) S z)
    (fun v _ => by
      simp only [Fm, Finset.prod_const, Finset.card_range]
      congr 3 <;> ring)
  obtain ⟨y, hy, hy'⟩ := f.exists_norm_le
  refine ⟨y, hy, hy'.trans ?_⟩
  simp only [Finset.prod_const_one, Finset.card_range, Finset.card_univ, Fintype.card_fin,
    mul_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const]
  have hσ : 0 ≤ KX h1 ^ n * ∏ h, ‖x h‖ := by positivity
  set σ := KX h1 ^ n * ∏ h, ‖x h‖
  have hk : ((S.card - 1 : ℕ) : ℝ) + ((Sᶜ.card - 1 : ℕ) : ℝ) ≤ n + 1 := by
    have h2 : S.card + Sᶜ.card = n + 1 := by simp [Finset.card_add_card_compl]
    have : (S.card - 1) + (Sᶜ.card - 1) ≤ n + 1 := by omega
    exact_mod_cast this
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine max_le ?_ ?_
  · calc σ = 1 * (1 * σ) := by ring
      _ ≤ ω * (2 * (n + 1) * σ) := by gcongr; linarith
  · calc _ = ω * ((n + (((S.card - 1 : ℕ) : ℝ) + ((Sᶜ.card - 1 : ℕ) : ℝ))) * σ) := by ring
      _ ≤ ω * (2 * (n + 1) * σ) := by gcongr; linarith

open Classical in
/-- The integrand as an element of `X`. -/
noncomputable def Psi (δ : ℝ) (S : Finset (Fin (n + 1))) (x : Fin n → X) (z : Par n) : X :=
  if h : ∃ y : X, EqOn (toFun δ y) (Fm (fun h => toFun δ (x h)) S z) (Icc 0 1) then h.choose else 0

lemma Ker.good_om (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) :
    ∀ᵐ z ∂zeta S, Good S z.1 z.2.1 z.2.2 ∧ om δ S z ≠ ⊤ := by
  filter_upwards [h.good hS hS', ae_lt_top (measurable_om δ S)
    ((h.lintegral_om (S := S) h0 h1).trans_lt ENNReal.ofReal_lt_top).ne] with z h2 h3
    using ⟨h2, h3.ne⟩

lemma Good.Psi_spec {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) {z : Par n}
    (hg : Good S z.1 z.2.1 z.2.2) (hS : S.Nonempty) (hz : om δ S z ≠ ⊤) (x : Fin n → X) :
    EqOn (toFun δ (Psi δ S x z)) (Fm (fun h => toFun δ (x h)) S z) (Icc 0 1) ∧
      ‖Psi δ S x z‖ ≤ (om δ S z).toReal * (2 * (n + 1) * (KX h1 ^ n * ∏ h, ‖x h‖)) := by
  obtain ⟨y, hy, hy'⟩ := hg.exists_X h0 h1 hS hz x
  have he : ∃ y : X, EqOn (toFun δ y) (Fm (fun h => toFun δ (x h)) S z) (Icc 0 1) := ⟨y, hy⟩
  have h2 : EqOn (toFun δ (Psi δ S x z)) (Fm (fun h => toFun δ (x h)) S z) (Icc 0 1) := by
    rw [Psi, dif_pos he]; exact he.choose_spec
  have h3 : Psi δ S x z = y := toFun_injective h1 (h2.trans hy.symm)
  exact ⟨h2, h3 ▸ hy'⟩

/-- `x ↦ C ∏ toFun (x_h)(τ_h)` as a multilinear map. -/
noncomputable def evM {δ : ℝ} (h1 : δ < 1 / 2) (τ : Fin n → ℝ) : MultilinearMap ℝ (fun _ : Fin n => X) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap fun h => (evL h1 (τ h)).toLinearMap

lemma Good.Fm_eq {δ : ℝ} (h1 : δ < 1 / 2) {z : Par n} (hg : Good S z.1 z.2.1 z.2.2)
    (x : Fin n → X) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Fm (fun h => toFun δ (x h)) S z v =
      v ^ (S.card - 1) * (1 - v * Lam S z.1 z.2.2) ^ (Sᶜ.card - 1) *
        evM h1 (tail (cutLen S z.1 z.2.1 z.2.2 v)) x := by
  simp only [Fm, evM, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    ContinuousLinearMap.coe_coe]
  congr 1
  exact Finset.prod_congr rfl fun h _ => (evL_apply h1 (hg.tail_mem hv h) _).symm

lemma Ker.integrable_Psi (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (x : Fin n → X) : Integrable (Psi δ S x) (zeta S) := by
  have hom : Integrable (fun z => (om δ S z).toReal) (zeta S) :=
    integrable_toReal_of_lintegral_ne_top (measurable_om δ S).aemeasurable
      ((h.lintegral_om h0 h1).trans_lt ENNReal.ofReal_lt_top).ne
  refine (hom.mul_const (2 * (n + 1) * (KX h1 ^ n * ∏ h, ‖x h‖))).mono' ?_
    ((h.good_om h0 h1 hS hS').mono fun z hz => (hz.1.Psi_spec h0 h1 hS hz.2 x).2)
  refine aemeasurable_X h1 fun t ht => ?_
  let q : Fin n → ℝ → ℝ := fun i t => toFun δ (x i) (projIcc 0 1 zero_le_one t)
  have hq : ∀ i, Continuous (q i) := fun i =>
    (toFun_continuousOn h1 (x i)).comp_continuous (by fun_prop) fun t => (projIcc 0 1 _ t).2
  have hm : Measurable fun z : Par n => Fm q S z t := by
    unfold Fm
    have h2 := (measurable_cutLen (S := S)).comp (measurable_prodMk_right (α := Par n) (y := t))
    have h3 := (measurable_Lam (S := S)).comp (measurable_prodMk_right (α := Par n) (y := t))
    refine Measurable.mul (Measurable.const_mul (Measurable.pow_const
      (measurable_const.sub (h3.const_mul t)) _) _) (Finset.measurable_prod _ fun i _ =>
        (hq i).measurable.comp ?_)
    unfold tail
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp h2
  refine hm.aemeasurable.congr ((h.good_om h0 h1 hS hS').mono fun z hz => ?_)
  dsimp only
  rw [(hz.1.Psi_spec h0 h1 hS hz.2 x).1 ht]
  simp only [Fm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [q]
  rw [projIcc_of_mem zero_le_one (hz.1.tail_mem ht i)]

/-- `D_{n,S}` as an element of `X`. -/
noncomputable def DX (δ : ℝ) (S : Finset (Fin (n + 1))) (x : Fin n → X) : X :=
  c ^ S.card • ∫ z, Psi δ S x z ∂zeta S

lemma c_le_one : c ≤ 1 := by
  unfold c
  rw [div_le_one Real.pi_pos]
  linarith [Real.sin_le_one (Real.pi / 5), Real.pi_gt_three]

lemma Ker.DX_norm (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (x : Fin n → X) :
    ‖DX δ S x‖ ≤ 4 * (n + 1) ^ 3 * AA ^ (n + 1) * KX h1 ^ n * ∏ h, ‖x h‖ := by
  have hK := KX_one h1
  have hA := AA_one
  have hfin := h.lintegral_om (n := n) (S := S) h0 h1
  have hom : Integrable (fun z => (om δ S z).toReal) (zeta S) :=
    integrable_toReal_of_lintegral_ne_top (measurable_om δ S).aemeasurable
      (hfin.trans_lt ENNReal.ofReal_lt_top).ne
  have hint : ∫ z, (om δ S z).toReal ∂zeta S ≤ 2 * (n + 1) ^ 2 * AA ^ (n + 1) := by
    rw [integral_toReal (measurable_om δ S).aemeasurable
      (ae_lt_top (measurable_om δ S) (hfin.trans_lt ENNReal.ofReal_lt_top).ne)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfin
  rw [DX, norm_smul, Real.norm_of_nonneg (pow_nonneg c_pos.le _)]
  calc _ ≤ 1 * ∫ z, (om δ S z).toReal * (2 * (n + 1) * (KX h1 ^ n * ∏ h, ‖x h‖)) ∂zeta S := by
        gcongr
        · exact pow_le_one₀ c_pos.le c_le_one
        · exact norm_integral_le_of_norm_le (hom.mul_const _)
            ((h.good_om h0 h1 hS hS').mono fun z hz => (hz.1.Psi_spec h0 h1 hS hz.2 x).2)
    _ ≤ 1 * (2 * (n + 1) ^ 2 * AA ^ (n + 1) * (2 * (n + 1) * (KX h1 ^ n * ∏ h, ‖x h‖))) := by
        rw [integral_mul_const]; gcongr
    _ = _ := by ring

lemma Ker.toFun_DX (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (x : X) :
    EqOn (toFun δ (DX δ S fun _ => x)) (Dens (toFun δ x) n S) (Icc 0 1) := by
  intro v hv
  rw [← evL_apply h1 hv, DX, map_smul, ← ContinuousLinearMap.integral_comp_comm _
    (h.integrable_Psi h0 h1 hS hS' _), Dens_eq, smul_eq_mul]
  congr 1
  refine integral_congr_ae ((h.good_om h0 h1 hS hS').mono fun z hz => ?_)
  dsimp only
  rw [evL_apply h1 hv, (hz.1.Psi_spec h0 h1 hS hz.2 _).1 hv]
  rfl

lemma Ker.DX_add (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) [DecidableEq (Fin n)] (x : Fin n → X) (i : Fin n) (u w : X) :
    DX δ S (Function.update x i (u + w)) =
      DX δ S (Function.update x i u) + DX δ S (Function.update x i w) := by
  rw [DX, DX, DX, ← smul_add, ← integral_add (h.integrable_Psi h0 h1 hS hS' _)
    (h.integrable_Psi h0 h1 hS hS' _)]
  congr 1
  refine integral_congr_ae ((h.good_om h0 h1 hS hS').mono fun z hz => ?_)
  refine toFun_injective h1 fun v hv => ?_
  dsimp only
  rw [toFun_add h1 _ _ hv]
  dsimp only
  rw [(hz.1.Psi_spec h0 h1 hS hz.2 _).1 hv, (hz.1.Psi_spec h0 h1 hS hz.2 _).1 hv,
    (hz.1.Psi_spec h0 h1 hS hz.2 _).1 hv, hz.1.Fm_eq h1 _ hv, hz.1.Fm_eq h1 _ hv,
    hz.1.Fm_eq h1 _ hv, MultilinearMap.map_update_add]
  ring

lemma toFun_smul {δ : ℝ} (h1 : δ < 1 / 2) (a : ℝ) (x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toFun δ (a • x) t = a * toFun δ x t := by
  rw [← evL_apply h1 ht, ← evL_apply h1 ht, map_smul, smul_eq_mul]

lemma Ker.DX_smul (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) [DecidableEq (Fin n)] (x : Fin n → X) (i : Fin n) (a : ℝ) (u : X) :
    DX δ S (Function.update x i (a • u)) = a • DX δ S (Function.update x i u) := by
  rw [DX, DX, smul_comm a (c ^ S.card), ← integral_smul a]
  congr 1
  refine integral_congr_ae ((h.good_om h0 h1 hS hS').mono fun z hz => ?_)
  refine toFun_injective h1 fun v hv => ?_
  dsimp only
  rw [toFun_smul h1 _ _ hv, (hz.1.Psi_spec h0 h1 hS hz.2 _).1 hv,
    (hz.1.Psi_spec h0 h1 hS hz.2 _).1 hv, hz.1.Fm_eq h1 _ hv, hz.1.Fm_eq h1 _ hv,
    MultilinearMap.map_update_smul, smul_eq_mul]
  ring

/-- The constant of Proposition 6.4. -/
noncomputable def CE {δ : ℝ} (h1 : δ < 1 / 2) (n : ℕ) : ℝ :=
  alpha / c * (2 ^ (n + 1) * (4 * (n + 1) ^ 3 * AA ^ (n + 1) * KX h1 ^ n))

/-- The proper nonempty subsets. -/
def psets (n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ

lemma mem_psets : S ∈ psets n ↔ S.Nonempty ∧ Sᶜ.Nonempty := by
  rw [psets, Finset.mem_filter, Finset.nonempty_iff_ne_empty (s := Sᶜ), Ne, Ne,
    Finset.compl_eq_empty_iff]
  simp

/-- **Proposition 6.4**: `E_n` as a bounded `n`-linear map on `X`. -/
theorem Ker.exists_EX (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (n : ℕ) :
    ∃ EX : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) X, ‖EX‖ ≤ CE h1 n ∧
      ∀ x : X, EqOn (toFun δ (EX fun _ => x)) (E n (toFun δ x)) (Icc 0 1) := by
  have hc := c_pos
  have ha := alpha_pos
  have hA := AA_one
  have hK := KX_one h1
  let M : MultilinearMap ℝ (fun _ : Fin n => X) X :=
    { toFun := fun x => -(alpha / c) • ∑ S ∈ psets n,
        ((-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹) • DX δ S x
      map_update_add' := by
        intro _ x i u w
        rw [← smul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        obtain ⟨hS, hS'⟩ := mem_psets.1 hS
        rw [h.DX_add h0 h1 hS hS', smul_add]
      map_update_smul' := by
        intro _ x i a u
        rw [smul_comm a, Finset.smul_sum (r := a)]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        obtain ⟨hS, hS'⟩ := mem_psets.1 hS
        rw [h.DX_smul h0 h1 hS hS', smul_comm a] }
  have hb : ∀ x, ‖M x‖ ≤ CE h1 n * ∏ i, ‖x i‖ := by
    intro x
    change ‖-(alpha / c) • ∑ S ∈ psets n, ((-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹) • DX δ S x‖ ≤ _
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ alpha / c * ∑ S ∈ psets n, (4 * (n + 1) ^ 3 * AA ^ (n + 1) * KX h1 ^ n *
          ∏ h, ‖x h‖) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)
          obtain ⟨hS, hS'⟩ := mem_psets.1 hS
          rw [norm_smul, ← one_mul (4 * _ * _ * _ * _)]
          refine mul_le_mul ?_ (h.DX_norm h0 h1 hS hS' x) (norm_nonneg _) zero_le_one
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, norm_pow,
            Real.norm_of_nonneg ha.le]
          refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
          unfold alpha; norm_num
      _ ≤ alpha / c * (2 ^ (n + 1) * (4 * (n + 1) ^ 3 * AA ^ (n + 1) * KX h1 ^ n *
          ∏ h, ‖x h‖)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((psets n).card : ℝ) ≤ 2 ^ (n + 1) := by
            have : (psets n).card ≤ 2 ^ (n + 1) := (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast this
          gcongr
      _ = _ := by unfold CE; ring
  refine ⟨M.mkContinuous (CE h1 n) hb, M.mkContinuous_norm_le (by unfold CE; positivity) hb,
    fun x v hv => ?_⟩
  change toFun δ (-(alpha / c) • ∑ S ∈ psets n,
    ((-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹) • DX δ S fun _ => x) v = _
  rw [toFun_smul h1 _ _ hv, ← evL_apply h1 hv, map_sum, E]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hS, hS'⟩ := mem_psets.1 hS
  rw [map_smul, evL_apply h1 hv, h.toFun_DX h0 h1 hS hS' x hv, smul_eq_mul]

end AIM397.S56
