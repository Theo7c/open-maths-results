import TSALLIS.Upper
import TSALLIS.Scalar

/-! The block inequality: `(w^r)_jj ≤ a (1 - a^r + b^r)`, `r = s + 1`. -/

open Matrix Set
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma fc_comp (f g : ℝ → ℝ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    cfc f (cfc g X) = cfc (fun x => f (g x)) X :=
  (cfc_comp f g X hX.isSelfAdjoint
    (((Matrix.finite_real_spectrum (A := X)).image g).continuousOn f) (cont g X)).symm

lemma pw_smul {X : Matrix n n ℂ} (hX : 0 ≤ X) {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    pw p (c • X) = c ^ p • pw p X := by
  have hh := (psd.1 hX).1
  nth_rw 1 [← fc_id hh]
  rw [fc_smul, pw, fc_comp _ _ hh, pw, fc_smul]
  exact fc_congr fun x hx => Real.mul_rpow hc (spec_nonneg (psd.1 hX) hx)

/-- Undo the scaling by `z`. -/
lemma descale {W β : Matrix n n ℂ} (hW : 0 ≤ W) (hβ : 0 ≤ β) {z e s : ℝ} (hz : 0 < z) (hs : 0 ≤ s)
    {k : ℝ → ℝ} (h : pw (s + 1) (z⁻¹ • W) - (e / z) • cfc k (z⁻¹ • W)
      ≤ pw (s + 1) (z⁻¹ • W + z⁻¹ • β)) :
    cfc (fun x => x ^ (s + 1) - e * (z ^ s * k (x / z))) W ≤ pw (s + 1) (W + β) := by
  have hh := (psd.1 hW).1
  have hz' : 0 ≤ z⁻¹ := (inv_pos.2 hz).le
  rw [← smul_add, pw_smul hW hz', pw_smul (add_nonneg hW hβ) hz'] at h
  have e1 : z⁻¹ • W = cfc (fun x : ℝ => z⁻¹ * x) W := by rw [← fc_smul, fc_id hh]
  rw [e1, fc_comp _ _ hh] at h
  have hzp : 0 < z ^ (s + 1) := Real.rpow_pos_of_pos hz _
  have h2 := smul_le_smul_of_nonneg_left h hzp.le
  have e2 : z ^ (s + 1) * z⁻¹ ^ (s + 1) = 1 := by
    rw [Real.inv_rpow hz.le, mul_inv_cancel₀ hzp.ne']
  rw [smul_sub, smul_smul, smul_smul, smul_smul, e2, one_smul, one_smul] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [pw, fc_smul, fc_sub]
  refine fc_congr fun x _ => ?_
  rw [pow_succ' hz.le hs, div_eq_inv_mul x z]
  field_simp

/-- (V) from a spectral lower bound for `b^r`. -/
lemma V_of {W b : Matrix n n ℂ} (hW : 0 ≤ W) {a s : ℝ} (ha : 0 ≤ a) {φ : ℝ → ℝ}
    (h : cfc φ W ≤ pw (s + 1) b)
    (hx : ∀ x ∈ spectrum ℝ W, (1 - a ^ s) * x + x ^ (s + 1) ≤ a * ((1 - a ^ (s + 1)) + φ x)) :
    (1 - a ^ s) • W + pw (s + 1) W ≤ a • ((1 - a ^ (s + 1)) • 1 + pw (s + 1) b) := by
  have hh := (psd.1 hW).1
  refine le_trans ?_ (smul_le_smul_of_nonneg_left (add_le_add_right h _) ha)
  have e1 : (1 - a ^ s) • W = cfc (fun x : ℝ => (1 - a ^ s) * x) W := by rw [← fc_smul, fc_id hh]
  rw [e1, pw, fc_add, ← fc_const _ hh, fc_add, fc_smul]
  exact fc_mono hx

/-- The recursion run from `[0,2)` up to `r`. -/
lemma chain {W β : Matrix n n ℂ} {θ r : ℝ} (hW : 0 ≤ W) (hW1 : W ≤ (1 : ℝ) • 1) (hβ : 0 ≤ β)
    (hθ : β ≤ θ • 1) (hθ0 : 0 ≤ θ)
    (H : ∀ C : ℝ, 0 ≤ C → C ≤ (r - 1) / 2 → C * θ ^ 2 < 2 ∧
      ∀ y ∈ spectrum ℝ W, y ≠ 1 → ∀ k P : ℝ, 0 ≤ k → k ≤ C → 0 ≤ P → P ≤ 1 →
        y ^ 2 * k + (1 - P + θ * y * k) ^ 2 / (2 - C * θ ^ 2) ≤ C + 1) (hr : 0 ≤ r) :
    ∃ k : ℝ → ℝ, (∀ y ∈ spectrum ℝ W, 0 ≤ k y ∧ k y ≤ (r + 1) / 2 ∧ (y = 1 → k y = 0)) ∧
      pw r W - θ • cfc k W ≤ pw r (W + β) := by
  have hWh := (psd.1 hW).1
  have base : ∀ p : ℝ, 0 ≤ p → p < 2 → ∃ k : ℝ → ℝ,
      (∀ y ∈ spectrum ℝ W, 0 ≤ k y ∧ k y ≤ (p + 1) / 2 ∧ (y = 1 → k y = 0)) ∧
      pw p W - θ • cfc k W ≤ pw p (W + β) := by
    intro p h0 h2
    rcases le_or_gt p 1 with h1 | h1
    · refine ⟨fun _ => 0, fun y _ => ⟨le_rfl, by linarith, fun _ => rfl⟩, ?_⟩
      rw [fc_const 0 hWh, zero_smul, smul_zero, sub_zero]
      exact pw_mono hW (le_add_nn hβ) ⟨h0, h1⟩
    · refine ⟨fun x => 1 - x ^ (p - 1), fun y hy => ⟨?_, ?_, ?_⟩,
        low_base hW hW1 hβ hθ hθ0 ⟨h1, h2⟩⟩
      · have := Real.rpow_le_one (spec_nonneg (psd.1 hW) hy) (spec_le hWh hW1 hy)
          (show 0 ≤ p - 1 by linarith)
        linarith
      · have := Real.rpow_nonneg (spec_nonneg (psd.1 hW) hy) (p - 1)
        linarith
      · rintro rfl; simp
  have all : ∀ (N : ℕ) (p : ℝ), 0 ≤ p → p < 2 + 2 * N → p ≤ r → ∃ k : ℝ → ℝ,
      (∀ y ∈ spectrum ℝ W, 0 ≤ k y ∧ k y ≤ (p + 1) / 2 ∧ (y = 1 → k y = 0)) ∧
      pw p W - θ • cfc k W ≤ pw p (W + β) := by
    intro N
    induction N with
    | zero => intro p h0 h2 _; exact base p h0 (by simpa using h2)
    | succ N ih =>
      intro p h0 h2 hpr
      by_cases h3 : p < 2
      · exact base p h0 h3
      push Not at h3
      obtain ⟨k, hk, hl⟩ := ih (p - 2) (by linarith) (by push_cast at h2; linarith) (by linarith)
      have hC0 : 0 ≤ (p - 2 + 1) / 2 := by linarith
      obtain ⟨H1, H2⟩ := H ((p - 2 + 1) / 2) hC0 (by linarith)
      have := low_step hW hβ hθ hθ0 (by linarith : 0 ≤ p - 2) hC0 H1 (fun x hx => (hk x hx).2.1) hl
      rw [sub_add_cancel] at this
      refine ⟨_, fun y hy => ⟨?_, ?_, ?_⟩, this⟩
      · have := (hk y hy).1
        have : 0 < 2 - (p - 2 + 1) / 2 * θ ^ 2 := by linarith
        positivity
      · by_cases hy1 : y = 1
        · have h4 := (hk y hy).2.2 hy1
          rw [hy1] at h4 ⊢
          simp only [h4, Real.one_rpow]; norm_num; linarith
        · have hy0 := spec_nonneg (psd.1 hW) hy
          have := H2 y hy hy1 (k y) (y ^ (p - 2 + 1)) (hk y hy).1 (hk y hy).2.1
            (Real.rpow_nonneg hy0 _)
            (Real.rpow_le_one hy0 (spec_le hWh hW1 hy) (by linarith))
          linarith
      · intro hy1
        have h4 := (hk y hy).2.2 hy1
        rw [hy1] at h4 ⊢
        simp only [h4, Real.one_rpow]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt r
  exact all N r hr (by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith) le_rfl

lemma top_eig [Nonempty n] {W : Matrix n n ℂ} (hW : 0 ≤ W) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ x ∈ spectrum ℝ W, x ≤ ω ∧ (x = ω ∨ x ≤ W.trace.re - ω) := by
  have hh := (psd.1 hW).1
  obtain ⟨i, hi⟩ := Finite.exists_max hh.eigenvalues
  refine ⟨hh.eigenvalues i, (psd.1 hW).eigenvalues_nonneg i, fun x hx => ?_⟩
  rw [hh.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  refine ⟨hi j, ?_⟩
  by_cases h : j = i
  · left; rw [h]
  · right
    rw [tr_eig hh]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, i})
      (f := hh.eigenvalues) fun k _ _ => (psd.1 hW).eigenvalues_nonneg k
    rw [Finset.sum_pair h] at this; linarith

/-- Inequality (V) of the paper, all `r = s + 1 ≥ 2`. -/
theorem V {W β : Matrix n n ℂ} (hW : 0 ≤ W) (hβ : 0 ≤ β) {a e s : ℝ} (haW : a = W.trace.re)
    (heβ : e = β.trace.re) (hae : a + e = 1) (ha : 0 < a) (hs : 1 ≤ s) :
    (1 - a ^ s) • W + pw (s + 1) W ≤ a • ((1 - a ^ (s + 1)) • 1 + pw (s + 1) (W + β)) := by
  have hWh := (psd.1 hW).1
  have hb := add_nonneg hW hβ
  have hbh := (psd.1 hb).1
  have he0 : 0 ≤ e := heβ ▸ tr_nn hβ
  have hWa : W ≤ a • 1 := haW ▸ le_tr (psd.1 hW)
  have hβe : β ≤ e • 1 := heβ ▸ le_tr (psd.1 hβ)
  have hs0 : 0 ≤ s := by linarith
  have hA0 : 0 < a ^ s := Real.rpow_pos_of_pos ha s
  have hxa : ∀ x ∈ spectrum ℝ W, 0 ≤ x ∧ x ≤ a := fun x hx =>
    ⟨spec_nonneg (psd.1 hW) hx, spec_le hWh hWa hx⟩
  have hXa : ∀ x ∈ spectrum ℝ W, x ^ (s + 1) ≤ a ^ s * a := fun x hx => by
    rw [← pow_succ' ha.le hs0]
    exact Real.rpow_le_rpow (hxa x hx).1 (hxa x hx).2 (by linarith)
  -- scaled matrices
  have scW : ∀ {z : ℝ}, 0 < z → W ≤ z • 1 → z⁻¹ • W ≤ (1 : ℝ) • 1 := fun {z} hz h => by
    have := smul_le_smul_of_nonneg_left h (inv_pos.2 hz).le
    rwa [smul_smul, inv_mul_cancel₀ hz.ne'] at this
  have scβ : ∀ {z : ℝ}, 0 < z → z⁻¹ • β ≤ (e / z) • 1 := fun {z} hz => by
    have := smul_le_smul_of_nonneg_left hβe (inv_pos.2 hz).le
    rwa [smul_smul, ← div_eq_inv_mul] at this
  have scs : ∀ {z : ℝ}, 0 < z → ∀ {y : ℝ}, y ∈ spectrum ℝ (z⁻¹ • W) →
      ∃ x ∈ spectrum ℝ W, y = x / z := fun {z} hz {y} hy => by
    have e1 : z⁻¹ • W = cfc (fun x : ℝ => z⁻¹ * x) W := by rw [← fc_smul, fc_id hWh]
    rw [e1, cfc_map_spectrum (fun x : ℝ => z⁻¹ * x) W hWh.isSelfAdjoint (cont _ W)] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by simp only; rw [div_eq_inv_mul]⟩
  have scs' : ∀ {z : ℝ}, 0 < z → ∀ {x : ℝ}, x ∈ spectrum ℝ W →
      x / z ∈ spectrum ℝ (z⁻¹ • W) := fun {z} hz {x} hx => by
    have e1 : z⁻¹ • W = cfc (fun x : ℝ => z⁻¹ * x) W := by rw [← fc_smul, fc_id hWh]
    rw [e1, cfc_map_spectrum (fun x : ℝ => z⁻¹ * x) W hWh.isSelfAdjoint (cont _ W)]
    exact ⟨x, hx, by simp only; rw [div_eq_inv_mul]⟩
  have nz : ∀ {z : ℝ}, 0 < z → 0 ≤ z⁻¹ • W ∧ 0 ≤ z⁻¹ • β := fun {z} hz =>
    ⟨smul_nn (inv_pos.2 hz).le hW, smul_nn (inv_pos.2 hz).le hβ⟩
  -- 2 ≤ r ≤ 3
  rcases le_or_gt s 2 with hs2 | hs2
  · obtain ⟨n1, n2⟩ := nz ha
    have l0 : pw (s - 1) (a⁻¹ • W) - (e / a) • cfc (fun _ : ℝ => (0 : ℝ)) (a⁻¹ • W)
        ≤ pw (s - 1) (a⁻¹ • W + a⁻¹ • β) := by
      rw [fc_const 0 (psd.1 n1).1, zero_smul, smul_zero, sub_zero]
      exact pw_mono n1 (le_add_nn n2) ⟨by linarith, by linarith⟩
    have l1 := low_step (C := 0) n1 n2 (scβ ha) (by positivity) (by linarith) le_rfl (by norm_num)
      (fun _ _ => le_rfl) l0
    rw [show s - 1 + 2 = s + 1 by ring, show s - 1 + 1 = s by ring] at l1
    refine V_of hW ha.le (descale hW hβ ha hs0 l1) fun x hx => ?_
    obtain ⟨x0, x1⟩ := hxa x hx
    refine sc_red ha he0 hae hs le_rfl (by linarith) ?_
    set y := x / a with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := (div_le_one ha).2 x1
    have hX : x ^ (s + 1) = y ^ (s + 1) * (a ^ s * a) := by
      rw [← pow_succ' ha.le hs0, ← Real.mul_rpow hy0 ha.le, hy, div_mul_cancel₀ _ ha.ne']
    have p0 := Real.rpow_nonneg hy0 s
    have p1 := Real.rpow_le_one hy0 hy1 hs0
    have p2 : y ^ (s + 1) ≤ y ^ s := by rw [pow_succ' hy0 hs0]; nlinarith
    rw [hX]
    have : 1 / 2 * (1 - y ^ s) ^ 2 ≤ 1 - y ^ (s + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ a * a ^ s by positivity)
    norm_num
    nlinarith
  -- r a^r ≤ 1
  rcases le_or_gt ((s + 1) * a ^ (s + 1)) 1 with hra | hra
  · have t1 : cfc (fun x => a ^ s * a + (s + 1) * a ^ s * (x - a)) W ≤ pw (s + 1) (W + β) := by
      have t2 : cfc (fun x => a ^ s * a + (s + 1) * a ^ s * (x - a)) (W + β) ≤ pw (s + 1) (W + β) :=
        fc_mono fun x hx => tangent ha (spec_nonneg (psd.1 hb) hx) hs0
      refine le_trans ?_ t2
      have e1 : ∀ {X : Matrix n n ℂ}, X.IsHermitian →
          cfc (fun x => a ^ s * a + (s + 1) * a ^ s * (x - a)) X
            = (a ^ s * a - (s + 1) * a ^ s * a) • 1 + ((s + 1) * a ^ s) • X := fun {X} hX => by
        conv_rhs => rw [← fc_const _ hX]
        conv_rhs => enter [2, 2]; rw [← fc_id hX]
        rw [fc_smul, fc_add]
        exact fc_congr fun x _ => by ring
      rw [e1 hWh, e1 hbh]
      exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (le_add_nn hβ) (by positivity))
    refine V_of hW ha.le t1 fun x hx => ?_
    obtain ⟨x0, x1⟩ := hxa x hx
    rw [pow_succ' ha.le hs0] at hra ⊢
    rw [pow_succ' x0 hs0]
    have h1 : x ^ s ≤ a ^ s := Real.rpow_le_rpow x0 x1 hs0
    have h2 := mul_le_mul_of_nonneg_right h1 x0
    have h3 := mul_le_mul_of_nonneg_right hra (sub_nonneg.2 x1)
    nlinarith
  -- r > 3
  rcases isEmpty_or_nonempty n with hn | hn
  · have : a = 0 := by rw [haW]; simp [trace]
    linarith
  obtain ⟨ω, hω0, hω⟩ := top_eig hW
  rw [← haW] at hω
  have hWω : W ≤ ω • 1 := le_of_spec hWh fun x hx => (hω x hx).1
  rcases le_or_gt (2 / 3 * a) ω with ht | ht
  · -- Case 1
    have hωp : 0 < ω := by linarith
    obtain ⟨n1, n2⟩ := nz hωp
    have hθ : e / ω ≤ 3 / 2 * (e / a) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hωp ha]; nlinarith
    have hθ0 : 0 ≤ e / ω := by positivity
    have K1 := key1 ha he0 hae (show 3 ≤ s + 1 by linarith) hra hθ0 hθ
    have hωa : ω ≤ a := by
      obtain ⟨i, hi⟩ := Finite.exists_max hWh.eigenvalues
      by_contra hc
      push Not at hc
      -- every eigenvalue is then at most `a - ω < 0` or equal to `ω`; `ω ≤ a` follows from the spectrum
      have hx := hWh.eigenvalues_mem_spectrum_real i
      have h1 := hxa _ hx
      rcases (hω _ hx).2 with h2 | h2 <;> linarith
    obtain ⟨k, hk, hl⟩ := chain (r := s + 1) n1 (scW hωp hWω) n2 (scβ hωp) hθ0
      (fun C hC hC1 => by
        have K : ((s + 1 - 1) / 2) ^ 2 * (e / ω) ^ 2 + (s + 1 - 1) / 2 * (e / ω + (e / ω) ^ 2)
            ≤ 1 + 3 / 2 * ((s + 1 - 1) / 2) := by nlinarith
        refine ⟨(step1 (y := 0) (k := 0) (P := 0) hC hC1 hθ0 K le_rfl (by norm_num) le_rfl hC
          le_rfl zero_le_one).1, fun y hy hy1 k P hk hkC hP hP1 => ?_⟩
        obtain ⟨x, hx, rfl⟩ := scs hωp hy
        have h1 : x ≤ a - ω := (hω x hx).2.resolve_left fun h => hy1 (by rw [h, div_self hωp.ne'])
        exact (step1 hC hC1 hθ0 K (div_nonneg (hxa x hx).1 hωp.le)
          (by rw [div_le_iff₀ hωp]; linarith) hk hkC hP hP1).2) (by linarith)
    refine V_of hW ha.le (descale hW hβ hωp hs0 hl) fun x hx => ?_
    obtain ⟨x0, x1⟩ := hxa x hx
    obtain ⟨k0, k1, k2⟩ := hk _ (scs' hωp hx)
    rcases (hω x hx).2 with h | h
    · rw [k2 (by rw [h, div_self hωp.ne'])]
      refine sc_red ha he0 hae hs le_rfl (by linarith) ?_
      have := hXa x hx; norm_num; linarith
    · refine sc_red (u := 1 / 3) ha he0 hae hs (by norm_num) (by linarith) ?_
      have hz : ω ^ s ≤ a ^ s := Real.rpow_le_rpow hω0 hωa hs0
      have hK : ω ^ s * k (x / ω) ≤ a ^ s * ((s + 1 + 1) / 2) :=
        mul_le_mul hz k1 k0 hA0.le
      have hX : x ^ (s + 1) ≤ 1 / 3 * (a ^ s * a) := by
        have h1 : x ^ s ≤ a ^ s := Real.rpow_le_rpow x0 x1 hs0
        rw [pow_succ' x0 hs0]
        have := mul_le_mul h1 (show x ≤ 1 / 3 * a by linarith) x0 hA0.le
        linarith
      have h3 := mul_le_mul_of_nonneg_left hK ha.le
      have h4 : 0 ≤ (s - 2) * (a ^ s * a) := mul_nonneg (by linarith) (by positivity)
      nlinarith
  · -- Case 2
    have hx2 : ∀ x ∈ spectrum ℝ W, x ≤ 2 / 3 * a := fun x hx => ((hω x hx).1).trans ht.le
    set q := (2 / 3 : ℝ) ^ (s + 1) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hXq : ∀ x ∈ spectrum ℝ W, x ^ (s + 1) ≤ q * (a ^ s * a) := fun x hx => by
      rw [← pow_succ' ha.le hs0]
      exact pow_le_of ha.le (hxa x hx).1 (by norm_num) (hx2 x hx) (by linarith)
    rcases le_or_gt (3 * q) (e * (s + 3)) with h2 | h2
    · refine V_of (φ := fun _ => 0) hW ha.le ?_ fun x hx =>
        sc_2a ha he0 hae hs (hx2 x hx) (hXq x hx) (by linarith)
      rw [fc_const 0 hWh, zero_smul]; exact pw_nn hb _
    · obtain ⟨-, m1, m2⟩ := small2 he0 hae hs2.le h2
      have hz : 0 < 2 / 3 * a := by positivity
      obtain ⟨n1, n2⟩ := nz hz
      have hθe : e / (2 / 3 * a) = 3 / 2 * (e / a) := by field_simp
      have hθ0 : 0 ≤ e / (2 / 3 * a) := by positivity
      have hWz : W ≤ (2 / 3 * a) • 1 := le_of_spec hWh hx2
      have m1' : e / (2 / 3 * a) ≤ 12 / 37 := by rw [hθe]; exact m1
      have m2' : (s + 1 - 1) / 2 * (e / (2 / 3 * a)) ≤ 12 / 37 := by
        rw [hθe, add_sub_cancel_right]; exact m2
      obtain ⟨k, hk, hl⟩ := chain (r := s + 1) n1 (scW hz hWz) n2 (scβ hz) hθ0
        (fun C hC hC1 => ⟨(step2 (y := 0) (k := 0) (P := 0) hC hC1 hθ0 m1' m2' le_rfl zero_le_one
            le_rfl hC le_rfl zero_le_one).1, fun y hy _ k P hk hkC hP hP1 =>
          (step2 hC hC1 hθ0 m1' m2' (spec_nonneg (psd.1 n1) hy)
            (spec_le (psd.1 n1).1 (scW hz hWz) hy) hk hkC hP hP1).2⟩) (by linarith)
      refine V_of hW ha.le (descale hW hβ hz hs0 hl) fun x hx => ?_
      obtain ⟨k0, k1, -⟩ := hk _ (scs' hz hx)
      refine sc_red (u := 2 / 3) ha he0 hae hs (by norm_num) (hx2 x hx) ?_
      have hzs : (2 / 3 * a) ^ s = 3 / 2 * q * a ^ s := by
        rw [Real.mul_rpow (by norm_num) ha.le, hq, pow_succ' (by norm_num) hs0]; ring
      rw [hzs]
      have hK := mul_le_mul_of_nonneg_left k1 (show 0 ≤ a * (3 / 2 * q * a ^ s) by positivity)
      have hX := hXq x hx
      have q1 : q ≤ 8 / 27 := by
        have := two_thirds (show 3 ≤ s + 1 by linarith)
        nlinarith
      have q2 : q * (3 / 4 * (s + 2) + 1) ≤ s / 3 + 1 := by nlinarith
      have q3 := mul_le_mul_of_nonneg_right q2 (show 0 ≤ a ^ s * a by positivity)
      nlinarith

/-- `G (GᴴG + ...)`: the block inequality for every `s > 0`... stated for `s = r - 1 > 0`. -/
theorem block (G : Matrix m n ℂ) {κ : Matrix n n ℂ} {β : Matrix m m ℂ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    {a s : ℝ} (ha : a = (G * Gᴴ).trace.re) (h1 : a + κ.trace.re = 1) (h2 : a + β.trace.re = 1)
    (hs : 0 < s) :
    G * pw s (Gᴴ * G + κ) * Gᴴ ≤ a • ((1 - a ^ (s + 1)) • 1 + pw (s + 1) (G * Gᴴ + β)) := by
  have hW : 0 ≤ G * Gᴴ := psd.2 (posSemidef_self_mul_conjTranspose G)
  have hσ : 0 ≤ Gᴴ * G := psd.2 (posSemidef_conjTranspose_mul_self G)
  have hWh := (psd.1 hW).1
  have hσh := (psd.1 hσ).1
  have htr : (Gᴴ * G).trace.re = a := by rw [ha, trace_mul_comm]
  have ha0 : 0 ≤ a := ha ▸ tr_nn hW
  have hσa : Gᴴ * G ≤ a • 1 := htr ▸ le_tr (psd.1 hσ)
  have hWa : G * Gᴴ ≤ a • 1 := ha ▸ le_tr (psd.1 hW)
  have he : κ ≤ κ.trace.re • 1 := le_tr (psd.1 hκ)
  have hβe : β ≤ β.trace.re • 1 := le_tr (psd.1 hβ)
  have hee : κ.trace.re = β.trace.re := by linarith
  have he0 := tr_nn hβ
  rcases ha0.eq_or_lt with h0 | h0
  · have hG : G * Gᴴ = 0 := le_antisymm (by simpa [← h0] using hWa) hW
    have hG0 : G = 0 := by simpa using hG
    rw [← h0, zero_smul, hG0]; simp
  rcases le_or_gt s 1 with hs1 | hs1
  · -- `r ≤ 2`
    rw [hee] at he
    set e := β.trace.re with hedef
    have hσe : 0 ≤ Gᴴ * G + e • 1 := add_nonneg hσ (smul_nn he0 (psd.2 .one))
    have hWe : 0 ≤ G * Gᴴ + e • 1 := add_nonneg hW (smul_nn he0 (psd.2 .one))
    have u1 := conj_mono (pw_mono (add_nonneg hσ hκ) (add_le_add_right he (Gᴴ * G)) ⟨hs.le, hs1⟩) G
    have u2 : G * pw s (Gᴴ * G + e • 1) = pw s (G * Gᴴ + e • 1) * G :=
      intertwine _ (psd.1 hσe).1 (psd.1 hWe).1 G (by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; simp)
    rw [u2, Matrix.mul_assoc (pw s _)] at u1
    refine u1.trans ?_
    have u3 : pw s (G * Gᴴ + e • 1) * (G * Gᴴ) = cfc (fun x : ℝ => x * (x + e) ^ s) (G * Gᴴ) := by
      have : G * Gᴴ + e • 1 = cfc (fun x : ℝ => x + e) (G * Gᴴ) := by
        rw [← fc_add, fc_id hWh, fc_const e hWh]
      rw [this, pw, fc_comp _ _ hWh]
      nth_rw 2 [← fc_id hWh]
      rw [fc_mul]; exact fc_congr fun x _ => mul_comm _ _
    rw [u3]
    -- lower bound for `b^r`
    have n1 : 0 ≤ a⁻¹ • (G * Gᴴ) := smul_nn (inv_pos.2 h0).le hW
    have n2 : 0 ≤ a⁻¹ • β := smul_nn (inv_pos.2 h0).le hβ
    have n3 : a⁻¹ • (G * Gᴴ) ≤ (1 : ℝ) • 1 := by
      have := smul_le_smul_of_nonneg_left hWa (inv_pos.2 h0).le
      rwa [smul_smul, inv_mul_cancel₀ h0.ne'] at this
    have n4 : a⁻¹ • β ≤ (e / a) • 1 := by
      have := smul_le_smul_of_nonneg_left hβe (inv_pos.2 h0).le
      rwa [smul_smul, ← div_eq_inv_mul] at this
    have n5 : 0 ≤ e / a := by positivity
    have l1 : pw (s + 1) (a⁻¹ • (G * Gᴴ)) - (e / a) • cfc (fun x : ℝ => 1 - x ^ s) (a⁻¹ • (G * Gᴴ))
        ≤ pw (s + 1) (a⁻¹ • (G * Gᴴ) + a⁻¹ • β) := by
      rcases hs1.eq_or_lt with h | h
      · have l0 : pw 0 (a⁻¹ • (G * Gᴴ)) - (e / a) • cfc (fun _ : ℝ => (0 : ℝ)) (a⁻¹ • (G * Gᴴ))
            ≤ pw 0 (a⁻¹ • (G * Gᴴ) + a⁻¹ • β) := by
          rw [fc_const 0 (psd.1 n1).1, zero_smul, smul_zero, sub_zero]
          exact pw_mono n1 (le_add_nn n2) ⟨le_rfl, zero_le_one⟩
        have l1 := low_step (C := 0) n1 n2 n4 n5 le_rfl le_rfl (by norm_num) (fun _ _ => le_rfl) l0
        rw [h, show (1 : ℝ) + 1 = 0 + 2 by norm_num]
        refine le_trans (sub_le_sub_left (smul_le_smul_of_nonneg_left ?_ n5) _) l1
        refine fc_mono fun x hx => ?_
        have x0 := spec_nonneg (psd.1 n1) hx
        have x1 := spec_le (psd.1 n1).1 n3 hx
        rw [zero_add, Real.rpow_one]; norm_num; nlinarith
      · have := low_base n1 n3 n2 n4 n5 (p := s + 1) ⟨by linarith, by linarith⟩
        rwa [add_sub_cancel_right] at this
    have l2 := descale hW hβ h0 hs.le l1
    refine le_trans ?_ (smul_le_smul_of_nonneg_left (add_le_add_right l2 _) ha0)
    rw [← fc_const _ hWh, fc_add, fc_smul]
    refine fc_mono fun x hx => ?_
    have x0 := spec_nonneg (psd.1 hW) hx
    have := sc_small h0 he0 h2 hs hs1 x0 (spec_le hWh hWa hx)
    convert this using 4
    rw [Real.div_rpow x0 h0.le]
    have := Real.rpow_pos_of_pos h0 s
    field_simp
  · -- `r ≥ 2`
    have u1 := conj_mono (up hσ hσa ha0 hκ h1 hs1.le) G
    refine u1.trans (le_trans (le_of_eq ?_) (V hW hβ ha rfl h2 h0 hs1.le))
    have u2 : G * pw s (Gᴴ * G) = pw s (G * Gᴴ) * G :=
      intertwine _ hσh hWh G (Matrix.mul_assoc _ _ _).symm
    rw [Matrix.mul_add, Matrix.add_mul, u2, Matrix.mul_assoc, (pw_mul_self hW hs.le).1, add_comm]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

end TSALLIS
