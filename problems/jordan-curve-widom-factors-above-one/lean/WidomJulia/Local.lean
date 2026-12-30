import WidomJulia.Cardioid

/-! Local facts on holomorphic functions: branching at a critical point, and holomorphic inverses of
injective functions. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

/-- Near a critical point of a nonconstant holomorphic function, every nearby value other than the
critical value is taken at least twice. -/
lemma two_preimages {f : ℂ → ℂ} {z0 : ℂ} (hf : AnalyticAt ℂ f z0) (hd : deriv f z0 = 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 z0, f z = f z0) {N : Set ℂ} (hN : N ∈ 𝓝 z0) :
    ∀ᶠ w in 𝓝 (f z0), w ≠ f z0 → ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ f a = w ∧ f b = w := by
  have hs : AnalyticAt ℂ (fun z => f z - f z0) z0 := hf.sub analyticAt_const
  obtain ⟨n, g, hg, hg0, hfg⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.2 (by
    intro h; exact hnc (h.mono fun z hz => sub_eq_zero.1 hz))
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp only [sub_self, pow_zero, one_smul] at this
    exact hg0 this.symm
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : HasDerivAt (fun z => (z - z0) ^ 1 • g z) (g z0) z0 := by
      have := (((hasDerivAt_id z0).sub_const z0)).mul hg.differentiableAt.hasDerivAt
      convert! this using 1
      · funext z; simp
      · simp
    have h2 : HasDerivAt (fun z => f z - f z0) (g z0) z0 := h1.congr_of_eventuallyEq hfg
    have h3 := (h2.add_const (f z0)).deriv
    simp only [sub_add_cancel] at h3
    exact hg0 (h3.symm.trans hd)
  -- a root of `g` on a small disc
  have hev : ∀ᶠ z in 𝓝 z0, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ f z - f z0 = (z - z0) ^ n • g z ∧ z ∈ N :=
    hg.eventually_analyticAt.and ((hg.continuousAt.eventually_ne hg0).and (hfg.and hN))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨L, hL, hLg⟩ := exists_log hr (f := g)
    (fun z hz => (hball z hz).1.differentiableAt.differentiableWithinAt)
    fun z hz => (hball z hz).2.1
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hz0 : z0 ∈ ball z0 r := mem_ball_self hr
  let q : ℂ → ℂ := fun z => (z - z0) * Complex.exp (L z / n)
  have hqd : DifferentiableOn ℂ q (ball z0 r) :=
    ((differentiable_id.sub_const z0).differentiableOn).mul ((hL.div_const _).cexp)
  have hqf : ∀ z ∈ ball z0 r, f z = f z0 + q z ^ n := fun z hz => by
    simp only [q]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, hLg z hz, ← smul_eq_mul,
      ← (hball z hz).2.2.1]
    ring
  have hqs : HasStrictDerivAt q (deriv q z0) z0 :=
    (hqd.analyticAt (isOpen_ball.mem_nhds hz0)).hasStrictDerivAt
  have hq' : deriv q z0 ≠ 0 := by
    have h1 := (((hasDerivAt_id z0).sub_const z0)).mul
      (((hL.differentiableAt (isOpen_ball.mem_nhds hz0)).hasDerivAt.div_const (n : ℂ)).cexp)
    have h2 : deriv q z0 = Complex.exp (L z0 / n) := by
      rw [show q = fun z => (id z - z0) * Complex.exp (L z / n) from rfl]
      refine (h1.deriv).trans ?_
      simp
    rw [h2]; exact Complex.exp_ne_zero _
  let G := hqs.localInverse (fun x => q x) _ _ hq'
  have hq0 : q z0 = 0 := by simp [q]
  have hG0 : G 0 = z0 := by
    have := (hqs.eventually_left_inverse hq').self_of_nhds
    rwa [hq0] at this
  have hGc : ContinuousAt G 0 := by
    have := (hqs.to_localInverse hq').hasDerivAt.continuousAt
    rwa [hq0] at this
  have hGr : ∀ᶠ u in 𝓝 (0 : ℂ), q (G u) = u := by
    have := hqs.eventually_right_inverse hq'
    rwa [hq0] at this
  have hGb : ∀ᶠ u in 𝓝 (0 : ℂ), q (G u) = u ∧ G u ∈ ball z0 r :=
    hGr.and (hGc (by rw [hG0]; exact ball_mem_nhds z0 hr))
  obtain ⟨ρ, hρ, hGρ⟩ := Metric.eventually_nhds_iff_ball.1 hGb
  filter_upwards [ball_mem_nhds (f z0) (pow_pos hρ n)] with w hw hne
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w - f z0) (Nat.pos_of_ne_zero hn0)
  have huρ : ‖u‖ < ρ := by
    refine lt_of_pow_lt_pow_left₀ n hρ.le ?_
    rw [← norm_pow, hu]; exact mem_ball_iff_norm.1 hw
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hu
    exact hne (sub_eq_zero.1 hu.symm)
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hn0
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have h1 := hGρ u (by simpa using huρ)
  have h2 := hGρ (ζ * u) (by simpa [hζn] using huρ)
  refine ⟨G u, (hball _ h1.2).2.2.2, G (ζ * u), (hball _ h2.2).2.2.2, fun he => ?_, ?_, ?_⟩
  · have h3 : u = ζ * u := by
      calc u = q (G u) := h1.1.symm
        _ = q (G (ζ * u)) := by rw [he]
        _ = ζ * u := h2.1
    exact hζ1 (mul_right_cancel₀ hu0 (by rw [one_mul]; exact h3.symm))
  · rw [hqf _ h1.2, h1.1, hu]; ring
  · rw [hqf _ h2.2, h2.1, mul_pow, hζ.pow_eq_one, one_mul, hu]; ring

/-- An injective holomorphic function has no critical points. -/
lemma deriv_ne_zero_of_inj {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  intro hd
  have ha := hf.analyticAt (hU.mem_nhds hz)
  have hnc : ¬ ∀ᶠ y in 𝓝 z, f y = f z := fun h => by
    have h2 := (h.and (hU.mem_nhds hz)).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (h2.and self_mem_nhdsWithin).exists
    exact hy3 (hi hy2 hz hy1)
  have h := two_preimages ha hd hnc (hU.mem_nhds hz)
  obtain ⟨w, hw, hw2⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := {f z}ᶜ))).and
    self_mem_nhdsWithin).exists
  obtain ⟨a, haU, b, hbU, hab, h1, h2⟩ := hw hw2
  exact hab (hi haU hbU (h1.trans h2.symm))

/-- The inverse of an injective holomorphic function is holomorphic. -/
lemma exists_inverse {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' U) ∧ ∀ w ∈ U, g (f w) = w := by
  classical
  refine ⟨Function.invFunOn f U, ?_, fun w hw => hi.leftInvOn_invFunOn hw⟩
  rintro _ ⟨w, hw, rfl⟩
  have hs := (hf.analyticAt (hU.mem_nhds hw)).hasStrictDerivAt
  have hd := deriv_ne_zero_of_inj hU hf hi hw
  let l := hs.localInverse (fun x => f x) _ _ hd
  have hl : HasStrictDerivAt l (deriv f w)⁻¹ (f w) := hs.to_localInverse hd
  have hl0 : l (f w) = w := (hs.eventually_left_inverse hd).self_of_nhds
  have hlU : ∀ᶠ y in 𝓝 (f w), l y ∈ U :=
    hl.hasDerivAt.continuousAt (by rw [hl0]; exact hU.mem_nhds hw)
  refine (hl.hasDerivAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hs.eventually_right_inverse hd, hlU] with y hy hyU
  have hy' : f (l y) = y := hy
  calc Function.invFunOn f U y = Function.invFunOn f U (f (l y)) := by rw [hy']
    _ = l y := hi.leftInvOn_invFunOn hyU

/-- A holomorphic function on a convex open set with constant exponential is constant. -/
lemma const_of_exp {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : DifferentiableOn ℂ f U) {b : ℂ} (hb : ∀ z ∈ U, Complex.exp (f z) = b) {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  refine hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hf (fun z hz => ?_) hx hy
  rw [fderivWithin_of_isOpen hU hz]
  have h1 := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (fun z => Complex.exp (f z)) 0 z :=
    (hasDerivAt_const z b).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hz] with y hy using hb y hy)
  have h3 := h1.cexp.unique h2
  have h4 : deriv f z = 0 := (mul_eq_zero.1 h3).resolve_left (Complex.exp_ne_zero _)
  ext; simp [h4]

/-- A holomorphic function has a local holomorphic inverse, on discs, where its derivative is not
zero. -/
lemma local_inverse {f : ℂ → ℂ} {y : ℂ} (hf : AnalyticAt ℂ f y) (hd : deriv f y ≠ 0) {N : Set ℂ}
    (hN : N ∈ 𝓝 y) : ∃ (g : ℂ → ℂ) (η : ℝ), 0 < η ∧ DifferentiableOn ℂ g (ball (f y) η) ∧
      (∀ s ∈ ball (f y) η, g s ∈ N ∧ f (g s) = s) ∧ ∀ᶠ z in 𝓝 y, g (f z) = z := by
  have hs := hf.hasStrictDerivAt
  let l := hs.localInverse (fun x => f x) _ _ hd
  have hl : HasStrictDerivAt l (deriv f y)⁻¹ (f y) := hs.to_localInverse hd
  have hli := hs.eventually_left_inverse hd
  have hri := hs.eventually_right_inverse hd
  have hl0 : l (f y) = y := hli.self_of_nhds
  -- near `y` the derivative stays nonzero, so the inverse is differentiable at nearby points
  have hlc : ContinuousAt l (f y) := hl.hasDerivAt.continuousAt
  have hgood : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧ (∀ᶠ x in 𝓝 z, l (f x) = x) ∧ z ∈ N :=
    hf.eventually_analyticAt.and ((hf.deriv.continuousAt.eventually_ne hd).and
      (hli.eventually_nhds.and hN))
  have h1 : ∀ᶠ s in 𝓝 (f y), (AnalyticAt ℂ f (l s) ∧ deriv f (l s) ≠ 0 ∧
      (∀ᶠ x in 𝓝 (l s), l (f x) = x) ∧ l s ∈ N) ∧ f (l s) = s :=
    (hlc.eventually (by rw [hl0]; exact hgood)).and hri
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨l, η, hη, fun s hs' => ?_, fun s hs' => ⟨(hb s hs').1.2.2.2, (hb s hs').2⟩, hli⟩
  obtain ⟨⟨h2, h3, h4, -⟩, h5⟩ := hb s hs'
  have h6 := h2.hasStrictDerivAt.to_local_left_inverse h3 h4
  rw [h5] at h6
  exact h6.hasDerivAt.differentiableAt.differentiableWithinAt

end WidomJulia

#print axioms WidomJulia.exists_inverse
#print axioms WidomJulia.local_inverse
