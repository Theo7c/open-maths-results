import WidomJulia.Phi
import WidomJulia.Lift
import WidomJulia.Local

/-! The exterior conformal map of a centred monic polynomial with connected Julia set. It is pulled
in from infinity by lifting through `P`, and a critical point outside the filled Julia set would
stop that; the coordinate `φ` rules such critical points out. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

lemma cobounded_of_norm {ι : Type*} {l : Filter ι} {x : ι → ℂ}
    (h : Tendsto (fun i => ‖x i‖) l atTop) : Tendsto x l (cobounded ℂ) := by
  rw [← comap_norm_atTop]; exact tendsto_comap_iff.2 h

lemma ratio_of_lim {f : ℂ → ℂ} (h : Tendsto (fun z => f z - z) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun z => ‖f z‖ / ‖z‖) (cobounded ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ => ‖1 + (f z - z) * z⁻¹‖) (cobounded ℂ) (𝓝 ‖(1 : ℂ) + 0 * 0‖) :=
    (tendsto_const_nhds.add (h.mul tendsto_inv₀_cobounded)).norm
  rw [mul_zero, add_zero, norm_one] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  rw [← norm_div]; congr 1; field_simp; ring

/-- `q` is the growth rate of the orbit of `z`. -/
def Rate (P : ℂ[X]) (z : ℂ) (q : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ‖(fun x => P.eval x)^[n] z‖ / q ^ P.natDegree ^ n) atTop (𝓝 1)

lemma Rate.unique {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {z : ℂ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h1 : Rate P z p) (h2 : Rate P z q) : p = q := by
  have h3 : Tendsto (fun n : ℕ => (q / p) ^ P.natDegree ^ n) atTop (𝓝 1) := by
    have h4 := h1.div h2 one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [h1.eventually_ne one_ne_zero] with n hn
    have hx : ‖(fun x => P.eval x)^[n] z‖ ≠ 0 := fun h0 => hn (by rw [h0, zero_div])
    simp only [Pi.div_apply]
    rw [div_pow]; field_simp
  have hn0 : ∀ n : ℕ, P.natDegree ^ n ≠ 0 := fun n => pow_ne_zero _ (by omega)
  have hr : 0 < q / p := by positivity
  have h5 : q / p = 1 := by
    rcases lt_trichotomy (q / p) 1 with h | h | h
    · have := le_of_tendsto' h3 fun n => pow_le_of_le_one hr.le h.le (hn0 n)
      linarith
    · exact h
    · have := ge_of_tendsto' h3 fun n => le_self_pow₀ h.le (hn0 n)
      linarith
  rw [div_eq_one_iff_eq hp.ne'] at h5
  exact h5.symm

lemma Rate.eval {P : ℂ[X]} {z : ℂ} {q : ℝ} (h : Rate P z q) :
    Rate P (P.eval z) (q ^ P.natDegree) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 h
  refine h1.congr fun n => ?_
  rw [Function.iterate_succ_apply, ← pow_mul, pow_succ, mul_comm (P.natDegree ^ n)]

section coord
variable {P : ℂ[X]} {R : ℝ} (g : Growth P R) (hd : 2 ≤ P.natDegree) {N : ℕ}
include g hd

lemma dom_tendsto {z : ℂ} (hz : z ∈ dom P R N) :
    Tendsto (fun n : ℕ => (fun x => P.eval x)^[n] z) atTop (cobounded ℂ) := by
  have h1 : R < ‖(fun x => P.eval x)^[N] z‖ := hz
  refine cobounded_of_norm ((tendsto_add_atTop_iff_nat N).1 ?_)
  refine (g.tendsto hd h1.le).congr fun n => ?_
  rw [Function.iterate_add_apply]

lemma Coord.iterate {φ : ℂ → ℂ} (h : Coord P R N φ) {z : ℂ} (hz : z ∈ dom P R N) (n : ℕ) :
    φ ((fun x => P.eval x)^[n] z) = φ z ^ P.natDegree ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h.eq _ (dom_iter g hd hz n), ih, ← pow_mul, pow_succ]

lemma Coord.one_lt {φ : ℂ → ℂ} (h : Coord P R N φ) {z : ℂ} (hz : z ∈ dom P R N) : 1 < ‖φ z‖ := by
  by_contra hcon
  have hle := not_lt.1 hcon
  obtain ⟨S, -, hS⟩ := exists_near h.lim
  have ht := tendsto_norm_cobounded_atTop.comp (dom_tendsto g hd hz)
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (max S 2)).exists
  simp only [Function.comp] at hn
  have h1 := hS _ ((le_max_left _ _).trans hn.le)
  have h2 : ‖φ ((fun x => P.eval x)^[n] z)‖ ≤ 1 := by
    rw [h.iterate g hd hz, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hle
  have h3 := norm_sub_norm_le ((fun x => P.eval x)^[n] z) (φ ((fun x => P.eval x)^[n] z))
  rw [norm_sub_rev] at h3
  linarith [le_max_right S 2]

lemma Coord.rate {φ : ℂ → ℂ} (h : Coord P R N φ) {z : ℂ} (hz : z ∈ dom P R N) :
    Rate P z ‖φ z‖ := by
  have h1 := ((ratio_of_lim h.lim).comp (dom_tendsto g hd hz)).inv₀ one_ne_zero
  rw [inv_one] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp]
  rw [h.iterate g hd hz, norm_pow, inv_div]

end coord

/-- The exterior map on `|w| > ρ`. -/
structure Ext (P : ℂ[X]) (ρ : ℝ) (ψ : ℂ → ℂ) : Prop where
  one : 1 ≤ ρ
  eq : ∀ w : ℂ, ρ < ‖w‖ → P.eval (ψ w) = ψ (w ^ P.natDegree)
  diff : DifferentiableOn ℂ ψ {w | ρ < ‖w‖}
  inj : InjOn ψ {w | ρ < ‖w‖}
  lim : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)

/-- `exists_cover` for any radius. -/
lemma exists_cover' {ρ : ℝ} (hρ : 0 < ρ) {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ {w | ρ < ‖w‖})
    (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)) {r : ℝ} (hr : ρ < r) :
    ∃ C : ℝ, ∀ z : ℂ, C < ‖z‖ → ∃ w : ℂ, r < ‖w‖ ∧ ψ w = z := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hn : ∀ w : ℂ, ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  obtain ⟨C, hC⟩ := exists_cover (ψ := fun w => ψ (ρ * w) / ρ) (by
      refine DifferentiableOn.div_const (hd.comp (by fun_prop) fun w hw => ?_) _
      have hw' : 1 < ‖w‖ := hw
      change ρ < ‖(ρ : ℂ) * w‖
      rw [hn]; nlinarith) (by
      have h1 : Tendsto (fun w : ℂ => (ρ : ℂ) * w) (cobounded ℂ) (cobounded ℂ) := by
        refine cobounded_of_norm ?_
        simp only [hn]
        exact tendsto_norm_cobounded_atTop.const_mul_atTop hρ
      have h2 := (ht.comp h1).div_const (ρ : ℂ)
      rw [zero_div] at h2
      refine h2.congr fun w => ?_
      simp only [Function.comp]; field_simp) (r / ρ) ((one_lt_div hρ).2 hr)
  refine ⟨ρ * C, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hC (z / ρ) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, lt_div_iff₀ hρ]; linarith)
  refine ⟨ρ * w, ?_, ?_⟩
  · rw [hn]; rwa [div_lt_iff₀' hρ] at hw
  · exact (div_left_inj' hρc).1 hwz

namespace Ext
variable {P : ℂ[X]} {ρ : ℝ} {ψ : ℂ → ℂ}

lemma lt_pow (h : Ext P ρ ψ) {w : ℂ} (hw : ρ < ‖w‖) {n : ℕ} (hn : n ≠ 0) : ρ < ‖w ^ n‖ := by
  rw [norm_pow]; exact hw.trans_le (le_self_pow₀ (h.one.trans hw.le) hn)

lemma mono (h : Ext P ρ ψ) {σ : ℝ} (hσ : ρ ≤ σ) : Ext P σ ψ where
  one := h.one.trans hσ
  eq := fun w hw => h.eq w (hσ.trans_lt hw)
  diff := h.diff.mono fun w (hw : σ < ‖w‖) => hσ.trans_lt hw
  inj := h.inj.mono fun w (hw : σ < ‖w‖) => hσ.trans_lt hw
  lim := h.lim

lemma iterate (h : Ext P ρ ψ) (hd : 2 ≤ P.natDegree) {w : ℂ} (hw : ρ < ‖w‖) (n : ℕ) :
    (fun x => P.eval x)^[n] (ψ w) = ψ (w ^ P.natDegree ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.eq _ (h.lt_pow hw (pow_ne_zero _ (by omega))),
      ← pow_mul, pow_succ]

lemma tendsto_pow (hd : 2 ≤ P.natDegree) {w : ℂ} (hw : 1 < ‖w‖) :
    Tendsto (fun n : ℕ => w ^ P.natDegree ^ n) atTop (cobounded ℂ) := by
  refine cobounded_of_norm ?_
  simp only [norm_pow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hw).comp
    (_root_.tendsto_pow_atTop_atTop_of_one_lt (by omega))

lemma rate (h : Ext P ρ ψ) (hd : 2 ≤ P.natDegree) {w : ℂ} (hw : ρ < ‖w‖) : Rate P (ψ w) ‖w‖ := by
  refine ((ratio_of_lim h.lim).comp (tendsto_pow hd (h.one.trans_lt hw))).congr fun n => ?_
  simp only [Function.comp]
  rw [h.iterate hd hw, norm_pow]

lemma not_filled (h : Ext P ρ ψ) (hd : 2 ≤ P.natDegree) {w : ℂ} (hw : ρ < ‖w‖) :
    ψ w ∉ filled P := by
  intro hK
  obtain ⟨C, hC⟩ := mem_filled_iff.1 hK
  obtain ⟨S, -, hS⟩ := exists_near h.lim
  have ht := tendsto_norm_cobounded_atTop.comp (tendsto_pow hd (h.one.trans_lt hw))
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (max S (C + 1))).exists
  simp only [Function.comp] at hn
  have h1 := hS _ ((le_max_left _ _).trans hn.le)
  have h2 := hC n
  rw [h.iterate hd hw] at h2
  have h3 := norm_sub_norm_le (w ^ P.natDegree ^ n) (ψ (w ^ P.natDegree ^ n))
  rw [norm_sub_rev] at h3
  linarith [le_max_right S (C + 1)]

/-- The fibre of `P` over `ψ u` consists of the values of `ψ` at the `d`-th roots of `u`. -/
lemma fiber (h : Ext P ρ ψ) (hd : 2 ≤ P.natDegree) {z u : ℂ} (hu : ρ ^ P.natDegree < ‖u‖)
    (hz : P.eval z = ψ u) : ∃ v : ℂ, ρ < ‖v‖ ∧ ψ v = z := by
  classical
  set d := P.natDegree with hdd
  have hd0 : d ≠ 0 := by omega
  have hρ0 : 0 ≤ ρ := by linarith [h.one]
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < d)
  have hvn : ρ < ‖v‖ := by
    rw [← hv, norm_pow] at hu; exact lt_of_pow_lt_pow_left₀ d (norm_nonneg _) hu
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hρ0.trans_lt hvn)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d) with hζ
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hd0
  have hnorm : ∀ i : ℕ, ρ < ‖ζ ^ i * v‖ := fun i => by
    rw [norm_mul, norm_pow, hζn, one_pow, one_mul]; exact hvn
  set Q := P - C (ψ u) with hQ
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h1 : P = C (ψ u) := sub_eq_zero.1 h0
    have h2 : d = 0 := by rw [hdd, h1, natDegree_C]
    exact hd0 h2
  have hQd : Q.natDegree = d := natDegree_sub_C
  let S : Finset ℂ := (Finset.range d).image fun i => ψ (ζ ^ i * v)
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have h1 := mul_right_cancel₀ hv0 (h.inj (hnorm i) (hnorm j) hij)
    exact hprim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h1
  have hSsub : S ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, hQ, eval_sub, eval_C, h.eq _ (hnorm i),
      mul_pow, ← pow_mul, mul_comm i, pow_mul, hprim.pow_eq_one, one_pow, one_mul, hv, sub_self]
  have hle : Q.roots.toFinset.card ≤ S.card := by
    rw [hScard, ← hQd]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have heq := Finset.eq_of_subset_of_card_le hSsub hle
  have hzQ : z ∈ Q.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, hQ, eval_sub, eval_C, hz, sub_self]
  rw [← heq] at hzQ
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hzQ
  exact ⟨ζ ^ i * v, hnorm i, hi⟩

lemma pullback (hd : 2 ≤ P.natDegree) (n : ℕ) : ∀ (ρ : ℝ), Ext P ρ ψ → ∀ z u : ℂ,
    ρ ^ P.natDegree ^ n < ‖u‖ → (fun x => P.eval x)^[n] z = ψ u → ∃ v : ℂ, ρ < ‖v‖ ∧ ψ v = z := by
  induction n with
  | zero => intro ρ h z u hu hz; exact ⟨u, by simpa using hu, by simpa using hz.symm⟩
  | succ n ih =>
    intro ρ h z u hu hz
    rw [Function.iterate_succ_apply] at hz
    obtain ⟨v, hv, hvz⟩ := ih (ρ ^ P.natDegree) (h.mono (le_self_pow₀ h.one (by omega)))
      (P.eval z) u (by rwa [← pow_mul, ← pow_succ']) hz
    exact h.fiber hd hv hvz.symm

/-- `φ` and `ψ` are inverse to each other. -/
lemma inverse (h : Ext P ρ ψ) (hd : 2 ≤ P.natDegree) (hρ : 1 < ρ) {R : ℝ} (g : Growth P R) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ φ, Coord P R N φ →
      (∀ w : ℂ, ρ < ‖w‖ → ψ w ∈ dom P R N ∧ φ (ψ w) = w) ∧
      (∀ a ∈ dom P R N, ρ < ‖φ a‖ → ψ (φ a) = a) := by
  obtain ⟨S, -, hS⟩ := exists_near h.lim
  have ht : Tendsto (fun n : ℕ => ρ ^ P.natDegree ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).comp
      (_root_.tendsto_pow_atTop_atTop_of_one_lt (by omega))
  obtain ⟨N0, hN0⟩ := (ht.eventually_gt_atTop (max S (R + 1))).exists
  refine ⟨N0, fun N hN φ hφ => ?_⟩
  have hmem : ∀ w : ℂ, ρ < ‖w‖ → ψ w ∈ dom P R N := fun w hw => by
    refine dom_mono g hd hN ?_
    change R < ‖(fun x => P.eval x)^[N0] (ψ w)‖
    rw [h.iterate hd hw]
    have h1 : ρ ^ P.natDegree ^ N0 ≤ ‖w ^ P.natDegree ^ N0‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (by linarith) hw.le _
    have h2 := hS (w ^ P.natDegree ^ N0) ((le_max_left _ _).trans (hN0.le.trans h1))
    have h3 := norm_sub_norm_le (w ^ P.natDegree ^ N0) (ψ (w ^ P.natDegree ^ N0))
    rw [norm_sub_rev] at h3
    linarith [le_max_right S (R + 1)]
  have hinv : ∀ w : ℂ, ρ < ‖w‖ → φ (ψ w) = w := by
    set H : Set ℂ := {s | Real.log ρ < s.re} with hH
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
    have hHc : Convex ℝ H := convex_halfSpace_re_gt _
    have hexp : ∀ s ∈ H, ρ < ‖Complex.exp s‖ := fun s hs => by
      rw [Complex.norm_exp]
      exact (Real.log_lt_iff_lt_exp (by linarith)).1 hs
    let k : ℂ → ℂ := fun s => φ (ψ (Complex.exp s)) * Complex.exp (-s)
    have hk1 : ∀ s ∈ H, ‖k s‖ = 1 := fun s hs => by
      have h1 := hexp s hs
      have h2 := Rate.unique hd (by linarith [hφ.one_lt g hd (hmem _ h1)]) (by linarith)
        (hφ.rate g hd (hmem _ h1)) (h.rate hd h1)
      simp only [k]
      rw [norm_mul, h2, ← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
    have hkd : DifferentiableOn ℂ k H := by
      refine DifferentiableOn.mul (hφ.diff.comp (h.diff.comp Complex.differentiable_exp.differentiableOn
        fun s hs => hexp s hs) fun s hs => hmem _ (hexp s hs)) ?_
      exact (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have hs : Complex.log w ∈ H := by
      change Real.log ρ < _
      rw [Complex.log_re]; exact Real.log_lt_log (by linarith) hw
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hHc.isPreconnected hHo hkd hs
      (fun s hs' => by
        change ‖k s‖ ≤ ‖k (Complex.log w)‖
        rw [hk1 s hs', hk1 _ hs])
    have hlim : Tendsto (fun t : ℝ => k (t : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => Complex.exp (t : ℂ)) atTop (cobounded ℂ) := by
        refine cobounded_of_norm ?_
        simp only [Complex.norm_exp, Complex.ofReal_re]
        exact Real.tendsto_exp_atTop
      have h2 : Tendsto (fun y => ψ y) (cobounded ℂ) (cobounded ℂ) := by
        refine cobounded_of_norm (tendsto_atTop_mono' _ ?_
          (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop))
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop S] with y hy
        have h3 := norm_sub_norm_le y (ψ y)
        rw [norm_sub_rev] at h3
        linarith [hS y hy]
      have h3 := ((hφ.lim.comp h2).add h.lim).mul tendsto_inv₀_cobounded
      have h4 := (h3.comp h1).const_add 1
      simp only [add_zero, mul_zero] at h4
      refine h4.congr fun t => ?_
      have h5 := Complex.exp_ne_zero (t : ℂ)
      simp only [Function.comp, k, Complex.exp_neg]
      field_simp; ring
    have h1 : k (Complex.log w) = 1 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
      filter_upwards [eventually_gt_atTop (Real.log ρ)] with t ht'
      exact (hconst (show (t : ℂ) ∈ H from by simpa [H] using ht')).symm
    simp only [k] at h1
    rw [Complex.exp_neg, Complex.exp_log hw0] at h1
    exact (mul_inv_eq_one₀ hw0).1 h1
  refine ⟨fun w hw => ⟨hmem w hw, hinv w hw⟩, fun a ha hφa => ?_⟩
  obtain ⟨C, hC⟩ := exists_cover' (by linarith) h.diff h.lim (lt_add_one ρ)
  have ht2 := tendsto_norm_cobounded_atTop.comp (dom_tendsto g hd ha)
  obtain ⟨n, hn⟩ := (ht2.eventually_gt_atTop C).exists
  obtain ⟨u, hu, hun⟩ := hC _ hn
  have hu1 : ρ < ‖u‖ := by linarith
  have e1 : u = φ a ^ P.natDegree ^ n := by
    rw [← hφ.iterate g hd ha n]
    exact ((congrArg φ hun).symm.trans (hinv u hu1)).symm
  obtain ⟨v, hv, hva⟩ := pullback hd n ρ h a u (by
    rw [e1, norm_pow]
    exact pow_lt_pow_left₀ hφa (by linarith) (pow_ne_zero _ (by omega))) hun.symm
  rw [← hva, hinv v hv]

/-- Pulling the exterior map in by one step. -/
lemma gain (hd : 2 ≤ P.natDegree) (hρ : 1 ≤ ρ) (h : Ext P (ρ ^ P.natDegree) ψ)
    (hc : ∀ w : ℂ, ρ ^ P.natDegree < ‖w‖ → ψ w ∉ critVal P) : ∃ ψ', Ext P ρ ψ' := by
  set d := P.natDegree with hdd
  have hd0 : d ≠ 0 := by omega
  have hρ0 : 0 < ρ := by linarith
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hρd : ρ ≤ ρ ^ d := le_self_pow₀ hρ hd0
  set H : Set ℂ := {s | Real.log ρ < s.re} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHc : Convex ℝ H := convex_halfSpace_re_gt _
  set H' : Set ℂ := {s | Real.log (ρ ^ d) < s.re} with hH'
  have hH'c : Convex ℝ H' := convex_halfSpace_re_gt _
  have hsub : H' ⊆ H := fun s hs => (Real.log_le_log hρ0 hρd).trans_lt hs
  have hexp : ∀ s ∈ H, ρ < ‖Complex.exp s‖ := fun s hs => by
    rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hρ0).1 hs
  have hexp' : ∀ s ∈ H', ρ ^ d < ‖Complex.exp s‖ := fun s hs => by
    rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp (by positivity)).1 hs
  have hpow : ∀ s ∈ H, ρ ^ d < ‖Complex.exp s ^ d‖ := fun s hs => by
    rw [norm_pow]; exact pow_lt_pow_left₀ (hexp s hs) hρ0.le hd0
  let f : ℂ → ℂ := fun s => ψ (Complex.exp s ^ d)
  have hf : DifferentiableOn ℂ f H :=
    h.diff.comp (Complex.differentiable_exp.pow d).differentiableOn fun s hs => hpow s hs
  have hfc : ∀ s ∈ H, f s ∉ critVal P := fun s hs => hc _ (hpow s hs)
  set s0 : ℂ := ((Real.log (ρ ^ d) + 1 : ℝ) : ℂ) with hs0
  have hs0' : s0 ∈ H' := by
    change _ < s0.re; rw [hs0, Complex.ofReal_re]; linarith
  obtain ⟨G, hG, hG0, hGP⟩ := exists_lift hHo hHc hf hfc (hsub hs0')
    (y0 := ψ (Complex.exp s0)) (h.eq _ (hexp' s0 hs0'))
  -- far out, `G s = ψ (exp s)`
  have hfar : ∀ s ∈ H', G s = ψ (Complex.exp s) :=
    lift_unique hH'c.isPreconnected (hG.continuousOn.mono hsub)
      (h.diff.continuousOn.comp Complex.continuous_exp.continuousOn fun s hs => hexp' s hs)
      (fun s hs => hGP s (hsub hs)) (fun s hs => h.eq _ (hexp' s hs))
      (fun s hs => hfc s (hsub hs)) hs0' hG0
  -- translations by `δ` with `exp (d δ) = 1`
  have hshift : ∀ δ : ℂ, δ.re = 0 → Complex.exp δ ^ d = 1 → ∀ s1 ∈ H, G (s1 + δ) = G s1 →
      ∀ s ∈ H, G (s + δ) = G s := by
    intro δ hδ hδd s1 hs1 h1
    have hm : ∀ s ∈ H, s + δ ∈ H := fun s hs => by
      change _ < (s + δ).re; rw [Complex.add_re, hδ, add_zero]; exact hs
    refine lift_unique (f := f) hHc.isPreconnected
      (hG.continuousOn.comp (by fun_prop) hm) hG.continuousOn (fun s hs => ?_) hGP hfc hs1 h1
    rw [hGP _ (hm s hs)]
    simp only [f, Complex.exp_add, mul_pow, hδd, mul_one]
  have hper : ∀ (m : ℤ), ∀ s ∈ H, G (s + m * (2 * Real.pi * Complex.I)) = G s := by
    intro m
    have hre : ((m : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
    have he : Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I m
    refine hshift _ hre (by rw [he, one_pow]) s0 (hsub hs0') ?_
    rw [hfar _ hs0', hfar _ (by change _ < (s0 + _).re; rw [Complex.add_re, hre, add_zero]; exact hs0'),
      Complex.exp_add, he, mul_one]
  let ψ' : ℂ → ℂ := fun w => G (Complex.log w)
  have hlog : ∀ w : ℂ, ρ < ‖w‖ → Complex.log w ∈ H := fun w hw => by
    change _ < (Complex.log w).re; rw [Complex.log_re]; exact Real.log_lt_log hρ0 hw
  have hψ'exp : ∀ s ∈ H, ψ' (Complex.exp s) = G s := fun s hs => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero s))
    simp only [ψ']; rw [hm, hper m s hs]
  have hne : ∀ w : ℂ, ρ < ‖w‖ → w ≠ 0 := fun w hw => norm_pos_iff.1 (hρ0.trans hw)
  have hψ'far : ∀ w : ℂ, ρ ^ d < ‖w‖ → ψ' w = ψ w := fun w hw => by
    have hw0 := hne w (hρd.trans_lt hw)
    simp only [ψ']
    rw [hfar _ (by
      change _ < (Complex.log w).re; rw [Complex.log_re]
      exact Real.log_lt_log (by positivity) hw), Complex.exp_log hw0]
  have hψ'P : ∀ w : ℂ, ρ < ‖w‖ → P.eval (ψ' w) = ψ (w ^ d) := fun w hw => by
    simp only [ψ']; rw [hGP _ (hlog w hw)]; simp only [f]; rw [Complex.exp_log (hne w hw)]
  refine ⟨ψ', hρ, fun w hw => ?_, fun w hw => ?_, fun a ha b hb hab => ?_, ?_⟩
  · rw [hψ'P w hw, hψ'far]
    rw [norm_pow]; exact pow_lt_pow_left₀ hw hρ0.le hd0
  · have hw' : ρ < ‖w‖ := hw
    have hw0 := hne w hw'
    have h1 : DifferentiableAt ℂ (fun y => G (Complex.log (y / w) + Complex.log w)) w := by
      have h2 : DifferentiableAt ℂ (fun y : ℂ => Complex.log (y / w) + Complex.log w) w :=
        ((differentiableAt_id.div_const w).clog (by
          change w / w ∈ _
          rw [div_self hw0]; exact Complex.one_mem_slitPlane)).add_const _
      refine DifferentiableAt.comp (g := G) w ?_ h2
      rw [div_self hw0, Complex.log_one, zero_add]
      exact hG.differentiableAt (hHo.mem_nhds (hlog w hw'))
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_ext ρ).mem_nhds hw'] with y hy
    have hy0 := hne y hy
    have e : Complex.exp (Complex.log (y / w) + Complex.log w) = y := by
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hy0 hw0), Complex.exp_log hw0,
        div_mul_cancel₀ _ hw0]
    have hm : Complex.log (y / w) + Complex.log w ∈ H := by
      change _ < (_ : ℂ).re
      rw [← Real.log_exp (Complex.re _), ← Complex.norm_exp, e]
      exact Real.log_lt_log hρ0 hy
    rw [← hψ'exp _ hm, e]
  · have ha' : ρ < ‖a‖ := ha
    have hb' : ρ < ‖b‖ := hb
    have h1 : a ^ d = b ^ d := by
      refine h.inj ?_ ?_ ?_
      · change _ < ‖a ^ d‖; rw [norm_pow]; exact pow_lt_pow_left₀ ha' hρ0.le hd0
      · change _ < ‖b ^ d‖; rw [norm_pow]; exact pow_lt_pow_left₀ hb' hρ0.le hd0
      · rw [← hψ'P a ha', ← hψ'P b hb', hab]
    have h2 : ‖a‖ = ‖b‖ := by
      have := congrArg norm h1
      rw [norm_pow, norm_pow] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd0).1 this
    set δ := Complex.log a - Complex.log b with hδ
    have ha0 := hne a ha'
    have hb0 := hne b hb'
    have hδr : δ.re = 0 := by rw [hδ, Complex.sub_re, Complex.log_re, Complex.log_re, h2, sub_self]
    have hδe : Complex.exp δ = a / b := by
      rw [hδ, Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hb0]
    have hδd : Complex.exp δ ^ d = 1 := by
      rw [hδe, div_pow, h1, div_self (pow_ne_zero _ hb0)]
    have h3 := hshift δ hδr hδd (Complex.log b) (hlog b hb') (by
      rw [hδ, add_sub_cancel]; exact hab) s0 (hsub hs0')
    have hm : s0 + δ ∈ H' := by
      change _ < (s0 + δ).re; rw [Complex.add_re, hδr, add_zero]; exact hs0'
    rw [hfar _ hs0', hfar _ hm] at h3
    have h4 := h.inj (hexp' _ hm) (hexp' _ hs0') h3
    rw [Complex.exp_add] at h4
    have h5 : Complex.exp δ = 1 := by
      have := Complex.exp_ne_zero s0
      field_simp at h4; exact h4
    rw [hδe, div_eq_one_iff_eq hb0] at h5
    exact h5
  · refine h.lim.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (ρ ^ d)] with w hw
    rw [hψ'far w hw]

end Ext

/-- The exterior map near infinity. -/
lemma exists_ext_far {P : ℂ[X]} (hd : 2 ≤ P.natDegree) {R : ℝ} (g : Growth P R) {φ : ℂ → ℂ}
    (hφ : Coord P R 0 φ) : ∃ (S : ℝ) (ψ : ℂ → ℂ), Ext P S ψ := by
  have h4 := g.four
  have hR0 : 0 < R := by linarith
  have hφd : DifferentiableOn ℂ φ {z | R < ‖z‖} := hφ.diff.mono fun z hz => far_mem_dom g hd hz
  -- the difference `φ z - z` in the variable `1 / z`
  let e : ℂ → ℂ := fun u => if u = 0 then 0 else φ u⁻¹ - u⁻¹
  have he : DifferentiableOn ℂ e (ball 0 R⁻¹) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds (0 : ℂ) (inv_pos.2 hR0))]
    constructor
    · intro z hz
      have hz0 : z ≠ 0 := hz.2
      have h2 : DifferentiableAt ℂ (fun z => φ z⁻¹ - z⁻¹) z :=
        (DifferentiableAt.comp z (hφd.differentiableAt ((isOpen_ext R).mem_nhds
          (lt_inv_norm hR0 hz0 (by simpa using hz.1)))) (differentiableAt_inv hz0)).sub
          (differentiableAt_inv hz0)
      refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
      have hy' : y ≠ 0 := hy
      simp [e, hy']
    · rw [continuousAt_iff_punctured_nhds]
      have h1 : e 0 = 0 := by simp [e]
      rw [h1]
      refine (hφ.lim.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      simp [e, hz0]
  obtain ⟨K, s, hs, hK⟩ := (he.analyticAt
    (ball_mem_nhds (0 : ℂ) (inv_pos.2 hR0))).hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨T, -, hT⟩ := exists_near hφ.lim
  set R1 : ℝ := R + r⁻¹ + K + T.toNNReal with hR1
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hT0 : (0 : ℝ) ≤ T.toNNReal := T.toNNReal.2
  have hTle : T ≤ T.toNNReal := Real.le_coe_toNNReal T
  set U : Set ℂ := {z | R1 < ‖z‖} with hU
  have hUR : ∀ z ∈ U, R < ‖z‖ := fun z hz => by
    have : R1 < ‖z‖ := hz
    linarith
  have hφU : DifferentiableOn ℂ φ U := hφd.mono fun z hz => hUR z hz
  have hinj : InjOn φ U := by
    intro a ha b hb hab
    by_contra hne
    have ha' : R1 < ‖a‖ := ha
    have hb' : R1 < ‖b‖ := hb
    have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
    have hb0 : b ≠ 0 := norm_pos_iff.1 (by linarith)
    have hm : ∀ z : ℂ, R1 < ‖z‖ → z⁻¹ ∈ s := fun z hz => hrs (by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hr (by linarith))
    have h1 := hK.dist_le_mul _ (hm a ha') _ (hm b hb')
    simp only [e, inv_eq_zero, ha0, hb0, ite_false, inv_inv, dist_eq_norm] at h1
    have e1 : φ a - a - (φ b - b) = b - a := by rw [hab]; ring
    have e2 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
    rw [e1, e2, norm_div, norm_mul] at h1
    have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hab2 : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.2 ha0) (norm_pos_iff.2 hb0)
    have h2 : (K : ℝ) < ‖a‖ * ‖b‖ := by
      have h3 : (K : ℝ) < ‖a‖ := by linarith
      have h5 : 1 ≤ ‖b‖ := by linarith
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hab2] at h1
    nlinarith
  obtain ⟨ψ, hψd, hψ⟩ := exists_inverse (isOpen_ext R1) hφU hinj
  obtain ⟨C, hC⟩ := exists_cover' hR0 hφd hφ.lim (show R < R1 by linarith)
  have hR10 : 0 < R1 := by linarith
  set S : ℝ := max C (R1 + 1) with hS
  have hcov : ∀ w : ℂ, S < ‖w‖ → ∃ z ∈ U, φ z = w ∧ ψ w = z := fun w hw => by
    obtain ⟨z, hz, hzw⟩ := hC w ((le_max_left _ _).trans_lt hw)
    exact ⟨z, hz, hzw, by rw [← hzw]; exact hψ z hz⟩
  have hS1 : 1 ≤ S := by have := le_max_right C (R1 + 1); linarith
  refine ⟨S, ψ, hS1, fun w hw => ?_, ?_, fun a ha b hb hab => ?_, ?_⟩
  · obtain ⟨z, hz, hzw, hwz⟩ := hcov w hw
    have hzR := hUR z hz
    have hPz : P.eval z ∈ U := by
      have h1 : R1 < ‖z‖ := hz
      have := g.double hd hzR.le
      change R1 < _; linarith
    rw [hwz, ← hψ _ hPz, hφ.eq z (far_mem_dom g hd hzR), hzw]
  · refine hψd.mono fun w hw => ?_
    obtain ⟨z, hz, hzw, -⟩ := hcov w hw
    exact ⟨z, hz, hzw⟩
  · obtain ⟨x, -, hx, hx'⟩ := hcov a ha
    obtain ⟨y, -, hy, hy'⟩ := hcov b hb
    rw [← hx, ← hy, ← hx', ← hy', hab]
  · have h1 : Tendsto ψ (cobounded ℂ) (cobounded ℂ) := by
      refine cobounded_of_norm (tendsto_atTop_mono' _ ?_
        (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop))
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop S] with w hw
      obtain ⟨z, hz, hzw, hwz⟩ := hcov w hw
      have hz' : R1 < ‖z‖ := hz
      have h2 := hT z (by linarith)
      have h3 := norm_sub_norm_le (φ z) z
      rw [hwz, ← hzw]; linarith
    have h2 := (hφ.lim.comp h1).neg
    rw [neg_zero] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop S] with w hw
    obtain ⟨z, hz, hzw, hwz⟩ := hcov w hw
    simp only [Function.comp]
    rw [hwz, hzw]; ring

section main
variable {P : ℂ[X]} {R : ℝ}

/-- The exterior map exists down to any radius that bounds the rates of the escaping critical
points. -/
lemma exists_ext {S : ℝ} {ψ0 : ℂ → ℂ} (hd : 2 ≤ P.natDegree) (h0 : Ext P S ψ0) (n : ℕ) :
    ∀ ρ : ℝ, 1 < ρ → S ≤ ρ ^ P.natDegree ^ n →
    (∀ c, P.derivative.eval c = 0 → c ∉ filled P → ∃ q, 0 < q ∧ q ≤ ρ ∧ Rate P c q) →
    ∃ ψ, Ext P ρ ψ := by
  induction n with
  | zero => intro ρ _ hS _; exact ⟨ψ0, h0.mono (by simpa using hS)⟩
  | succ n ih =>
    intro ρ hρ hS hc
    have hd0 : P.natDegree ≠ 0 := by omega
    have h1 : ρ ≤ ρ ^ P.natDegree := le_self_pow₀ hρ.le hd0
    obtain ⟨ψ, h⟩ := ih (ρ ^ P.natDegree) (by linarith) (by rwa [← pow_mul, ← pow_succ'])
      fun c h2 h3 => by
        obtain ⟨q, hq, hqρ, hr⟩ := hc c h2 h3
        exact ⟨q, hq, hqρ.trans h1, hr⟩
    refine Ext.gain hd hρ.le h fun w hw => ?_
    rintro ⟨c, hc0, hcw⟩
    have hcK : c ∉ filled P := fun hK => h.not_filled hd hw (by
      rw [← hcw]; exact eval_mem_filled.2 hK)
    obtain ⟨q, hq, hqρ, hr⟩ := hc c hc0 hcK
    have h2 := hr.eval
    have h3 := h.rate hd hw
    rw [← hcw] at h3
    have h5 := Rate.unique hd (by positivity) ((by positivity : 0 < ρ ^ P.natDegree).trans hw) h2 h3
    have h6 := pow_le_pow_left₀ hq.le hqρ P.natDegree
    linarith

lemma mem_dom_of_not_filled {z : ℂ} (hz : z ∉ filled P) (g : Growth P R) (hd : 2 ≤ P.natDegree) :
    ∃ N0, ∀ N, N0 ≤ N → z ∈ dom P R N := by
  obtain ⟨n, hn⟩ := exists_iter R hz
  exact ⟨n, fun N hN => dom_mono g hd hN hn⟩

lemma not_eventually_const (hd : 2 ≤ P.natDegree) (c : ℂ) :
    ¬ ∀ᶠ z in 𝓝 c, P.eval z = P.eval c := by
  intro h
  have h2 : P - C (P.eval c) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have h3 : {x | P.eval x = P.eval c}.Infinite := infinite_of_mem_nhds c h
    exact h3.mono fun x hx => by simp [IsRoot, show P.eval x = P.eval c from hx]
  have h3 : P.natDegree = 0 := by rw [sub_eq_zero.1 h2, natDegree_C]
  omega

/-- No critical point escapes when the Julia set is connected. -/
theorem crit_mem_filled (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) (hJ : IsConnected (julia P)) {c : ℂ}
    (hc0 : P.derivative.eval c = 0) : c ∈ filled P := by
  classical
  by_contra hcK
  obtain ⟨R, g⟩ := exists_growth hP hd hc
  have hφ := exists_coord hP hd hc hJ g
  have hrate : ∀ z : ℂ, z ∉ filled P → ∃ q : ℝ, 1 < q ∧ Rate P z q := fun z hz => by
    obtain ⟨N, hN⟩ := mem_dom_of_not_filled hz g hd
    obtain ⟨φ, h⟩ := hφ N
    exact ⟨‖φ z‖, h.one_lt g hd (hN N le_rfl), h.rate g hd (hN N le_rfl)⟩
  choose! q hq1 hq using hrate
  have hd0 : P.derivative ≠ 0 := by
    intro h0
    have := natDegree_derivative P
    rw [h0, natDegree_zero] at this
    omega
  let A : Finset ℂ := P.derivative.roots.toFinset.filter fun z => z ∉ filled P
  have hA : ∀ z, z ∈ A ↔ P.derivative.eval z = 0 ∧ z ∉ filled P := fun z => by
    simp only [A, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hd0, IsRoot.def]
  obtain ⟨b, hbA, hbmax⟩ := A.exists_max_image q ⟨c, (hA c).2 ⟨hc0, hcK⟩⟩
  obtain ⟨hb0, hbK⟩ := (hA b).1 hbA
  set ρ := q b with hρ
  have hρ1 : 1 < ρ := hq1 b hbK
  obtain ⟨φ0, hφ0⟩ := hφ 0
  obtain ⟨S, ψ0, hψ0⟩ := exists_ext_far hd g hφ0
  have ht : Tendsto (fun n : ℕ => ρ ^ P.natDegree ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ1).comp
      (_root_.tendsto_pow_atTop_atTop_of_one_lt (by omega))
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop S).exists
  obtain ⟨ψ, hψ⟩ := exists_ext hd hψ0 n ρ hρ1 hn fun z h1 h2 =>
    ⟨q z, by linarith [hq1 z h2], hbmax z ((hA z).2 ⟨h1, h2⟩), hq z h2⟩
  obtain ⟨N1, hN1⟩ := hψ.inverse hd hρ1 g
  obtain ⟨N2, hN2⟩ := mem_dom_of_not_filled hbK g hd
  obtain ⟨φ, h⟩ := hφ (max N1 N2)
  obtain ⟨-, hinv⟩ := hN1 _ (le_max_left _ _) φ h
  have hbd := hN2 _ (le_max_right N1 N2)
  set N := max N1 N2
  have hbρ : ‖φ b‖ = ρ := Rate.unique hd (by linarith [h.one_lt g hd hbd]) (by linarith)
    (h.rate g hd hbd) (hq b hbK)
  have hφb0 : φ b ≠ 0 := norm_pos_iff.1 (by rw [hbρ]; linarith)
  have hopen := isOpen_dom P R N
  have hφa : AnalyticAt ℂ φ b := h.diff.analyticAt (hopen.mem_nhds hbd)
  -- `φ` is critical at `b`
  have hderiv : deriv φ b = 0 := by
    have h1 : HasDerivAt (fun z => φ (P.eval z)) (deriv φ (P.eval b) * P.derivative.eval b) b :=
      ((h.diff.differentiableAt (hopen.mem_nhds (dom_eval g hd hbd))).hasDerivAt).comp b
        (P.hasDerivAt b)
    have h2 : HasDerivAt (fun z => φ z ^ P.natDegree)
        (P.natDegree * φ b ^ (P.natDegree - 1) * deriv φ b) b :=
      hφa.differentiableAt.hasDerivAt.pow P.natDegree
    have h3 : (fun z => φ (P.eval z)) =ᶠ[𝓝 b] fun z => φ z ^ P.natDegree := by
      filter_upwards [hopen.mem_nhds hbd] with z hz using h.eq z hz
    have h4 := (h2.congr_of_eventuallyEq h3).unique h1
    rw [hb0, mul_zero] at h4
    have h5 : (P.natDegree : ℂ) ≠ 0 := by exact_mod_cast (by omega : P.natDegree ≠ 0)
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h5 (pow_ne_zero _ hφb0))
  have hncst : ¬ ∀ᶠ z in 𝓝 b, φ z = φ b := by
    intro hcst
    refine not_eventually_const hd b ?_
    filter_upwards [hcst, hopen.mem_nhds hbd] with z hz hzd
    have h1 : ρ < ‖φ b ^ P.natDegree‖ := by
      rw [norm_pow, hbρ]
      calc ρ = ρ ^ 1 := (pow_one _).symm
        _ < _ := pow_lt_pow_right₀ hρ1 (by omega)
    have h2 := hinv _ (dom_eval g hd hzd) (by rw [h.eq z hzd, hz]; exact h1)
    have h3 := hinv _ (dom_eval g hd hbd) (by rw [h.eq b hbd]; exact h1)
    rw [h.eq z hzd, hz] at h2
    rw [h.eq b hbd] at h3
    rw [← h2, h3]
  have htwo := two_preimages hφa hderiv hncst (hopen.mem_nhds hbd)
  have hray : Tendsto (fun t : ℝ => (t : ℂ) * φ b) (𝓝[>] 1) (𝓝 (φ b)) := by
    have h1 : Continuous fun t : ℝ => (t : ℂ) * φ b := by fun_prop
    have := h1.tendsto 1
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := ((hray.eventually htwo).and self_mem_nhdsWithin).exists
  have ht2' : (1 : ℝ) < t := ht2
  have hbig : ρ < ‖(t : ℂ) * φ b‖ := by
    rw [norm_mul, hbρ, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  obtain ⟨x, hx, y, hy, hxy, hx1, hy1⟩ := ht1 fun h0 => by
    rw [h0, hbρ] at hbig; exact lt_irrefl _ hbig
  have h1 := hinv x hx (by rw [hx1]; exact hbig)
  have h2 := hinv y hy (by rw [hy1]; exact hbig)
  exact hxy (by rw [← h1, ← h2, hx1, hy1])

/-- **The exterior map** of a centred monic polynomial with connected Julia set. -/
theorem exists_boett (hP : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : P.coeff (P.natDegree - 1) = 0) (hJ : IsConnected (julia P)) :
    ∃ ψ, Boett P P.natDegree ψ := by
  classical
  obtain ⟨R, g⟩ := exists_growth hP hd hc
  have hφ := exists_coord hP hd hc hJ g
  obtain ⟨φ0, hφ0⟩ := hφ 0
  obtain ⟨S, ψ0, hψ0⟩ := exists_ext_far hd g hφ0
  have hex : ∀ ρ : ℝ, 1 < ρ → ∃ ψ, Ext P ρ ψ := fun ρ hρ1 => by
    have ht : Tendsto (fun n : ℕ => ρ ^ P.natDegree ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hρ1).comp
        (_root_.tendsto_pow_atTop_atTop_of_one_lt (by omega))
    obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop S).exists
    exact exists_ext hd hψ0 n ρ hρ1 hn fun z h1 h2 =>
      absurd (crit_mem_filled hP hd hc hJ h1) h2
  have huniq : ∀ (ρ : ℝ) (ψ1 ψ2 : ℂ → ℂ), 1 < ρ → Ext P ρ ψ1 → Ext P ρ ψ2 →
      ∀ w : ℂ, ρ < ‖w‖ → ψ1 w = ψ2 w := fun ρ ψ1 ψ2 hρ h1 h2 w hw => by
    obtain ⟨N1, hN1⟩ := h1.inverse hd hρ g
    obtain ⟨N2, hN2⟩ := h2.inverse hd hρ g
    obtain ⟨φ, h⟩ := hφ (max N1 N2)
    obtain ⟨h3, -⟩ := hN1 _ (le_max_left _ _) φ h
    obtain ⟨-, h4⟩ := hN2 _ (le_max_right _ _) φ h
    obtain ⟨h5, h6⟩ := h3 w hw
    have := h4 _ h5 (by rw [h6]; exact hw)
    rw [h6] at this
    exact this.symm
  choose! Ψ hΨ using hex
  let ψ : ℂ → ℂ := fun w => Ψ ((1 + ‖w‖) / 2) w
  have hψ : ∀ (ρ : ℝ), 1 < ρ → ∀ w : ℂ, ρ < ‖w‖ → ψ w = Ψ ρ w := fun ρ hρ w hw => by
    have h1 : 1 < (1 + ‖w‖) / 2 := by linarith
    have h2 : (1 + ‖w‖) / 2 < ‖w‖ := by linarith
    exact huniq (max ((1 + ‖w‖) / 2) ρ) _ _ (lt_max_of_lt_right hρ)
      ((hΨ _ h1).mono (le_max_left _ _)) ((hΨ ρ hρ).mono (le_max_right _ _)) w (max_lt h2 hw)
  have hd0 : P.natDegree ≠ 0 := by omega
  have hE : Ext P 1 ψ := by
    refine ⟨le_rfl, fun w hw => ?_, fun w hw => ?_, fun a ha b hb hab => ?_, ?_⟩
    · obtain ⟨ρ, h1, h2⟩ := exists_between hw
      rw [hψ ρ h1 w h2, hψ ρ h1 _ ((hΨ ρ h1).lt_pow h2 hd0), (hΨ ρ h1).eq w h2]
    · obtain ⟨ρ, h1, h2⟩ := exists_between (show 1 < ‖w‖ from hw)
      refine (((hΨ ρ h1).diff.differentiableAt ((isOpen_ext ρ).mem_nhds h2)).congr_of_eventuallyEq
        ?_).differentiableWithinAt
      filter_upwards [(isOpen_ext ρ).mem_nhds h2] with y hy using hψ ρ h1 y hy
    · obtain ⟨ρ, h1, h2⟩ := exists_between (lt_min (show 1 < ‖a‖ from ha) (show 1 < ‖b‖ from hb))
      have ha' := h2.trans_le (min_le_left _ _)
      have hb' := h2.trans_le (min_le_right _ _)
      rw [hψ ρ h1 a ha', hψ ρ h1 b hb'] at hab
      exact (hΨ ρ h1).inj ha' hb' hab
    · refine (hΨ 2 (by norm_num)).lim.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 2] with w hw
      rw [hψ 2 (by norm_num) w hw]
  exact ⟨ψ, hd, hE.eq, hE.diff, hE.inj, hE.lim, fun z w hw hz =>
    hE.fiber hd (by rwa [one_pow]) hz⟩

end main
end WidomJulia

#print axioms WidomJulia.exists_boett
#print axioms WidomJulia.crit_mem_filled
