import WidomJulia.Basin

/-! Holomorphic lifts through a polynomial, on convex open sets that avoid its critical values. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

/-- Critical values of `P`. -/
def critVal (P : ℂ[X]) : Set ℂ := P.eval '' {k | P.derivative.eval k = 0}

/-- A continuous lift of a holomorphic function through `P` is holomorphic. -/
lemma diff_of_lift {P : ℂ[X]} {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : ContinuousOn g U) (h : ∀ z ∈ U, P.eval (g z) = f z)
    (hc : ∀ z ∈ U, f z ∉ critVal P) : DifferentiableOn ℂ g U := by
  intro z hz
  have h1 : P.derivative.eval (g z) ≠ 0 := fun h0 => hc z hz ⟨g z, h0, h z hz⟩
  have hs := (P.hasStrictDerivAt (g z))
  -- the local inverse of `P` at `g z`
  let l := hs.localInverse (fun x => P.eval x) _ _ h1
  have hl : HasStrictDerivAt l (P.derivative.eval (g z))⁻¹ (P.eval (g z)) :=
    hs.to_localInverse h1
  have hinv : ∀ᶠ x in 𝓝 (g z), l (P.eval x) = x :=
    hs.eventually_left_inverse h1
  have hgc : ContinuousAt g z := hg.continuousAt (hU.mem_nhds hz)
  have h2 : ∀ᶠ y in 𝓝 z, g y = l (f y) := by
    filter_upwards [hgc.eventually hinv, hU.mem_nhds hz] with y hy hyU
    rw [← h y hyU, hy]
  have h3 : DifferentiableAt ℂ (fun y => l (f y)) z := by
    refine DifferentiableAt.comp z ?_ (hf.differentiableAt (hU.mem_nhds hz))
    rw [← h z hz]; exact hl.hasDerivAt.differentiableAt
  exact (h3.congr_of_eventuallyEq h2).differentiableWithinAt

/-- Existence of the lift with a prescribed value. -/
lemma exists_lift {P : ℂ[X]} {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hc : ∀ z ∈ U, f z ∉ critVal P) {z0 y0 : ℂ} (hz0 : z0 ∈ U)
    (hy0 : P.eval y0 = f z0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g z0 = y0 ∧ ∀ z ∈ U, P.eval (g z) = f z := by
  classical
  have : ContractibleSpace U := hconv.contractibleSpace ⟨z0, hz0⟩
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := P.isCoveringMapOn_eval.existsUnique_continuousMap_lifts
    (⟨U.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩ : C(U, ℂ))
    (a₀ := ⟨z0, hz0⟩) (e₀ := y0) hy0 (fun a => hc a a.2)
  let g : ℂ → ℂ := fun z => if hz : z ∈ U then F ⟨z, hz⟩ else 0
  have hg : ∀ (z : ℂ) (hz : z ∈ U), g z = F ⟨z, hz⟩ := fun z hz => by simp only [g, hz, dite_true]
  have hgP : ∀ z ∈ U, P.eval (g z) = f z := fun z hz => by
    rw [hg z hz]; exact congrFun hF ⟨z, hz⟩
  have hgc : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert! map_continuous F
    ext z
    exact hg z z.2
  exact ⟨g, diff_of_lift hU hf hgc hgP hc, by rw [hg z0 hz0, hF0], hgP⟩

/-- Two continuous lifts that agree at one point agree on a preconnected set. -/
lemma lift_unique {P : ℂ[X]} {U : Set ℂ} (hU : IsPreconnected U) {f g h : ℂ → ℂ}
    (hg : ContinuousOn g U) (hh : ContinuousOn h U) (h1 : ∀ z ∈ U, P.eval (g z) = f z)
    (h2 : ∀ z ∈ U, P.eval (h z) = f z) (hc : ∀ z ∈ U, f z ∉ critVal P) {z0 : ℂ} (hz0 : z0 ∈ U)
    (h0 : g z0 = h z0) : EqOn g h U := by
  have hcov := P.isCoveringMapOn_eval.isCoveringMap_restrictPreimage
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  let S := P.eval ⁻¹' (critVal P)ᶜ
  let G : U → S := fun z => ⟨g z, by change P.eval (g z) ∈ (critVal P)ᶜ; rw [h1 z z.2]; exact hc z z.2⟩
  let H : U → S := fun z => ⟨h z, by change P.eval (h z) ∈ (critVal P)ᶜ; rw [h2 z z.2]; exact hc z z.2⟩
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _
  have hH : Continuous H := (continuousOn_iff_continuous_domRestrict.1 hh).subtype_mk _
  have he : G = H := hcov.eq_of_comp_eq hG hH (by
    funext z
    apply Subtype.ext
    change P.eval (g z) = P.eval (h z)
    rw [h1 z z.2, h2 z z.2]) ⟨z0, hz0⟩ (Subtype.ext h0)
  intro z hz
  exact congrArg Subtype.val (congrFun he ⟨z, hz⟩)

/-- Forward orbits of the critical points. -/
def postcrit (P : ℂ[X]) : Set ℂ :=
  {z | ∃ (k : ℂ) (n : ℕ), P.derivative.eval k = 0 ∧ z = (fun x => P.eval x)^[n + 1] k}

lemma critVal_sub (P : ℂ[X]) : critVal P ⊆ postcrit P := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, 0, hk, by simp⟩

lemma postcrit_eval {P : ℂ[X]} {z : ℂ} (h : z ∈ postcrit P) : P.eval z ∈ postcrit P := by
  obtain ⟨k, n, hk, rfl⟩ := h
  exact ⟨k, n + 1, hk, by rw [Function.iterate_succ_apply' _ (n + 1)]⟩

lemma postcrit_iter {P : ℂ[X]} {z : ℂ} (h : z ∈ postcrit P) (n : ℕ) :
    (fun x => P.eval x)^[n] z ∈ postcrit P := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact postcrit_eval ih

/-- An inverse branch of `P^n` on a convex open set that avoids the postcritical set. -/
lemma exists_inverse_branch {P : ℂ[X]} {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hc : ∀ z ∈ U, z ∉ postcrit P) {z0 : ℂ} (hz0 : z0 ∈ U) (n : ℕ) :
    ∀ y0 : ℂ, (fun x => P.eval x)^[n] y0 = z0 →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g z0 = y0 ∧
      ∀ z ∈ U, (fun x => P.eval x)^[n] (g z) = z := by
  induction n with
  | zero => intro y0 hy; exact ⟨id, differentiableOn_id, by simpa using hy.symm, by simp⟩
  | succ n ih =>
    intro y0 hy
    rw [Function.iterate_succ_apply] at hy
    obtain ⟨g, hg, hg0, hgP⟩ := ih _ hy
    obtain ⟨G, hG, hG0, hGP⟩ := exists_lift (P := P) hU hconv hg (fun z hz hcv => by
      refine hc z hz ?_
      rw [← hgP z hz]
      exact postcrit_iter (critVal_sub P hcv) n) hz0 (y0 := y0) hg0.symm
    exact ⟨G, hG, hG0, fun z hz => by rw [Function.iterate_succ_apply, hGP z hz, hgP z hz]⟩

/-- Two continuous inverse branches of `P^n` along a map `f` that agree at one point agree. -/
lemma branch_unique {P : ℂ[X]} {U : Set ℂ} (hU : IsPreconnected U) {f : ℂ → ℂ}
    (hc : ∀ z ∈ U, f z ∉ postcrit P) {z0 : ℂ} (hz0 : z0 ∈ U) (n : ℕ) :
    ∀ g h : ℂ → ℂ, ContinuousOn g U → ContinuousOn h U →
      (∀ z ∈ U, (fun x => P.eval x)^[n] (g z) = f z) →
      (∀ z ∈ U, (fun x => P.eval x)^[n] (h z) = f z) → g z0 = h z0 → EqOn g h U := by
  induction n with
  | zero => intro g h _ _ h1 h2 _ z hz; exact (h1 z hz).trans (h2 z hz).symm
  | succ n ih =>
    intro g h hg hh h1 h2 h0
    have hgP : ContinuousOn (fun z => P.eval (g z)) U := P.continuous.comp_continuousOn hg
    have hhP : ContinuousOn (fun z => P.eval (h z)) U := P.continuous.comp_continuousOn hh
    have he := ih (fun z => P.eval (g z)) (fun z => P.eval (h z)) hgP hhP
      (fun z hz => by rw [← h1 z hz, Function.iterate_succ_apply])
      (fun z hz => by rw [← h2 z hz, Function.iterate_succ_apply]) (by simp only [h0])
    refine lift_unique (P := P) hU hg hh (f := fun z => P.eval (g z)) (fun z _ => rfl)
      (fun z hz => (he hz).symm) (fun z hz hcv => hc z hz ?_) hz0 h0
    rw [← h1 z hz, Function.iterate_succ_apply]
    exact postcrit_iter (critVal_sub P hcv) n

end WidomJulia

#print axioms WidomJulia.exists_inverse_branch
#print axioms WidomJulia.branch_unique
