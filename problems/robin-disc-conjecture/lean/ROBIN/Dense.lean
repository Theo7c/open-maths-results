import ROBIN.Density
open MeasureTheory Set Metric Filter
open scoped Real ENNReal ContDiff Topology

/-! The density theorem, assembled from the lemmas of `Density.lean`. -/
namespace RobinDisc

lemma ind_memLp {E : Type*} [NormedAddCommGroup E] {Ω : Set ℂ} (mΩ : MeasurableSet Ω) {f : ℂ → E}
    (h : MemLp f 2 (volume.restrict Ω)) : MemLp (Ω.indicator f) 2 volume :=
  (memLp_indicator_iff_restrict mΩ).2 h

/-- **Density.** On a bounded open convex set, every `H¹` function is an `H¹` limit of functions that
are smooth on the whole plane. -/
theorem smooth_dense {Ω : Set ℂ} (hΩ : Dom Ω) {u : ℂ → ℝ} {g : ℂ → ℂ →L[ℝ] ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hw : IsWeakDeriv Ω u g) :
    ∃ φ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - g) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
  have mΩ := hΩ.isOpen.measurableSet
  have hu' : MemLp (Ω.indicator u) 2 volume := ind_memLp mΩ hu
  have hg' : MemLp (Ω.indicator g) 2 volume := ind_memLp mΩ hg
  obtain ⟨c, hc⟩ := hΩ.nonempty
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hΩ.isOpen c hc
  obtain ⟨s, ρ, s0, s1, slim, hρ⟩ := exists_params r0
  have ex := fun n => exists_approx hΩ r0 hr hu' hg' hw (s0 n) (s1 n) (hρ n)
  choose φ h1 h2 h3 using ex
  have t1 := moll_tendsto hu' c r s0 slim hρ
  have t2 := moll_tendsto hg' c r s0 slim hρ
  have t3 := ofReal_mul_tendsto slim hg'.ne
  have t4 := t2.add t3
  rw [add_zero] at t4
  exact ⟨φ, h1, squeeze_enn t1 h2, squeeze_enn t4 h3⟩

end RobinDisc
