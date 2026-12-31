import NEUMANN.SectorH1
/-! Conjecture 1 of the source, read literally, is false: one circular sector refutes it. -/
open MeasureTheory Set Filter RobinDisc
open scoped Real ENNReal Topology
namespace Neumann

/-- The inequality of Conjecture 1. `Ω` is a planar convex domain with `κ₁ = μ₂`, `u c` is a weak
solution of `-Δu = cu`, `∂_ν u = -1` for every `c ≠ μ₂` near `μ₂`, and `L` is the limit of
`c ∫_{∂Ω} u c` as `c → μ₂`. The claim is `½ P²/|Ω| ≤ L`. The source also describes the case of equality;
that clause is not needed, since the conjecture implies this inequality. -/
def Conjecture1 : Prop := ∀ Ω : Set ℂ, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
  kappaH Ω = muTwoH Ω → ∀ (u : ℝ → ℂ → ℝ) (L : ℝ),
    (∀ᶠ c in 𝓝[≠] muTwoH Ω, IsSolH Ω c (u c)) →
    Tendsto (fun c => c * bdryH Ω (u c)) (𝓝[≠] muTwoH Ω) (𝓝 L) →
    1/2 * (perimeter Ω ^ 2 / area Ω) ≤ L

/-- **The sector** `S = {r e^{iθ} : 0 < r < 1, |θ| < 16/27}`. It is open, convex, bounded and nonempty,
`P = 86/27`, `|S| = 16/27`, `κ₁ = μ₂ ∈ [14.44, 14.5)`, a solution `u_c` exists for every `0 < c < 14.5`,
and for every choice of solutions near `μ₂`, from both sides, from the left or from the right, the limit
of `c ∫_{∂S} u_c` exists and is the same number `L`, with `0 ≤ L < 8.3 < 8.56 < ½ P²/|S|`. -/
theorem sector_counterexample :
    IsOpen S ∧ Convex ℝ S ∧ Bornology.IsBounded S ∧ S.Nonempty ∧
    perimeter S = 86/27 ∧ area S = 16/27 ∧
    kappaH S = muTwoH S ∧ 361/25 ≤ muTwoH S ∧ muTwoH S < 29/2 ∧
    (∀ c : ℝ, 0 < c → c < 29/2 → ∃ u, IsSolH S c u) ∧
    ∃ L : ℝ, 0 ≤ L ∧ L < 83/10 ∧ 856/100 < 1/2 * (perimeter S ^ 2 / area S) ∧
      ∀ l : Filter ℝ, l ≤ 𝓝 (muTwoH S) → ∀ u : ℝ → ℂ → ℝ, (∀ᶠ c in l, IsSolH S c (u c)) →
        Tendsto (fun c => c * bdryH S (u c)) l (𝓝 L) := by
  have m1 := mu_lo
  have m2 := mu_hi
  have m0 : 0 < muTwo S := lt_of_lt_of_le (by norm_num) m1
  refine ⟨S_open, S_convex, S_bdd, ⟨_, S_ne⟩, perim_S, area_S, by rw [kaH, muH, ka_eq], by rwa [muH],
    by rwa [muH], fun c h0 hc => ?_, FR (muTwo S), FR_nonneg m0 m2.le, FR_lt m1 m2.le, ?_, ?_⟩
  · obtain ⟨u, hu, -⟩ := sol_exists h0 hc
    exact ⟨u, hu⟩
  · rw [perim_S, area_S]; norm_num
  · rw [muH]
    intro l hl u hu
    have hg : ContinuousAt SS.gR (muTwo S) :=
      (Sys.gR_cont (S := SS) SS_low).continuousAt (Iio_mem_nhds m2)
    have hF : Tendsto FR l (𝓝 (FR (muTwo S))) :=
      ((continuousAt_id.mul hg).const_add ((86/27)^2/(16/27))).tendsto.mono_left hl
    refine hF.congr' ?_
    filter_upwards [hu, hl (Ioo_mem_nhds m0 m2)] with c hc hI
    obtain ⟨v, hv, e⟩ := sol_exists hI.1 hI.2
    rw [← e, sol_unique hv hc]

/-- **Conjecture 1 is false.** -/
theorem not_conjecture1 : ¬ Conjecture1 := by
  intro H
  obtain ⟨h1, h2, h3, h4, -, -, h5, h6, h7, h8, L, -, hL, hT, hlim⟩ := sector_counterexample
  classical
  let u : ℝ → ℂ → ℝ := fun c => if h : 0 < c ∧ c < 29/2 then (h8 c h.1 h.2).choose else 0
  have hu : ∀ᶠ c in 𝓝[≠] muTwoH S, IsSolH S c (u c) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ((by norm_num : (0:ℝ) < 361/25).trans_le h6) h7)]
      with c hc
    have h : 0 < c ∧ c < 29/2 := hc
    simp only [u, dite_eq_left h]
    exact (h8 c h.1 h.2).choose_spec
  have := H S h1 h2 h3 h4 h5 u L hu (hlim _ nhdsWithin_le_nhds u hu)
  linarith

end Neumann
#print axioms Neumann.sector_counterexample
#print axioms Neumann.not_conjecture1
