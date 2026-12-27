import TwoCapSphere
import TwoCapBounds

/-! From bounds on the `N × n` sphere cells of the program to the exclusion of `K`. -/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

noncomputable section
namespace TwoCap
open TStar

lemma inner_neg_abs (θ u : E3) : |⟪-θ, u⟫| = |⟪θ, u⟫| := by rw [inner_neg_left, abs_neg]

lemma allowed_neg (D : ℝ) (u0 u1 θ : E3) : allowed D u0 u1 (-θ) = allowed D u0 u1 θ := by
  unfold allowed; simp only [inner_neg_abs]

lemma Phi_neg (lam D : ℝ) (u0 u1 : E3) (q) (θ : E3) (p : ℝ) :
    Phi lam D u0 u1 q (-θ) p = Phi lam D u0 u1 q θ p := by
  unfold Phi
  refine intervalIntegral.integral_congr fun r _ => ?_
  have : g lam D u0 u1 q (r • -θ) = g lam D u0 u1 q (r • θ) := by
    unfold g half
    simp only [indicator, mem_ofPred_eq, smul_neg, inner_neg_abs]
    congr 1
    simp [quad]
  rw [this]

section Mesh
variable (N n : ℕ)

/-- open mesh cell `(i,j)` -/
def mcell (k : ℕ × ℕ) : Set (sphere (0 : E3) 1) :=
  scell (k.1 / N) ((k.1 + 1) / N) (Real.pi * (k.2 / n)) (Real.pi * ((k.2 + 1) / n))

/-- the antipodal cell -/
def mcell' (k : ℕ × ℕ) : Set (sphere (0 : E3) 1) :=
  scell (-((k.1 + 1) / N)) (-(k.1 / N)) (Real.pi - Real.pi * ((k.2 + 1) / n))
    (Real.pi - Real.pi * (k.2 / n))

variable {N n}

lemma mem_mcell' {k : ℕ × ℕ} {θ : sphere (0 : E3) 1} : θ ∈ mcell' N n k ↔ -θ ∈ mcell N n k := by
  simp only [mcell, mcell', scell, mem_ofPred_eq, coe_neg_sphere, PiLp.neg_apply, neg_sq,
    Real.cos_pi_sub]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma mesh_ends (hn : 0 < n) {j : ℕ} (hj : j < n) :
    0 ≤ Real.pi * ((j : ℝ) / n) ∧ Real.pi * ((j : ℝ) / n) ≤ Real.pi * ((j + 1 : ℝ) / n) ∧
      Real.pi * ((j + 1 : ℝ) / n) ≤ Real.pi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  refine ⟨by positivity, ?_, ?_⟩
  · gcongr; linarith
  · have : ((j : ℝ) + 1) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hj)
    nlinarith

lemma sigma_mcell (hN : 0 < N) (hn : 0 < n) {k : ℕ × ℕ} (h1 : k.1 < N) (h2 : k.2 < n) :
    sigma.real (mcell N n k) = 2 * Real.pi / (N * n) ∧
      sigma.real (mcell' N n k) = 2 * Real.pi / (N * n) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a1, a2, a3⟩ := mesh_ends hn h2
  have b1 : (0 : ℝ) ≤ k.1 / N := by positivity
  have b2 : ((k.1 : ℝ) + 1) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast h1)
  have b3 : (k.1 : ℝ) / N ≤ (k.1 + 1) / N := by gcongr; linarith
  constructor
  · rw [mcell, sigma_scell (by linarith) b3 b2 a1 a2 a3]; field_simp; ring
  · rw [mcell', sigma_scell (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)]
    field_simp; ring

lemma mcell_pos (hN : 0 < N) {k : ℕ × ℕ} {θ : sphere (0 : E3) 1} (h : θ ∈ mcell N n k) :
    0 < (θ : E3) 2 := lt_of_le_of_lt (by positivity) h.1

lemma mcell_inj (hN : 0 < N) (hn : 0 < n) {k k' : ℕ × ℕ} (h2 : k.2 < n) (h2' : k'.2 < n)
    {θ : sphere (0 : E3) 1} (h : θ ∈ mcell N n k) (h' : θ ∈ mcell N n k') : k = k' := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key1 : ∀ {k k' : ℕ × ℕ}, θ ∈ mcell N n k → θ ∈ mcell N n k' → k.1 ≤ k'.1 := by
    intro k k' h h'
    have := h.1.trans h'.2.1
    rw [div_lt_div_iff_of_pos_right hN'] at this
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have key2 : ∀ {k k' : ℕ × ℕ}, k.2 < n → k'.2 < n → θ ∈ mcell N n k → θ ∈ mcell N n k' →
      k'.2 ≤ k.2 := by
    intro k k' hk hk' h h'
    by_contra hc
    have hs := Real.sqrt_nonneg ((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2)
    have h3 := h.2.2.1.trans h'.2.2.2
    have h4 : Real.pi * ((k.2 + 1 : ℝ) / n) ≤ Real.pi * ((k'.2 : ℝ) / n) := by
      have : ((k.2 : ℝ) + 1) ≤ k'.2 := by exact_mod_cast not_le.1 hc
      gcongr
    have h5 := Real.cos_le_cos_of_nonneg_of_le_pi
      ((mesh_ends hn hk).1.trans (mesh_ends hn hk).2.1)
      ((mesh_ends hn hk').2.1.trans (mesh_ends hn hk').2.2) h4
    exact absurd (mul_le_mul_of_nonneg_right h5 hs) (not_le.2 h3)
  exact Prod.ext (le_antisymm (key1 h h') (key1 h' h)) (le_antisymm (key2 h2' h2 h' h) (key2 h2 h2' h h'))

/-- **Mesh theorem.** Bounds `c i j` on the closed cells with `0 ≤ z`, whose sum is small enough,
exclude every `K` with these `lam, D, t`. -/
theorem mesh_exclude {lam D t : ℝ} {q : Fin 3 → Fin 3 → ℝ} (hlam : 0 < lam) (hD : 1 < D)
    (htr : ∑ i, q i i = 0) (hN : 0 < N) (hn : 0 < n) (c : ℕ × ℕ → ℝ)
    (hb : ∀ k : ℕ × ℕ, k.1 < N → k.2 < n → ∀ θ : E3, ‖θ‖ = 1 → (k.1 : ℝ) / N ≤ θ 2 →
      θ 2 ≤ (k.1 + 1) / N →
      Real.cos (Real.pi * ((k.2 + 1) / n)) * √(θ 0 ^ 2 + θ 1 ^ 2) ≤ θ 0 →
      θ 0 ≤ Real.cos (Real.pi * (k.2 / n)) * √(θ 0 ^ 2 + θ 1 ^ 2) →
      ∀ p ∈ allowed D e3 (uu t) θ, Phi lam D e3 (uu t) q θ p ≤ c k)
    (hlt : 4 * Real.pi / (N * n) * ∑ k ∈ Finset.range N ×ˢ Finset.range n, c k <
      Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0) :
    ¬ ∃ (K : Set E3) (v : ℝ), Setting K lam D v e3 (uu t) := by
  let I := Finset.range N ×ˢ Finset.range n
  have hI : ∀ k ∈ I, k.1 < N ∧ k.2 < n := fun k hk => by simpa [I] using hk
  let E : ℕ × ℕ → Set (sphere (0 : E3) 1) := fun k => mcell N n k ∪ mcell' N n k
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (measurableSet_scell _ _ _ _).union (measurableSet_scell _ _ _ _)
  have hE : ∀ k ∈ I, sigma.real (E k) = 4 * Real.pi / (N * n) := by
    intro k hk
    obtain ⟨h1, h2⟩ := sigma_mcell hN hn (hI k hk).1 (hI k hk).2
    have hd : Disjoint (mcell N n k) (mcell' N n k) := by
      rw [Set.disjoint_left]; intro θ a b
      have a' := mcell_pos hN a
      have b' := mcell_pos hN (mem_mcell'.1 b)
      rw [coe_neg_sphere, PiLp.neg_apply] at b'
      linarith
    rw [measureReal_union hd (measurableSet_scell _ _ _ _), h1, h2]; ring
  have hinj : ∀ k ∈ I, ∀ k' ∈ I, ∀ θ, θ ∈ E k → θ ∈ E k' → k = k' := by
    intro k hk k' hk' θ h h'
    have i1 := (hI k hk).2
    have i2 := (hI k' hk').2
    rcases h with h | h <;> rcases h' with h' | h'
    · exact mcell_inj hN hn i1 i2 h h'
    · have a := mcell_pos hN h
      have b := mcell_pos hN (mem_mcell'.1 h')
      rw [coe_neg_sphere, PiLp.neg_apply] at b
      linarith
    · have a := mcell_pos hN h'
      have b := mcell_pos hN (mem_mcell'.1 h)
      rw [coe_neg_sphere, PiLp.neg_apply] at b
      linarith
    · exact mcell_inj hN hn i1 i2 (mem_mcell'.1 h) (mem_mcell'.1 h')
  let U : Set (sphere (0 : E3) 1) := ⋃ k ∈ I, E k
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ => hEm k
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hU : sigma.real U = 4 * Real.pi := by
    rw [measureReal_biUnion_finset (fun k hk k' hk' hne => by
      simp only [Function.onFun]
      rw [Set.disjoint_left]; exact fun θ a b => hne (hinj k hk k' hk' θ a b)) (fun k _ => hEm k),
      Finset.sum_congr rfl hE, Finset.sum_const, Finset.card_product, Finset.card_range,
      Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp
  have hUc : sigma.real Uᶜ = 0 := by
    rw [measureReal_compl hUm, hU, sigma_mass, sub_self]
  let M : sphere (0 : E3) 1 → ℝ := fun θ =>
    (∑ k ∈ I, (E k).indicator (fun _ => c k) θ) + Uᶜ.indicator (fun _ => bd D q) θ
  have hi1 : ∀ k ∈ I, Integrable ((E k).indicator fun _ => c k) sigma := fun k _ =>
    (integrable_const _).indicator (hEm k)
  have hi2 : Integrable (Uᶜ.indicator fun _ => bd D q) sigma := (integrable_const _).indicator hUm.compl
  have hM : Integrable M sigma := (integrable_finsetSum _ hi1).add hi2
  refine theorem_one_majorant hlam hD htr hM ?_ ?_
  · intro θ p hp
    have hθ : ‖(θ : E3)‖ = 1 := by simp
    by_cases hθU : θ ∈ U
    · obtain ⟨k, hk, hkE⟩ : ∃ k ∈ I, θ ∈ E k := by simpa [U] using hθU
      have e : M θ = c k := by
        simp only [M]
        rw [indicator_of_notMem (show θ ∉ Uᶜ from not_not.2 hθU), add_zero, Finset.sum_eq_single_of_mem k hk,
          indicator_of_mem hkE]
        intro k' hk' hne
        exact indicator_of_notMem (fun h => hne (hinj k' hk' k hk θ h hkE)) _
      rw [e]
      rcases hkE with h | h
      · exact hb k (hI k hk).1 (hI k hk).2 θ hθ h.1.le h.2.1.le h.2.2.1.le h.2.2.2.le p hp
      · have h' := mem_mcell'.1 h
        rw [← Phi_neg]
        exact hb k (hI k hk).1 (hI k hk).2 (-(θ : E3)) (by simp) h'.1.le h'.2.1.le
          h'.2.2.1.le h'.2.2.2.le p (by rwa [allowed_neg])
    · have e : M θ = bd D q := by
        simp only [M]
        rw [indicator_of_mem (show θ ∈ Uᶜ from hθU), Finset.sum_eq_zero, zero_add]
        intro k hk
        exact indicator_of_notMem (fun h => hθU (mem_biUnion hk h)) _
      rw [e]
      obtain ⟨_, h1⟩ := sphere_facts (u1 := uu t) hD (norm_uu t) θ
      exact (le_abs_self _).trans (Phi_bound hθ (h1.trans hp.1) hp.2.1)
  · refine lt_of_eq_of_lt ?_ hlt
    simp only [M]
    rw [integral_add (integrable_finsetSum _ hi1) hi2, integral_finsetSum _ hi1,
      integral_indicator_const _ hUm.compl, hUc, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_indicator_const _ (hEm k), hE k hk, smul_eq_mul]

end Mesh
end TwoCap
