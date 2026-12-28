import DENSQ2.Defs

/-! # The few facts about `haar` that are used -/

namespace DENSQ2
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {ι : Type*} {G : ι → Type*} [∀ i, CommRing (G i)] [∀ i, TopologicalSpace (G i)] {n : ℕ}
  [∀ i, IsTopologicalRing (G i)] [∀ i, CompactSpace (G i)]

lemma haar_univ : haar G (univ : Set (Hat G n)) = 1 := by
  let _ : MeasurableSpace (Hat G n) := borel _
  have : BorelSpace (Hat G n) := ⟨rfl⟩
  exact Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Hat G n)))

lemma haar_mono {S T : Set (Hat G n)} (h : S ⊆ T) : haar G S ≤ haar G T := by
  let _ : MeasurableSpace (Hat G n) := borel _
  have : BorelSpace (Hat G n) := ⟨rfl⟩
  exact measure_mono h

lemma haar_empty : haar G (∅ : Set (Hat G n)) = 0 := by
  let _ : MeasurableSpace (Hat G n) := borel _
  have : BorelSpace (Hat G n) := ⟨rfl⟩
  exact measure_empty

lemma haar_iUnion_le (P : ℕ → Set (Hat G n)) : haar G (⋃ j, P j) ≤ ∑' j, haar G (P j) := by
  let _ : MeasurableSpace (Hat G n) := borel _
  have : BorelSpace (Hat G n) := ⟨rfl⟩
  exact measure_iUnion_le _

lemma one_le_haar_add_compl (S : Set (Hat G n)) : 1 ≤ haar G S + haar G Sᶜ := by
  rw [← haar_univ (G := G) (n := n), ← union_compl_self S]
  let _ : MeasurableSpace (Hat G n) := borel _
  have : BorelSpace (Hat G n) := ⟨rfl⟩
  exact measure_union_le _ _

lemma haar_translate (g : Hat G n) (S : Set (Hat G n)) :
    haar G ((fun x => g + x) ⁻¹' S) = haar G S := by
  let _ : MeasurableSpace (Hat G n) := borel _
  have : BorelSpace (Hat G n) := ⟨rfl⟩
  exact measure_preimage_add _ g S

/-- Disjoint open sets of equal mass `a`, `N` of them: `N a ≤ 1`. -/
lemma card_mul_haar_le {T : Type*} (F : Finset T) (S : T → Set (Hat G n)) (a : ℝ≥0∞)
    (ho : ∀ t ∈ F, IsOpen (S t)) (hd : (F : Set T).PairwiseDisjoint S)
    (ha : ∀ t ∈ F, haar G (S t) = a) : F.card * a ≤ 1 := by
  have h1 : haar G (⋃ t ∈ F, S t) = ∑ t ∈ F, haar G (S t) := by
    let _ : MeasurableSpace (Hat G n) := borel _
    have : BorelSpace (Hat G n) := ⟨rfl⟩
    exact measure_biUnion_finset hd fun t ht => (ho t ht).measurableSet
  calc (F.card : ℝ≥0∞) * a = ∑ t ∈ F, haar G (S t) := by
        rw [Finset.sum_congr rfl ha]; simp
    _ = haar G (⋃ t ∈ F, S t) := h1.symm
    _ ≤ haar G univ := haar_mono (subset_univ _)
    _ = 1 := haar_univ

end DENSQ2
