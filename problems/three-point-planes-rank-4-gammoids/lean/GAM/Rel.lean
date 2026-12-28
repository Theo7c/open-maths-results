import Mathlib

/-! # Vectors given by relations: `ℝ^V` modulo the span of a family of relations. -/

namespace GAM
open Submodule

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- The relation space. -/
abbrev rel (ρ : ι → V → ℝ) : Submodule ℝ (V → ℝ) := span ℝ (Set.range ρ)

/-- The vector of `z`: the unit vector modulo the relations. -/
def vec (ρ : ι → V → ℝ) (z : V) : (V → ℝ) ⧸ rel ρ := (rel ρ).mkQ (Pi.single z 1)

theorem mkQ_eq (ρ : ι → V → ℝ) (c : V → ℝ) : (rel ρ).mkQ c = ∑ z, c z • vec ρ z := by
  conv_lhs => rw [← Finset.univ_sum_single c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [vec, ← map_smul]
  congr 1
  ext w
  by_cases h : w = z
  · subst h; simp
  · simp [h]

theorem mem_rel_iff (ρ : ι → V → ℝ) (c : V → ℝ) : c ∈ rel ρ ↔ ∑ z, c z • vec ρ z = 0 := by
  rw [← mkQ_eq]; simp

theorem indepOn_iff (ρ : ι → V → ℝ) (B : Finset V) :
    LinearIndepOn ℝ (vec ρ) (B : Set V) ↔ ∀ c ∈ rel ρ, (∀ z ∉ B, c z = 0) → c = 0 := by
  rw [linearIndepOn_finset_iff]
  constructor
  · intro h c hc hB
    rw [mem_rel_iff, ← Finset.sum_subset (Finset.subset_univ B)
      (fun z _ hz => by rw [hB z hz, zero_smul])] at hc
    ext z
    by_cases hz : z ∈ B
    · exact h c hc z hz
    · exact hB z hz
  · intro h g hg z hz
    have := h (fun z => if z ∈ B then g z else 0) (by
      rw [mem_rel_iff, ← hg, ← Finset.sum_subset (Finset.subset_univ B)
        (fun z _ hz => by simp [hz])]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]) (fun z hz => by simp [hz])
    simpa [hz] using congrFun this z

/-- The rows `x u`, `u ∈ U`, as a family of relations. -/
def rows (x : V → V → ℝ) (U : Finset V) : U → V → ℝ := fun u => x u

theorem mem_rows (x : V → V → ℝ) (U : Finset V) (c : V → ℝ) :
    c ∈ rel (rows x U) ↔ ∃ a : V → ℝ, ∀ z, c z = ∑ u ∈ U, a u * x u z := by
  rw [rel, Submodule.mem_span_range_iff_exists_fun ℝ]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun u => if h : u ∈ U then a ⟨u, h⟩ else 0, fun z => ?_⟩
    rw [← Finset.sum_coe_sort U, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [rows]
  · rintro ⟨a, ha⟩
    refine ⟨fun u => a u, ?_⟩
    ext z
    rw [ha, ← Finset.sum_coe_sort U, Finset.sum_apply]
    rfl

end GAM
