/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Modified from google-deepmind/formal-conjectures, FormalConjectures/Paper/ChenChvatalConjecture.lean (PR 11244, head 7750514):
four definitions and one theorem statement copied; proofs, imports and a second theorem added. -/
import CC123.Main
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Set.Card

/-!
The Chen–Chvátal statement for metric spaces with nonzero distances 1, 2, 3.
The four definitions and the first theorem's statement are copied from google-deepmind/formal-conjectures,
pull request 11244 (`ChenChvatalConjecture.lean`), read 30 Dec 2026.
-/

namespace ChenChvatalConjecture

/-- Metric betweenness: `y` lies between `x` and `z` if `dist x y + dist y z = dist x z`. -/
def Between {X : Type*} [MetricSpace X] (x y z : X) : Prop :=
  dist x y + dist y z = dist x z

/-- The *metric line* determined by two points `u` and `v`. -/
def metricLine {X : Type*} [MetricSpace X] (u v : X) : Set X :=
  {x : X | Between x u v ∨ Between u x v ∨ Between u v x}

/-- The set of all metric lines determined by pairs of distinct points in `X`. -/
def metricLines (X : Type*) [MetricSpace X] : Set (Set X) :=
  {L : Set X | ∃ u v : X, u ≠ v ∧ L = metricLine u v}

/-- A metric space `X` has a *universal line* if some metric line equals `Set.univ`. -/
def HasUniversalLine (X : Type*) [MetricSpace X] : Prop :=
  Set.univ ∈ metricLines X

open CC123 in
theorem transfer (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]
    (hd : ∀ u v : X, u ≠ v → dist u v = 1 ∨ dist u v = 2 ∨ dist u v = 3) :
    ∃ d : X → X → ℕ, IsD d ∧ (∀ u v, metricLine u v = ↑(ln d Finset.univ u v)) ∧
      (metricLines X).ncard = L d Finset.univ := by
  obtain ⟨d, hc⟩ : ∃ d : X → X → ℕ, ∀ u v, (d u v : ℝ) = dist u v := by
    refine ⟨fun u v => ⌊dist u v⌋₊, fun u v => ?_⟩
    by_cases h : u = v
    · simp [h]
    · rcases hd u v h with h | h | h <;> simp [h]
  have hline : ∀ u v : X, metricLine u v = ↑(ln d Finset.univ u v) := by
    intro u v
    ext x
    rw [Finset.mem_coe, mem_ln]
    simp only [metricLine, Between, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    rw [dist_comm x u, dist_comm x v, ← hc u v, ← hc u x, ← hc v x]
    norm_cast
    constructor <;> rintro (h | h | h) <;> omega
  refine ⟨d, ⟨fun x => ?_, fun x y => ?_, ?_, ?_⟩, hline, ?_⟩
  · have := hc x x
    rw [dist_self] at this; exact_mod_cast this
  · have := (hc x y).trans ((dist_comm x y).trans (hc y x).symm)
    exact_mod_cast this
  · intro x y hxy
    rcases hd x y hxy with h | h | h <;> rw [← hc] at h
    · left; exact_mod_cast h
    · right; left; exact_mod_cast h
    · right; right; exact_mod_cast h
  · intro x y z
    have := dist_triangle x y z
    rw [← hc x y, ← hc y z, ← hc x z] at this
    exact_mod_cast this
  · have : metricLines X = (fun M : Finset X => (M : Set X)) '' ↑(lines d Finset.univ) := by
      ext M
      simp only [metricLines, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, lines, Finset.mem_image,
        Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨u, v, huv, rfl⟩; exact ⟨_, ⟨u, v, huv, rfl⟩, (hline u v).symm⟩
      · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩; exact ⟨u, v, huv, (hline u v).symm⟩
    rw [this, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    rfl

/-- **The Chen–Chvátal conjecture for `{1, 2, 3}`-metric spaces.** -/
theorem chen_chvatal_conjecture.variants.dist_one_two_three (X : Type*) [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X)
    (hd : ∀ u v : X, u ≠ v → dist u v = 1 ∨ dist u v = 2 ∨ dist u v = 3) :
    HasUniversalLine X ∨ Fintype.card X ≤ (metricLines X).ncard := by
  classical
  obtain ⟨d, h, hl, hn⟩ := transfer X hd
  by_cases hfew : CC123.L d Finset.univ < (Finset.univ : Finset X).card
  · left
    have h8 : (Finset.univ : Finset X).card ≤ 8 := by
      by_contra h9
      exact absurd (CC123.main h (S := Finset.univ) (by omega)) (by omega)
    obtain ⟨a, _, b, _, hab, hu⟩ := CC123.small_univ h (by simpa using hX) h8 hfew
    exact ⟨a, b, hab, by rw [hl, hu]; simp⟩
  · right
    rw [hn]; simpa using hfew

/-- The stronger part (a) of the release: from nine points on there are at least `n` lines, universal line or not. -/
theorem card_le_ncard_metricLines (X : Type*) [MetricSpace X] [Fintype X] (hX : 9 ≤ Fintype.card X)
    (hd : ∀ u v : X, u ≠ v → dist u v = 1 ∨ dist u v = 2 ∨ dist u v = 3) :
    Fintype.card X ≤ (metricLines X).ncard := by
  classical
  obtain ⟨d, h, _, hn⟩ := transfer X hd
  rw [hn]; exact CC123.main h (by simpa using hX)

end ChenChvatalConjecture
