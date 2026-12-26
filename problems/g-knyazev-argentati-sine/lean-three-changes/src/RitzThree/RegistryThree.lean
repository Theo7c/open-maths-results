import RitzThree.AlternatingAll
import RitzThree.RegistryFour
import RitzK3.Final

/-!
The registry inequality for `m ≤ 3`, every `k` and every `d`, no hypothesis left.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-- Three changes, every sign pattern. -/
theorem three_all (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    |change hX hY i| + |change hX hY j| + |change hX hY l| ≤ rhs hA hM 3 := by
  obtain ⟨s, hs, h1⟩ := abs_sign (change hX hY i)
  obtain ⟨t, ht, h2⟩ := abs_sign (change hX hY j)
  obtain ⟨u, hu, h4⟩ := abs_sign (change hX hY l)
  rw [h1, h2, h4]
  by_cases h : s = t ∨ t = u
  · exact one_switch A X Y hA hX hY hM hXX hYY i j l hij hjl s t u hs ht hu h
  · obtain ⟨h5, h6⟩ := abs_le.1 (mid_alt h3 A X Y hA hX hY hM hXX hYY i j l hij hjl)
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inl rfl) h
    · linarith
    · exact absurd (Or.inr rfl) h
    · exact absurd (Or.inr rfl) h
    · linarith
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inl rfl) h

theorem subset_three (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (S : Finset (Fin k)) (hS : S.card ≤ 3) : ∑ i ∈ S, |change hX hY i| ≤ rhs hA hM S.card := by
  classical
  rcases Nat.lt_or_ge S.card 3 with h | h
  · exact subset_le_two A X Y hA hX hY hM hXX hYY S (by omega)
  have hc : S.card = 3 := le_antisymm hS h
  have key : ∀ i j l : Fin k, i < j → j < l →
      |change hX hY i| + |change hX hY j| + |change hX hY l| ≤ rhs hA hM 3 := by
    intro i j l hij hjl
    exact three_all h3 A X Y hA hX hY hM hXX hYY i j l hij hjl
  rw [hc]
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
  have h1 : a ∉ ({b, c} : Finset (Fin k)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac⟩
  rw [Finset.sum_insert h1, Finset.sum_pair hbc]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h4 | h4
  · linarith [key a b c h1 h4]
  · linarith [key a c b h2 h4]
  · exact absurd ((h1.trans h4).trans h2) (lt_irrefl _)
  · linarith [key c a b h2 h1]
  · linarith [key b a c h1 h2]
  · exact absurd ((h4.trans h1).trans h2) (lt_irrefl _)
  · linarith [key b c a h4 h2]
  · linarith [key c b a h4 h1]

/-- The text of `RegistryStatement` for `m ≤ 3` and every `k`, from the case `k = 3`. -/
theorem registry_three_of (h3 : RegistryK3) (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm3 : m ≤ 3) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  have hfin : topSum ((List.finRange k).map fun i : Fin k =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
    refine topSum_map_finRange_le _ m hm _ fun I hI => ?_
    subst hI
    exact subset_three h3 A X Y hA hX hY hM hXX hYY I hm3
  refine le_of_eq_of_le (congrArg (fun s => topSum s m) ?_) hfin
  exact (congrArg (List.map _) (coe_list _)).trans List.map_map

/-- **The registry statement restricted to `m ≤ 3` and every `k`**, in the text of
`RegistryStatement`. -/
theorem registry_le_three (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm3 : m ≤ 3) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  registry_three_of registryK3_proved d k A X Y hA hX hY hM hXX hYY m hm hm3

/-- Faithfulness check: the conclusion above is the one of the recorded `RegistryStatement`
(assumed here only to compare the two texts). -/
example (h : RegistryStatement) (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  h d k A X Y hA hX hY hM hXX hYY m hm

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_le_three
