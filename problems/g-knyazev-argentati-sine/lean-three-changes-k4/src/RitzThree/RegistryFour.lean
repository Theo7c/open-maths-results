import RitzThree.Alternating

/-!
The registry inequality for `m ≤ 3` and `k ≤ 4`, every `d`, from the case `k = 3` (`RegistryK3`).
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

theorem abs_sign (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |x| = s * x := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩

/-- Three changes, every sign pattern, when `i` is the first or `l` the last index. -/
theorem three_end (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) (hend : i.val = 0 ∨ l.val + 1 = k) :
    |change hX hY i| + |change hX hY j| + |change hX hY l| ≤ rhs hA hM 3 := by
  obtain ⟨s, hs, h1⟩ := abs_sign (change hX hY i)
  obtain ⟨t, ht, h2⟩ := abs_sign (change hX hY j)
  obtain ⟨u, hu, h4⟩ := abs_sign (change hX hY l)
  rw [h1, h2, h4]
  by_cases h : s = t ∨ t = u
  · exact one_switch A X Y hA hX hY hM hXX hYY i j l hij hjl s t u hs ht hu h
  · obtain ⟨h5, h6⟩ := abs_le.1 (alt_end h3 A X Y hA hX hY hM hXX hYY i j l hij hjl hend)
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inl rfl) h
    · linarith
    · exact absurd (Or.inr rfl) h
    · exact absurd (Or.inr rfl) h
    · linarith
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inl rfl) h

theorem subset_three_four (h3 : RegistryK3) {d k : ℕ} (hk : k ≤ 4) (A : Mat d d) (X Y : Mat d k)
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
    refine three_end h3 A X Y hA hX hY hM hXX hYY i j l hij hjl ?_
    have h1 := Fin.lt_def.1 hij
    have h2 := Fin.lt_def.1 hjl
    have h4 := l.2
    omega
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

/-- The text of `RegistryStatement` for `m ≤ 3` and `k ≤ 4`, from the case `k = 3`. -/
theorem registry_four_of (h3 : RegistryK3) (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm3 : m ≤ 3) (hk : k ≤ 4) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  have hfin : topSum ((List.finRange k).map fun i : Fin k =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
    refine topSum_map_finRange_le _ m hm _ fun I hI => ?_
    subst hI
    exact subset_three_four h3 hk A X Y hA hX hY hM hXX hYY I hm3
  refine le_of_eq_of_le (congrArg (fun s => topSum s m) ?_) hfin
  exact (congrArg (List.map _) (coe_list _)).trans List.map_map

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.three_end
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_four_of
