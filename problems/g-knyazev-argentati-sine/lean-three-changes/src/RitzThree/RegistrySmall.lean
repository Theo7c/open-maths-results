import RitzEnd.Assembled
import RitzThree.SameSign
import RitzThree.Pair

/-!
The registry inequality for `m ≤ 2`, every `k` and every `d`, with no remaining hypothesis.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-- The reflection certificate, proved in `RitzEnd`. -/
theorem principalCertP_proved : PrincipalCertP :=
  principalCert_of_generic (genericCertP_of genericPrefixCertificate_proved)

theorem abs_add_abs_le (x y B : ℝ) (h1 : |x + y| ≤ B) (h2 : |x - y| ≤ B) : |x| + |y| ≤ B := by
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  obtain ⟨h5, h6⟩ := abs_le.1 h2
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rcases abs_cases y with ⟨hy, -⟩ | ⟨hy, -⟩ <;>
    rw [hx, hy] <;> linarith

theorem subset_le_two {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (S : Finset (Fin k)) (hS : S.card ≤ 2) : ∑ i ∈ S, |change hX hY i| ≤ rhs hA hM S.card := by
  classical
  have hsame := same_sign_partial A X Y hA hX hY hM hXX hYY S
  rcases Nat.lt_or_ge S.card 2 with h | h
  · refine le_trans (le_of_eq ?_) hsame
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty, Finset.sum_empty, abs_zero]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
      rw [ha, Finset.sum_singleton, Finset.sum_singleton]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (le_antisymm hS h)
    rw [Finset.sum_pair hab] at hsame ⊢
    have hc : ({a, b} : Finset (Fin k)).card = 2 := Finset.card_pair hab
    rw [hc] at hsame ⊢
    exact abs_add_abs_le _ _ _ hsame
      (pair_bound principalCertP_proved A X Y hA hX hY hM hXX hYY a b hab)

/-- The registry inequality for `m ≤ 2`, with the index `i` in `Fin k`. -/
theorem registry_le_two_fin (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm2 : m ≤ 2) :
    topSum ((List.finRange k).map fun i : Fin k =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  refine topSum_map_finRange_le _ m hm _ fun I hI => ?_
  subst hI
  exact subset_le_two A X Y hA hX hY hM hXX hYY I hm2

theorem coe_list {k : ℕ} : ∀ l : List (Fin k),
    (l >>= fun a => (pure a.val : List ℕ)) = l.map Fin.val
  | [] => rfl
  | a :: t => congrArg (fun s => a.val :: s) (coe_list t)

/-- **The registry statement restricted to `m ≤ 2`**, in the text of `RegistryStatement`. There Lean
reads the indices as natural numbers; the list of values is the same. -/
theorem registry_le_two (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm2 : m ≤ 2) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  refine le_of_eq_of_le (congrArg (fun s => topSum s m) ?_)
    (registry_le_two_fin d k A X Y hA hX hY hM hXX hYY m hm hm2)
  exact (congrArg (List.map _) (coe_list _)).trans List.map_map

/-- Faithfulness check: `registry_le_two` has the conclusion of the recorded `RegistryStatement`
(assumed here only to compare the two texts). -/
example (h : RegistryStatement) (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  h d k A X Y hA hX hY hM hXX hYY m hm

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.principalCertP_proved
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_le_two
