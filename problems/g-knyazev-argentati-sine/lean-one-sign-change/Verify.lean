import RitzOneSignChange

-- `RitzOneSignChange` imports the registry statement file, so these are the registry's own definitions.
open OMA.S_g_knyazev_argentati_sine OMA.R_g_knyazev_argentati_sine_R1.Endpoint Matrix

/-- The theorem restated with the registry's own definitions: the registry inequality at `m = k`,
under the extra hypothesis that the changes in Ritz values change sign at most once. -/
theorem full_sum_one_sign_change (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (q : ℕ) (hq : q ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfirst : ∀ i : Fin k, (i : ℕ) < q →
      0 ≤ s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0))
    (hrest : ∀ i : Fin k, q ≤ (i : ℕ) →
      s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0) ≤ 0) :
    topSum ((List.finRange k).map fun i =>
        |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) k ≤
      ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  ritz_one_sign_change d k A X Y hA hX hY hM hXX hYY q hq s hs hfirst hrest

#check @ritz_one_sign_change
#check @full_sum_one_sign_change
#print axioms ritz_one_sign_change
#print axioms full_sum_one_sign_change

-- For comparison: the registry's open statement, for every `m <= k` and with no sign condition.
#check @OMA.S_g_knyazev_argentati_sine.main
