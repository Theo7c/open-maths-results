import RitzEnd.Final
import RitzEnd.Generic
import RitzEnd.Crossing

/-! End-to-end assembly: every hypothesis of `registry_one_sign_change` discharged.
PARTIAL: full sums (m = k) with at most one sign change; not the registry statement. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix OMA.S_g_knyazev_argentati_sine.K3

theorem genericPrefixCertificate_proved : GenericPrefixCertificate :=
  genericPrefixCertificate lemma1ClassInertia formula2Counts lemma2Coordinate lemma3OneCrossing

theorem ritz_one_sign_change (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (q : ℕ) (hq : q ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfirst : ∀ i : Fin k, (i : ℕ) < q → 0 ≤ s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0))
    (hrest : ∀ i : Fin k, q ≤ (i : ℕ) → s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0) ≤ 0) :
    topSum ((List.finRange k).map fun i => |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) k ≤
      ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  registry_one_sign_change genericPrefixCertificate_proved d k A X Y hA hX hY hM hXX hYY q hq s hs
    hfirst hrest

end OMA.S_g_knyazev_argentati_sine.Endpoint

#check @OMA.S_g_knyazev_argentati_sine.Endpoint.ritz_one_sign_change
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.ritz_one_sign_change
