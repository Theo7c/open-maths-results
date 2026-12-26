import RitzEnd.Extend

/-!
The registry inequality at `m = k`, for every `k` and `d`, when the changes in the registry's order
change sign at most once. Conditional on the generic certificate `GenericPrefixCertificate`.

PARTIAL: this is not the registry statement. The levels `m < k` in general and the other sign
patterns are not covered.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## Links 7 and 8 in the shared statements -/

theorem reflect_eq_reflP {k p : ℕ} (A : Matrix (Fin k) (Fin p) ℂ) : reflect A = reflP A := by
  unfold reflect reflP projector
  rw [two_mul, two_smul]

theorem genericCertP_of (h : GenericPrefixCertificate) : GenericCertP := by
  intro d k p X Y c A hd h1p hpk hP hm hopen hA
  have h' := h X Y A c ⟨h1p, by omega, hd, hA, hP, hm, hopen⟩
  unfold PrefixCertificateData at h'
  rw [reflect_eq_reflP] at h'
  exact h'

theorem principalCertP_of (h : PrincipalPrefixCertificate) : PrincipalCertP := by
  intro d k p X Y c A h1p hpk hP hA
  have hkd : k ≤ d := by
    have := sp_isometry_le X hP.1
    exact this
  have h' := h X Y A c h1p (by omega) hkd hA hP
  unfold PrefixCertificateData at h'
  rw [reflect_eq_reflP] at h'
  exact h'

theorem section5AllAngles : Section5AllAngles := by
  intro hGen d k p X Y A c h1p hpk _ hA hP
  have h' := principalCert_of_generic (genericCertP_of hGen) X Y c A h1p (by omega) hP hA
  unfold PrefixCertificateData
  rw [reflect_eq_reflP]
  exact h'

theorem section5Corollary : Section5Corollary := by
  intro h _ d k A X Y hA hX hY hM hXX hYY p _ hpk
  exact phi_abs_le (principalCertP_of h) A X Y hA hX hY hM hXX hYY hpk.le

/-! ## The inequality at `m = k` -/

/-- Every `|Φ_p|`, `0 ≤ p ≤ k`, is at most the right side of the registry inequality. -/
theorem phi_bound (hGen : GenericPrefixCertificate) {d k p : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (hp : p ≤ k) :
    |phi (change hX hY) p| ≤ ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  phi_abs_le (principalCert_of_generic (genericCertP_of hGen)) A X Y hA hX hY hM hXX hYY hp

/-- The registry inequality at `m = k` when the changes `λᵢ(X* A X) - λᵢ(Y* A Y)`, times a sign
`s`, are nonnegative for `i < q` and nonpositive from `q` on. `q = 0` and `q = k` are the constant
signs; a zero change may be counted with either sign. -/
theorem registry_one_sign_change (hGen : GenericPrefixCertificate) (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (q : ℕ) (hq : q ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfirst : ∀ i : Fin k, (i : ℕ) < q → 0 ≤ s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0))
    (hrest : ∀ i : Fin k, q ≤ (i : ℕ) → s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0) ≤ 0) :
    topSum ((List.finRange k).map fun i => |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) k ≤
      ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def]
  refine topSum_map_finRange_le _ k le_rfl _ fun I hI => ?_
  have hI' : I = Finset.univ := Finset.eq_univ_of_card I (by rw [hI, Fintype.card_fin])
  subst hI'
  have hs1 : |s| = 1 := by
    rcases hs with h | h <;> simp [h]
  have heq : ∑ i : Fin k, |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0| =
      s * phi (change hX hY) (k - q) := by
    unfold phi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Endpoint.change hX hY i = (eigs _ hX).getD i 0 - (eigs _ hY).getD i 0 := rfl
    rw [hc, show k - (k - q) = q by omega]
    have habs : ∀ x : ℝ, |x| = |s * x| := fun x => by rw [abs_mul, hs1, one_mul]
    split_ifs with h
    · rw [habs, abs_of_nonneg (hfirst i h)]
    · rw [habs, abs_of_nonpos (hrest i (not_lt.1 h)), mul_neg]
  rw [heq]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, hs1, one_mul]
  exact phi_bound hGen A X Y hA hX hY hM hXX hYY (Nat.sub_le k q)

end

end OMA.S_g_knyazev_argentati_sine.Endpoint
