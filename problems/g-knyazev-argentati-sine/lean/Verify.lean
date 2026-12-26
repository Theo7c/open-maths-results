import RitzK3Solution

-- The registry file, unchanged except for the namespace name (its `sorry` is the open problem).
namespace RegOrig

open Matrix

/-- The eigenvalues of a Hermitian matrix in decreasing order, with multiplicity. -/
noncomputable def eigs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) : List ℝ :=
  ((Finset.univ.val.map hB.eigenvalues).sort (· ≤ ·)).reverse

/-- The sines of the principal angles between the ranges of `X` and `Y`, in decreasing order. -/
noncomputable def sines {d k : ℕ} (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) : List ℝ :=
  ((Finset.univ.val.map hM.eigenvalues).sort (· ≤ ·)).map fun μ => Real.sqrt (1 - μ)

/-- The sum of the `m` largest entries of a list of reals. -/
noncomputable def topSum (l : List ℝ) (m : ℕ) : ℝ :=
  (((l : Multiset ℝ).sort (· ≤ ·)).reverse.take m).sum

/-- The spectral spread `sⱼ = λⱼ(A) - λ_{d-j+1}(A)` for `1 ≤ j ≤ d/2`, `0` otherwise. -/
noncomputable def spread {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ) : ℝ :=
  if 1 ≤ j ∧ 2 * j ≤ d then (eigs A hA).getD (j - 1) 0 - (eigs A hA).getD (d - j) 0 else 0

/-- The Knyazev–Argentati sine bound for the changes in Ritz values. (A proof of the negation
answers the question too.) -/
theorem main : ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k,
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  sorry

end RegOrig

open OMA.S_g_knyazev_argentati_sine OMA.S_g_knyazev_argentati_sine.K3 Matrix

-- Our definitions are the registry's.
example : @RegOrig.eigs = @eigs := rfl
example : @RegOrig.sines = @sines := rfl
example : @RegOrig.topSum = @topSum := rfl
example : @RegOrig.spread = @spread := rfl
example : type_of% RegOrig.main = RegistryStatement := rfl

/-- The registry's `main` with `k := 3`, stated with the registry's own definitions. -/
theorem registry_main_at_three : type_of% (fun d => RegOrig.main d 3) := registryK3_proved

#check @registry_main_at_three
#print axioms multipliersExist_proved
#print axioms registryK3_proved
#print axioms registry_main_at_three
