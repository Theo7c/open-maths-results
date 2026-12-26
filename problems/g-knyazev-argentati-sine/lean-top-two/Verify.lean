import RitzTopTwo

-- `RitzTopTwo` imports the registry statement file, so `eigs`, `sines`, `topSum` and `spread`
-- are the registry's own definitions.

namespace OMA.S_g_knyazev_argentati_sine

open Matrix

/-- The registry's statement, in its own text, with the one extra hypothesis `m ≤ 2`. -/
theorem registry_top_two_restated : ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k, m ≤ 2 →
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  Endpoint.Three.registry_le_two

/-- The registry statement with the extra condition `m ≤ n`. -/
def RegistryUpTo (n : ℕ) : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k, m ≤ n →
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

-- `RegistryStatement` is the proposition of the registry's `main`. Only the type of `main` is used.
example : (type_of% @OMA.S_g_knyazev_argentati_sine.main) = RegistryStatement := rfl

/-- The registry statement is exactly the conjunction of all the truncations. -/
theorem registry_iff_all_upTo : RegistryStatement ↔ ∀ n, RegistryUpTo n :=
  ⟨fun h _ d k A X Y hA hX hY hM hXX hYY m hm _ => h d k A X Y hA hX hY hM hXX hYY m hm,
   fun h d k A X Y hA hX hY hM hXX hYY m hm => h m d k A X Y hA hX hY hM hXX hYY m hm le_rfl⟩

/-- The truncation at `2` holds. -/
theorem registryUpTo_two : RegistryUpTo 2 := Endpoint.Three.registry_le_two

end OMA.S_g_knyazev_argentati_sine

#check @OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_le_two
#check @OMA.S_g_knyazev_argentati_sine.registry_top_two_restated
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_le_two
#print axioms OMA.S_g_knyazev_argentati_sine.registry_top_two_restated
#print axioms OMA.S_g_knyazev_argentati_sine.registry_iff_all_upTo
#print axioms OMA.S_g_knyazev_argentati_sine.registryUpTo_two

-- For comparison: the registry's open statement, for every `m <= k`.
#check @OMA.S_g_knyazev_argentati_sine.main
