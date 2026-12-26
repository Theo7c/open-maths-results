/-
PARTIAL: `k = 3` only. The registry entry asks for every `k`; this does not settle it.
-/
import RitzK3.CoreBothC
import RitzK3.LinksB
import RitzK3.Multipliers

namespace OMA.S_g_knyazev_argentati_sine.K3

/-- **The k = 3 case of the registry statement**, for every `d` and every `m ≤ 3`. PARTIAL. -/
theorem registryK3_proved : RegistryK3 :=
  registryK3_of_links subsetBound_three_one_proved subsetBound_three_two_proved
    reductionToSix_proved extremiserExists_proved multipliersExist_proved coreImpossible_proved

end OMA.S_g_knyazev_argentati_sine.K3
