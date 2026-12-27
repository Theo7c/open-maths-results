import S56.Lemma61

/-!
# Section 6
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly

/-- **Section 6** from Sections 1 and 3. -/
theorem sec6 (hs : Sec1Kernels) (h3 : Sec3) : Sec6 := by
  intro δ T hδ hT
  refine ⟨lemma61 hs h3 hδ hT, fun L hL => ?_⟩
  obtain ⟨R, hR⟩ := lemma62 (Ker.of hs) h3 hδ hT
  exact (Ker.of hs).series hδ.1 hδ.2.1 hR hL

end AIM397.S56
