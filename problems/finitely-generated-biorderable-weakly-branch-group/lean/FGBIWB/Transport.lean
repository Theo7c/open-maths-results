import FGBIWB.Lim
import FGBIWB.Target
import BIWB7.Final

/-! # From rays to the tree -/
namespace FGBIWB
open BIWB7

theorem target_of (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) : FGStatement := by
  intro d hd
  obtain ⟨b, c, ⟨C, hC⟩, hr⟩ := limit_group h1 hF h4 hd
  let G : Subgroup (A d) := Subgroup.closure (Set.range ![odo hd, b, c])
  have hG : Subgroup.closure (Set.range fun i => β hd (![odo hd, b, c] i)) = G.map (β hd) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  refine ⟨fun i => β hd (![odo hd, b, c] i), ?_⟩
  rw [hG]
  refine ⟨?_, ?_, ?_⟩
  · exact biorderable_of_equiv (G.equivMapOfInjective (β hd) (β_injective hd))
      (biorderable_of_cone G C hC)
  · rintro ⟨n, u⟩ ⟨m, u'⟩ hpq
    change n = m at hpq
    subst hpq
    obtain ⟨g, hg, h⟩ := trans_odo hd (U := G) (Subgroup.subset_closure ⟨0, rfl⟩) n
      (ext0 hd u) (ext0 hd u')
    refine ⟨β hd g, Subgroup.mem_map_of_mem _ hg, ?_⟩
    rw [← vert_ext0 hd ⟨n, u⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
    exact vert_eq_iff.2 h.symm
  · intro n hbot
    obtain ⟨a, haG, ha1, v, hsupp⟩ := hr n
    have h1 : β hd a ∈ rist (G.map (β hd)) (vert v n) :=
      ⟨Subgroup.mem_map_of_mem _ haG, β_supp hd hsupp⟩
    have h2 : β hd a ∈ ristLevel (G.map (β hd)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (G.map (β hd)) w.1)
        ⟨vert v n, rfl⟩ h1
    rw [hbot, Subgroup.mem_bot] at h2
    exact ha1 (β_injective hd (h2.trans (map_one _).symm))

end FGBIWB
