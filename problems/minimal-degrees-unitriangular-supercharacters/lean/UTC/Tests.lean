import UTC.Defs
/-! Small tests of the combinatorial definitions (evaluation only, nothing here is used in a proof). -/
namespace UTC
variable {n : ℕ}

/-- partition from a list of block numbers -/
def ofBlocks (l : List ℕ) : SetPartition l.length :=
  haveI : DecidableRel ⇑(Setoid.ker fun i : Fin l.length => l.get i) := fun a b =>
    decEq (l.get a) (l.get b)
  Finpartition.ofSetoid (Setoid.ker fun i : Fin l.length => l.get i)

instance (Λ : SetPartition n) (k : ℕ) (c : List (Fin n)) : Decidable (IsKChain Λ k c) :=
  decidable_of_iff (1 ≤ k ∧ c.length = k + 3 ∧ c.Pairwise (· < ·) ∧
    ∀ j : Fin c.length, ∀ h : j.1 + 2 < c.length, IsArc Λ (c.get ⟨j.1, by omega⟩) (c.get ⟨j.1 + 2, h⟩))
    ⟨fun ⟨a, b, c, h⟩ => ⟨a, b, c, fun j hj => h ⟨j, by omega⟩ hj⟩,
     fun ⟨a, b, c, h⟩ => ⟨a, b, c, fun j hj => h j.1 hj⟩⟩

/-- all maximal chains, by brute force over the increasing lists -/
def maxChains (Λ : SetPartition n) : List (List ℕ) :=
  let all := (List.finRange n).sublists
  let ch := all.filter fun c => IsKChain Λ (c.length - 3) c
  (ch.filter fun c => ∀ c' ∈ ch, c'.length = c.length + 1 → ¬ c <:+: c').map (·.map (·.1 + 1))

def showP (Λ : SetPartition n) :=
  ((List.finRange n ×ˢ List.finRange n).filter (· ∈ arcs Λ) |>.map fun p => (p.1.1+1, p.2.1+1),
   (List.finRange n ×ˢ List.finRange n).filter (· ∈ Cr Λ) |>.map fun p => (p.1.1+1, p.2.1+1),
   d Λ, (cN Λ).card, maxChains Λ)

-- Source Example 2.1: arcs 13 25 36 47, Cr 12 23 24 34, three maximal chains
#eval showP (ofBlocks [1,2,1,3,2,1,3])
-- Source Example 2.14: d = 12, smallest degree q^6
#eval showP (ofBlocks [1,2,3,1,2,1,3,2,1])
-- Source Example 5.4: smallest degree q^5
#eval showP (ofBlocks [1,2,3,1,1,2,3,1])
-- 3-crossing 14 25 36
#eval showP (ofBlocks [1,2,3,1,2,3])
end UTC
