import Mathlib

/-! Definitions and statements for BACK (`paper-proof.md`), line by line. -/

namespace BACK

/-- A tournament on `V`: no loops, and exactly one arc between any two distinct vertices. -/
@[ext] structure Tournament (V : Type*) where
  arc : V → V → Prop
  irrefl : ∀ v, ¬ arc v v
  asymm : ∀ u v, arc u v → ¬ arc v u
  total : ∀ u v, u ≠ v → arc u v ∨ arc v u

namespace Tournament

variable {V : Type*}

/-- The backedge graph `T^σ`: for `u` before `v` in `σ`, `uv` is an edge iff `v → u`. -/
def backedge (T : Tournament V) (σ : LinearOrder V) : SimpleGraph V where
  Adj u v := (σ.lt u v ∧ T.arc v u) ∨ (σ.lt v u ∧ T.arc u v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => T.irrefl v (h.elim (·.2) (·.2))⟩

/-- The subtournament induced on `W`. -/
def induce (T : Tournament V) (W : Set V) : Tournament W where
  arc u v := T.arc u v
  irrefl v := T.irrefl v
  asymm u v := T.asymm u v
  total u v h := T.total u v (fun e => h (Subtype.ext e))

/-- `X` is a transitive set of `T`. -/
def IsTransitiveSet (T : Tournament V) (X : Set V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, T.arc u v → T.arc v w → T.arc u w

/-- `χ⃗(T) ≤ q`: `V` is partitioned into `q` (possibly empty) transitive sets. -/
def DichromaticLE (T : Tournament V) (q : ℕ) : Prop :=
  ∃ c : V → Fin q, ∀ i, T.IsTransitiveSet {v | c v = i}

/-- Isomorphism of tournaments. -/
def Iso {V' : Type*} (T : Tournament V) (T' : Tournament V') : Prop :=
  ∃ e : V ≃ V', ∀ u v, T.arc u v ↔ T'.arc (e u) (e v)

end Tournament

/-- The graph `G` on `V`, ordered by `σ`, contains `B` as an induced ordered subgraph.
`B` is an ordered graph on `Fin k`, with the natural order. -/
def ContainsOrdered {k : ℕ} (B : SimpleGraph (Fin k)) {V : Type*} (σ : LinearOrder V)
    (G : SimpleGraph V) : Prop :=
  ∃ f : Fin k → V, (∀ i j, i < j → σ.lt (f i) (f j)) ∧ ∀ i j, B.Adj i j ↔ G.Adj (f i) (f j)

/-- `T` is `B`-orderable: some `T^σ` does not contain `B`. -/
def Orderable {k : ℕ} (B : SimpleGraph (Fin k)) {V : Type*} (T : Tournament V) : Prop :=
  ∃ σ : LinearOrder V, ¬ ContainsOrdered B σ (T.backedge σ)

/-- Minimal `B`-obstruction: not `B`-orderable, but every proper subtournament is. -/
def IsMinimalObstruction {k : ℕ} (B : SimpleGraph (Fin k)) {V : Type*} (T : Tournament V) : Prop :=
  ¬ Orderable B T ∧ ∀ W : Set V, W ≠ Set.univ → Orderable B (T.induce W)

/-- Finite tournaments (up to isomorphism, every one has vertex set some `Fin n`). -/
abbrev FinTournament := Σ n : ℕ, Tournament (Fin n)

/-- Isomorphism as an equivalence relation. -/
instance isoSetoid : Setoid FinTournament where
  r S T := S.2.Iso T.2
  iseqv :=
    ⟨fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩,
     fun ⟨e, h⟩ => ⟨e.symm, fun u v => by simp [h]⟩,
     fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', fun u v => (h u v).trans (h' _ _)⟩⟩

/-- There are infinitely many pairwise non-isomorphic (finite) minimal `B`-obstructions. -/
def InfinitelyManyObstructions {k : ℕ} (B : SimpleGraph (Fin k)) : Prop :=
  {c : Quotient isoSetoid | ∃ T : FinTournament, ⟦T⟧ = c ∧ IsMinimalObstruction B T.2}.Infinite

/-- The Theorem for `B` neither complete nor empty: proved in `BACK/Main.lean`. -/
def MainStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : SimpleGraph (Fin k), B ≠ ⊤ → B ≠ ⊥ → InfinitelyManyObstructions B

/-- The first remark: large local-to-global gap. -/
def RemarkStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : SimpleGraph (Fin k), B ≠ ⊤ → B ≠ ⊥ → ∀ g : ℕ,
    ∃ (n : ℕ) (T : Tournament (Fin n)), ¬ Orderable B T ∧
      ∀ W : Finset (Fin n), W.card ≤ g → (T.induce (W : Set (Fin n))).DichromaticLE (k - 1)

/-- The complete case, which the paper cites. Proved in `BACK/Complete.lean`. -/
def CitedCompleteCase : Prop :=
  ∀ k : ℕ, 3 ≤ k → InfinitelyManyObstructions (⊤ : SimpleGraph (Fin k))

/-- The paper's full Theorem. Proved in `BACK/Complete.lean`. -/
def FullStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : SimpleGraph (Fin k), InfinitelyManyObstructions B

/-! ### Sanity checks -/

/-- `MainStatement` is about something: the graph on 3 vertices with the single edge `01`. -/
example : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ≠ ⊤ ∧
    SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ≠ ⊥ := by
  constructor <;> intro h
  · have := congrArg (fun G : SimpleGraph (Fin 3) => G.Adj 0 2) h
    simp at this
  · have := congrArg (fun G : SimpleGraph (Fin 3) => G.Adj 0 1) h
    simp at this

/-- The cyclic triangle `0 → 1 → 2 → 0`. -/
def C3 : Tournament (Fin 3) where
  arc u v := v = u + 1
  irrefl := by decide
  asymm := by decide
  total := by decide

/-- The transitive tournament on `Fin n`. -/
def TT (n : ℕ) : Tournament (Fin n) where
  arc u v := u < v
  irrefl v := lt_irrefl v
  asymm _ _ h := lt_asymm h
  total _ _ h := lt_or_gt_of_ne h

example : ¬ C3.IsTransitiveSet Set.univ := by
  intro h
  exact absurd (h 0 trivial 1 trivial 2 trivial (by simp [C3]) (by simp [C3])) (by simp [C3])

example (n : ℕ) : (TT n).IsTransitiveSet Set.univ :=
  fun _ _ _ _ _ _ h h' => lt_trans (α := Fin n) h h'

/-- In the natural order the only backedge of `C3` is `02`. -/
example : (C3.backedge inferInstance).Adj 0 2 ∧ ¬ (C3.backedge inferInstance).Adj 0 1 ∧
    ¬ (C3.backedge inferInstance).Adj 1 2 := by
  refine ⟨Or.inl ⟨(by decide : (0 : Fin 3) < 2), (by decide : (0 : Fin 3) = 2 + 1)⟩, ?_, ?_⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (by simp [C3])
    · exact absurd (show (1 : Fin 3) < 0 from h) (by decide)
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (by simp [C3])
    · exact absurd (show (2 : Fin 3) < 1 from h) (by decide)

/-- The transitive tournament has no backedges in the natural order. -/
example (n : ℕ) : (TT n).backedge inferInstance = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact lt_asymm (α := Fin n) h h'

/-- For a single edge (`k = 2`) the cyclic triangle is an obstruction:
only transitive tournaments have an order without backedges. -/
example : ¬ Orderable (⊤ : SimpleGraph (Fin 2)) C3 := by
  rintro ⟨σ, h⟩
  have key : ∀ u v : Fin 3, C3.arc u v → σ.lt u v := by
    intro u v huv
    have hne : u ≠ v := by rintro rfl; exact C3.irrefl _ huv
    rcases (@lt_trichotomy _ σ u v) with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hne
    · exfalso; apply h
      refine ⟨![v, u], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        exact h1
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [Tournament.backedge, h1, huv]
  have a := key 0 1 (by simp [C3])
  have b := key 1 2 (by simp [C3])
  have c := key 2 0 (by simp [C3])
  exact @lt_irrefl _ σ.toPreorder _ (@lt_trans _ σ.toPreorder _ _ _ (@lt_trans _ σ.toPreorder _ _ _ a b) c)

end BACK
