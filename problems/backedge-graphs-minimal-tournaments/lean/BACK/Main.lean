import BACK.Order
import BACK.Sparse
import BACK.ErdosSzekeres

/-! Section 3 (construction, Lemmas 4 and 5) and Section 4. -/

namespace BACK

/-- The tournament `A` on `[k]` whose backedge graph in the natural order is `B`. -/
def arcA {k : ℕ} (B : SimpleGraph (Fin k)) (a b : Fin k) : Prop :=
  (a < b ∧ ¬ B.Adj a b) ∨ (b < a ∧ B.Adj a b)

theorem arcA_ne {k : ℕ} {B : SimpleGraph (Fin k)} {a b : Fin k} (h : arcA B a b) : a ≠ b :=
  h.elim (fun h => h.1.ne) (fun h => h.1.ne')

theorem arcA_asymm {k : ℕ} {B : SimpleGraph (Fin k)} {a b : Fin k} (h : arcA B a b) :
    ¬ arcA B b a := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact lt_asymm h1 h3
  · exact h2 h4.symm
  · exact h4 h2.symm
  · exact lt_asymm h1 h3

theorem arcA_total {k : ℕ} (B : SimpleGraph (Fin k)) {a b : Fin k} (h : a ≠ b) :
    arcA B a b ∨ arcA B b a := by
  by_cases hB : B.Adj a b <;> rcases lt_or_gt_of_ne h with h' | h'
  · exact Or.inr (Or.inr ⟨h', hB.symm⟩)
  · exact Or.inl (Or.inr ⟨h', hB⟩)
  · exact Or.inl (Or.inl ⟨h', hB⟩)
  · exact Or.inr (Or.inl ⟨h', fun h => hB h.symm⟩)

/-- A map to `q` colours identifying only the two given points. -/
theorem merge {q : ℕ} (a b : Fin (q + 1)) (hab : a ≠ b) :
    ∃ c : Fin (q + 1) → Fin q, ∀ x y, c x = c y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  have hcard : Fintype.card {x : Fin (q + 1) // x ≠ b} = q := by
    simp [Fintype.card_subtype_compl]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun x => e (if h : x = b then ⟨a, hab⟩ else ⟨x, h⟩), fun x y h => ?_⟩
  have h := e.injective h
  by_cases hx : x = b <;> by_cases hy : y = b
  · exact Or.inl (hx.trans hy.symm)
  · simp only [hx, hy, dite_true, dite_false, Subtype.mk.injEq] at h
    exact Or.inr (Or.inr ⟨hx, h.symm⟩)
  · simp only [hx, hy, dite_true, dite_false, Subtype.mk.injEq] at h
    exact Or.inr (Or.inl ⟨h, hy⟩)
  · simp only [hx, hy, dite_false, Subtype.mk.injEq] at h
    exact Or.inl h

/-- The construction, with Lemmas 4 and 5. `e` gives the natural order of the vertices. -/
theorem construct {q : ℕ} (B : SimpleGraph (Fin (q + 1))) (hT : B ≠ ⊤) (hE : B ≠ ⊥)
    {V ι : Type} (e : V → ℕ) (he : Function.Injective e) (φ : ι → Fin (q + 1) → V)
    (hφ : ∀ i, (∀ a b, a < b → e (φ i a) < e (φ i b)) ∨ (∀ a b, a < b → e (φ i b) < e (φ i a)))
    {g : ℕ} (hg : 2 ≤ g) (H : NoShortCycle (fun i => Set.range (φ i)) g)
    (hgood : ∀ σ : LinearOrder V, ∃ i, ∀ a b, a < b → σ.lt (φ i a) (φ i b)) :
    ∃ T : Tournament V, ¬ Orderable B T ∧
      ∀ W : Finset V, W.card ≤ g → (T.induce (W : Set V)).DichromaticLE q := by
  classical
  have hinj : ∀ i, Function.Injective (φ i) := by
    intro i a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> rcases hφ i with h' | h' <;>
      · have := h' _ _ h; rw [hab] at this; exact lt_irrefl _ this
  -- each pair lies in at most one hyperedge
  have huniq : ∀ i j (a b a' b' : Fin (q + 1)), a ≠ b → φ i a = φ j a' → φ i b = φ j b' →
      i = j ∧ a = a' ∧ b = b' := by
    intro i j a b a' b' hab h1 h2
    have hij : i = j := by
      by_contra hij
      have hne : φ i a ≠ φ i b := fun h => hab (hinj i h)
      refine H 0 hg ![φ i a, φ i b] ![i, j] ⟨?_, ?_, ?_⟩
      · intro l; fin_cases l
        · exact hne
        · exact hne.symm
      · intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact absurd hxy hij
        · exact absurd hxy (Ne.symm hij)
        · rfl
      · intro l; fin_cases l
        · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        · exact ⟨⟨b', h2.symm⟩, ⟨a', h1.symm⟩⟩
    subst hij
    exact ⟨rfl, hinj i h1, hinj i h2⟩
  let cov : V → V → Prop := fun u v => ∃ i a b, a ≠ b ∧ φ i a = u ∧ φ i b = v
  have cov_symm : ∀ u v, cov u v → cov v u := fun u v ⟨i, a, b, h, h1, h2⟩ =>
    ⟨i, b, a, h.symm, h2, h1⟩
  let arc : V → V → Prop := fun u v =>
    (∃ i a b, arcA B a b ∧ φ i a = u ∧ φ i b = v) ∨ (¬ cov u v ∧ e u < e v)
  have hedge : ∀ i a b, a ≠ b → (arc (φ i a) (φ i b) ↔ arcA B a b) := by
    intro i a b hab
    constructor
    · rintro (⟨j, a', b', h, h1, h2⟩ | ⟨h, -⟩)
      · obtain ⟨-, rfl, rfl⟩ := huniq i j a b a' b' hab h1.symm h2.symm
        exact h
      · exact absurd ⟨i, a, b, hab, rfl, rfl⟩ h
    · exact fun h => Or.inl ⟨i, a, b, h, rfl, rfl⟩
  let T : Tournament V :=
    { arc := arc
      irrefl := by
        rintro v (⟨i, a, b, h, h1, h2⟩ | ⟨-, h⟩)
        · exact arcA_ne h (hinj i (h1.trans h2.symm))
        · exact lt_irrefl _ h
      asymm := by
        rintro u v (⟨i, a, b, h, rfl, rfl⟩ | ⟨h, h'⟩) hvu
        · exact arcA_asymm h ((hedge i b a (arcA_ne h).symm).1 hvu)
        · rcases hvu with ⟨i, a, b, h1, h2, h3⟩ | ⟨-, h1⟩
          · exact h ⟨i, b, a, (arcA_ne h1).symm, h3, h2⟩
          · exact lt_asymm h' h1
      total := by
        intro u v huv
        by_cases hc : cov u v
        · obtain ⟨i, a, b, hab, rfl, rfl⟩ := hc
          exact (arcA_total B hab).imp (hedge i a b hab).2 (hedge i b a hab.symm).2
        · rcases lt_or_gt_of_ne (fun h => huv (he h)) with h | h
          · exact Or.inl (Or.inr ⟨hc, h⟩)
          · exact Or.inr (Or.inr ⟨fun h' => hc (cov_symm _ _ h'), h⟩) }
  refine ⟨T, ?_, ?_⟩
  · -- Lemma 4
    rintro ⟨σ, hσ⟩
    obtain ⟨i, hi⟩ := hgood σ
    refine hσ ⟨φ i, hi, ?_⟩
    have key : ∀ a b, a < b → (B.Adj a b ↔ (T.backedge σ).Adj (φ i a) (φ i b)) := by
      intro a b hab
      have hlt := hi a b hab
      have hng : ¬ σ.lt (φ i b) (φ i a) := fun h => @lt_asymm _ σ.toPreorder _ _ hlt h
      have h1 : T.arc (φ i b) (φ i a) ↔ arcA B b a := hedge i b a hab.ne'
      simp only [Tournament.backedge, h1, hlt, hng, true_and, false_and, or_false]
      constructor
      · exact fun h => Or.inr ⟨hab, h.symm⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd hab (lt_asymm h)
        · exact h.symm
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · exact key a b h
    · simp
    · rw [SimpleGraph.adj_comm, key b a h, SimpleGraph.adj_comm]
  · -- Lemma 5
    intro W hW
    let G : SimpleGraph V :=
      { Adj := fun u v => (e u < e v ∧ arc v u) ∨ (e v < e u ∧ arc u v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun v h => h.elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩ }
    have hback : ∀ u v, e u < e v → arc v u → ∃ i, u ∈ Set.range (φ i) ∧ v ∈ Set.range (φ i) := by
      rintro u v huv (⟨i, a, b, -, h1, h2⟩ | ⟨-, h⟩)
      · exact ⟨i, ⟨b, h2⟩, ⟨a, h1⟩⟩
      · exact absurd h (lt_asymm huv)
    have hG : ∀ u v, G.Adj u v → ∃ i, u ∈ Set.range (φ i) ∧ v ∈ Set.range (φ i) := by
      rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hback u v h1 h2
      · obtain ⟨i, h, h'⟩ := hback v u h1 h2
        exact ⟨i, h', h⟩
    -- a nonadjacent pair in each hyperedge
    have hnon : ∀ i, ∃ a b, a ≠ b ∧ ¬ G.Adj (φ i a) (φ i b) := by
      intro i
      rcases hφ i with h | h
      · obtain ⟨a, b, hab, hB⟩ : ∃ a b, a < b ∧ ¬ B.Adj a b := by
          by_contra! hcon
          refine hT (SimpleGraph.ext (funext fun a => funext fun b => propext ⟨fun h => h.ne, ?_⟩))
          intro hne
          rcases lt_or_gt_of_ne (show a ≠ b from hne) with h' | h'
          · exact hcon a b h'
          · exact (hcon b a h').symm
        refine ⟨a, b, hab.ne, ?_⟩
        rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · rcases (hedge i b a hab.ne').1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
          · exact lt_asymm hab h3
          · exact hB h3.symm
        · exact lt_asymm h1 (h a b hab)
      · obtain ⟨a, b, hab, hB⟩ : ∃ a b, a < b ∧ B.Adj a b := by
          by_contra! hcon
          refine hE (SimpleGraph.ext (funext fun a => funext fun b => propext ⟨fun h' => ?_, False.elim⟩))
          rcases lt_or_gt_of_ne h'.ne with h1 | h1
          · exact hcon a b h1 h'
          · exact hcon b a h1 h'.symm
        refine ⟨a, b, hab.ne, ?_⟩
        rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact lt_asymm h1 (h a b hab)
        · rcases (hedge i a b hab.ne).1 h2 with ⟨-, h3⟩ | ⟨h3, -⟩
          · exact h3 hB
          · exact lt_asymm hab h3
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · refine absurd ?_ hT
        ext a b
        obtain rfl : a = b := Fin.ext (by omega)
        simp
      · exact h
    have hcol : ∀ i, ∃ c : V → Fin q, ∀ u ∈ Set.range (φ i), ∀ v ∈ Set.range (φ i),
        G.Adj u v → c u ≠ c v := by
      intro i
      obtain ⟨a, b, hab, hn⟩ := hnon i
      obtain ⟨c, hc⟩ := merge a b hab
      refine ⟨Function.extend (φ i) c (fun _ => ⟨0, hq⟩), ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy h
      rw [(hinj i).extend_apply, (hinj i).extend_apply] at h
      rcases hc x y h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact G.loopless.irrefl _ hxy
      · exact hn hxy
      · exact hn hxy.symm
    obtain ⟨c, hc⟩ := local_colouring hq H G hG hcol W.card W rfl hW
    refine ⟨fun v => c v.1, ?_⟩
    -- a stable set is transitive: all arcs go forward
    have fwd : ∀ (i : Fin q) (u v : (W : Set V)), c u.1 = i → c v.1 = i → arc u.1 v.1 →
        e u.1 < e v.1 := by
      intro i u v hu hv h
      have hne : u.1 ≠ v.1 := fun h' => T.irrefl v.1 (by rw [h'] at h; exact h)
      rcases lt_or_gt_of_ne (fun h' => hne (he h')) with h' | h'
      · exact h'
      · exact absurd (hu.trans hv.symm) (hc u.1 u.2 v.1 v.2 (Or.inr ⟨h', h⟩))
    intro i u hu v hv w hw huv hvw
    have h1 := (fwd i u v hu hv huv).trans (fwd i v w hv hw hvw)
    have hne : u.1 ≠ w.1 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    rcases T.total u.1 w.1 hne with h | h
    · exact h
    · exact absurd h1 (lt_asymm (fwd i w u hw hu h))

/-- The position of each vertex in a linear order. -/
theorem exists_rank {V : Type*} [Fintype V] (σ : LinearOrder V) (N : ℕ)
    (h : Fintype.card V = N) :
    ∃ r : V → Fin N, Function.Injective r ∧ ∀ u v, r u < r v → σ.lt u v :=
  ⟨(monoEquivOfFin V h).symm, (monoEquivOfFin V h).symm.injective,
    fun _ _ h' => (monoEquivOfFin V h).symm.lt_iff_lt.1 h'⟩

/-- Section 3 assembled. -/
theorem gap {q : ℕ} (B : SimpleGraph (Fin (q + 1))) (hT : B ≠ ⊤) (hE : B ≠ ⊥) (g : ℕ)
    (hg : 2 ≤ g) : ∃ (n : ℕ) (T : Tournament (Fin n)), ¬ Orderable B T ∧
      ∀ W : Finset (Fin n), W.card ≤ g → (T.induce (W : Set (Fin n))).DichromaticLE q := by
  classical
  let M := q * q + 1
  let D := (Fin (q + 1) ↪o Fin M) × Bool
  have : Finite (Fin (q + 1) ↪o Fin M) :=
    Finite.of_injective (fun c => (c : Fin (q + 1) → Fin M)) DFunLike.coe_injective
  have : Fintype D := Fintype.ofFinite D
  have : Nonempty D := ⟨(Fin.castLEOrderEmb (by simp only [M]; nlinarith), true)⟩
  obtain ⟨n, hn⟩ := sparse M g (Nat.succ_pos _) D
  let idx : D → Fin (q + 1) → Fin M := fun d a => if d.2 then d.1 a else d.1 (Fin.rev a)
  obtain ⟨ι, F, d, hcyc, hgood⟩ := hn
    (fun r f d => ∀ a b, a < b → r (idx d a, f (idx d a)) < r (idx d b, f (idx d b))) (by
      intro r hr f
      have hr' : Function.Injective fun x : Fin M => r (x, f x) :=
        fun x y h => congrArg Prod.fst (hr h)
      rcases Theorems100.erdos_szekeres (r := q) (s := q) (by simp [M]) hr' with
        ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
      · refine ⟨(t.orderEmbOfCardLe h1, true), fun a b hab => ?_⟩
        simp only [idx, ite_true]
        exact h2 (t.orderEmbOfCardLe_mem h1 a) (t.orderEmbOfCardLe_mem h1 b)
          ((t.orderEmbOfCardLe h1).strictMono hab)
      · refine ⟨(t.orderEmbOfCardLe h1, false), fun a b hab => ?_⟩
        simp only [idx, Bool.false_eq_true, ite_false]
        exact h2 (t.orderEmbOfCardLe_mem h1 _) (t.orderEmbOfCardLe_mem h1 _)
          ((t.orderEmbOfCardLe h1).strictMono (Fin.rev_lt_rev.2 hab)))
  let φ : ι → Fin (q + 1) → Fin M × Fin n := fun i a => (idx (d i) a, F i (idx (d i) a))
  let e : Fin M × Fin n → ℕ := fun v => (finProdFinEquiv v).val
  have hlt : ∀ u v : Fin M × Fin n, u.1 < v.1 → e u < e v := by
    intro u v h
    have h : u.1.val + 1 ≤ v.1.val := h
    have h2 := u.2.isLt
    simp only [e, finProdFinEquiv_apply_val]
    nlinarith
  obtain ⟨T, h1, h2⟩ := construct B hT hE e (Fin.val_injective.comp finProdFinEquiv.injective) φ
    (by
      intro i
      by_cases hs : (d i).2 = true
      · refine Or.inl fun a b hab => hlt _ _ ?_
        simp only [φ, idx, hs, ite_true]
        exact (d i).1.strictMono hab
      · refine Or.inr fun a b hab => hlt _ _ ?_
        simp only [φ, idx, hs, ite_false, Bool.false_eq_true]
        exact (d i).1.strictMono (Fin.rev_lt_rev.2 hab))
    hg
    (by
      rintro j hj v i ⟨c1, c2, c3⟩
      refine hcyc j hj v i ⟨c1, c2, fun l => ⟨?_, ?_⟩⟩
      · obtain ⟨a, ha⟩ := (c3 l).1
        show F (i l) (v l).1 = (v l).2
        rw [← ha]
      · obtain ⟨a, ha⟩ := (c3 l).2
        show F (i l) (v (l + 1)).1 = (v (l + 1)).2
        rw [← ha])
    (by
      intro σ
      obtain ⟨r, hr1, hr2⟩ := exists_rank σ (M * n) (by simp)
      obtain ⟨i, hi⟩ := hgood r hr1
      exact ⟨i, fun a b hab => hr2 _ _ (hi a b hab)⟩)
  -- transport to `Fin (M * n)`
  let E : Fin (M * n) ≃ Fin M × Fin n := finProdFinEquiv.symm
  let T' : Tournament (Fin (M * n)) :=
    { arc := fun u v => T.arc (E u) (E v)
      irrefl := fun v => T.irrefl _
      asymm := fun u v => T.asymm _ _
      total := fun u v h => T.total _ _ (fun h' => h (E.injective h')) }
  refine ⟨M * n, T', fun h => h1 ?_, fun W hW => ?_⟩
  · exact h.comap E.symm E.symm.injective (fun u v => by simp [T'])
  · obtain ⟨c, hc⟩ := h2 (W.map E.toEmbedding) (by simp [hW])
    refine ⟨fun v => c ⟨E v.1, by simp⟩, ?_⟩
    intro i u hu v hv w hw huv hvw
    exact hc i ⟨E u.1, _⟩ hu ⟨E v.1, _⟩ hv ⟨E w.1, _⟩ hw huv hvw

/-- A non-orderable finite tournament contains a minimal obstruction. -/
theorem exists_minimal {k : ℕ} (B : SimpleGraph (Fin k)) {n : ℕ} (T : Tournament (Fin n))
    (hT : ¬ Orderable B T) : ∃ (W : Finset (Fin n)) (T' : Tournament (Fin W.card)),
      ¬ Orderable B (T.induce (W : Set (Fin n))) ∧ IsMinimalObstruction B T' := by
  classical
  have hex : ∃ m, ∃ W : Finset (Fin n), W.card = m ∧ ¬ Orderable B (T.induce (W : Set (Fin n))) := by
    refine ⟨_, Finset.univ, rfl, fun h => hT ?_⟩
    exact h.comap (fun v => ⟨v, by simp⟩) (fun a b h => congrArg Subtype.val h) (fun _ _ => Iff.rfl)
  obtain ⟨W, hW, hno⟩ := Nat.find_spec hex
  have hmin : ∀ W' : Finset (Fin n), W'.card < W.card →
      Orderable B (T.induce (W' : Set (Fin n))) := by
    intro W' h
    by_contra hcon
    exact Nat.find_min hex (hW ▸ h) ⟨W', rfl, hcon⟩
  let E : Fin W.card ≃ W := W.equivFin.symm
  let T' : Tournament (Fin W.card) :=
    { arc := fun u v => T.arc (E u) (E v)
      irrefl := fun v => T.irrefl _
      asymm := fun u v => T.asymm _ _
      total := fun u v h => T.total _ _ (fun h' => h (E.injective (Subtype.ext h'))) }
  refine ⟨W, T', hno, fun h => hno ?_, fun X hX => ?_⟩
  · refine h.comap (T' := T.induce (W : Set (Fin n))) (fun v => E.symm ⟨v.1, v.2⟩) ?_ ?_
    · intro a b hab
      have := E.symm.injective hab
      exact Subtype.ext (congrArg Subtype.val this)
    · intro u v; simp [T', Tournament.induce]
  · let W' : Finset (Fin n) := X.toFinset.image fun x => (E x).1
    have hlt : W'.card < W.card := by
      refine Finset.card_image_le.trans_lt ?_
      have : X.toFinset ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        exact fun h => hX (by simpa using h)
      simpa using Finset.card_lt_card this
    refine (hmin W' hlt).comap
      (fun x => ⟨(E x.1).1, by
        simp only [W', Finset.coe_image, Set.mem_image]
        exact ⟨x.1, by simp, rfl⟩⟩) ?_ (fun _ _ => Iff.rfl)
    intro a b hab
    have hab' : (E a.1).1 = (E b.1).1 := congrArg (fun z => z.1) hab
    exact Subtype.ext (E.injective (Subtype.ext hab'))

/-- Number of vertices of an isomorphism class. -/
def classSize : Quotient isoSetoid → ℕ :=
  Quotient.lift (fun T : FinTournament => T.1) (by
    rintro ⟨n, S⟩ ⟨n', T⟩ ⟨e, -⟩
    simpa using Fintype.card_congr e)

theorem remark_proved : RemarkStatement := by
  intro k hk B hT hE g
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, T, h1, h2⟩ := gap B hT hE (max g 2) (le_max_right _ _)
  exact ⟨n, T, h1, fun W hW => h2 W (hW.trans (le_max_left _ _))⟩

/-- The Theorem for every `B` on `k ≥ 3` vertices that is neither complete nor empty. -/
theorem main : MainStatement := by
  intro k hk B hT hE
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  intro hfin
  obtain ⟨g, hg⟩ := (hfin.image classSize).bddAbove
  obtain ⟨n, T, h1, h2⟩ := gap B hT hE (max g 2) (le_max_right _ _)
  obtain ⟨W, T', h3, h4⟩ := exists_minimal B T h1
  have h5 : W.card ≤ g := hg ⟨⟦⟨W.card, T'⟩⟧, ⟨⟨W.card, T'⟩, rfl, h4⟩, rfl⟩
  exact h3 (lemma2 B _ (h2 W (h5.trans (le_max_left _ _))))

/-- Reversing the order swaps the complete and the empty graph. -/
theorem orderable_top_imp_bot {k : ℕ} {V : Type*} (T : Tournament V) :
    (Orderable (⊤ : SimpleGraph (Fin k)) T ↔ Orderable (⊥ : SimpleGraph (Fin k)) T) := by
  have hd : ∀ σ : LinearOrder V, ∃ σ' : LinearOrder V, ∀ u v, σ'.lt u v ↔ σ.lt v u :=
    fun σ => ⟨@OrderDual.instLinearOrder V σ, fun _ _ => Iff.rfl⟩
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨σ', hσ⟩ := hd σ
    refine ⟨σ', fun ⟨f, h1, h2⟩ => h ⟨f ∘ Fin.rev, fun i j hij => ?_, fun i j => ?_⟩⟩
    · exact (hσ _ _).1 (h1 _ _ (Fin.rev_lt_rev.2 hij))
    · have key : ∀ a b, a < b → T.arc (f a) (f b) := by
        intro a b hab
        have hne : f a ≠ f b := fun h => by
          have := h1 a b hab; rw [h] at this; exact @lt_irrefl _ σ'.toPreorder _ this
        refine (T.total _ _ hne).resolve_right fun h' => ?_
        exact ((h2 a b).2 (Or.inl ⟨h1 a b hab, h'⟩))
      simp only [SimpleGraph.top_adj, Tournament.backedge, Function.comp]
      constructor
      · intro hij
        rcases lt_or_gt_of_ne hij with h' | h'
        · exact Or.inl ⟨(hσ _ _).1 (h1 _ _ (Fin.rev_lt_rev.2 h')), key _ _ (Fin.rev_lt_rev.2 h')⟩
        · exact Or.inr ⟨(hσ _ _).1 (h1 _ _ (Fin.rev_lt_rev.2 h')), key _ _ (Fin.rev_lt_rev.2 h')⟩
      · rintro h' rfl
        exact T.irrefl _ (h'.elim (·.2) (·.2))
  · rintro ⟨σ, h⟩
    obtain ⟨σ', hσ⟩ := hd σ
    refine ⟨σ', fun ⟨f, h1, h2⟩ => h ⟨f ∘ Fin.rev, fun i j hij => ?_, fun i j => ?_⟩⟩
    · exact (hσ _ _).1 (h1 _ _ (Fin.rev_lt_rev.2 hij))
    · have key : ∀ a b, a < b → T.arc (f b) (f a) := by
        intro a b hab
        rcases (h2 a b).1 (by simpa using hab.ne) with ⟨-, h'⟩ | ⟨h', -⟩
        · exact h'
        · exact absurd (h1 a b hab) (fun h'' => @lt_asymm _ σ'.toPreorder _ _ h' h'')
      have no : ∀ a b, a < b → σ.lt (f a) (f b) → False := fun a b hab h' =>
        @lt_asymm _ σ.toPreorder _ _ h' ((hσ _ _).1 (h1 a b hab))
      have no2 : ∀ x y : Fin k, σ.lt (f x) (f y) → T.arc (f y) (f x) → False := by
        intro x y h' ha
        rcases lt_trichotomy x y with hxy | rfl | hxy
        · exact no x y hxy h'
        · exact T.irrefl _ ha
        · exact T.asymm _ _ ha (key y x hxy)
      simp only [SimpleGraph.bot_adj, false_iff, Tournament.backedge, Function.comp]
      rintro (⟨h', ha⟩ | ⟨h', ha⟩)
      · exact no2 _ _ h' ha
      · exact no2 _ _ h' ha

/-- The full Theorem follows from the cited complete case. (Conditional: the hypothesis is a cited
theorem that is NOT proved here.) -/
theorem full_of_cited (h : CitedCompleteCase) : FullStatement := by
  intro k hk B
  by_cases hT : B = ⊤
  · exact hT ▸ h k hk
  by_cases hE : B = ⊥
  · subst hE
    have := h k hk
    simpa only [InfinitelyManyObstructions, IsMinimalObstruction, orderable_top_imp_bot] using this
  exact main k hk B hT hE

#print axioms main
#print axioms remark_proved
#print axioms full_of_cited

end BACK
