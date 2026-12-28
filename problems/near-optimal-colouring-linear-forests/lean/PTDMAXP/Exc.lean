import PTDMAXP.CoreB2

/-! # Lemma ND: there are boundedly many exceptional indices -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- What Lemma ND needs from the peeling, for the indices in `𝒯`. -/
structure PD (G : SimpleGraph V) (c h : ℕ) (𝒯 : Finset ℕ) (L F Q : ℕ → Finset V)
    (S : ℕ → Finset (Finset V)) : Prop where
  line : ∀ i ∈ 𝒯, IsLine G (L i) ∧ c < #(L i)
  inj : ∀ i ∈ 𝒯, ∀ j ∈ 𝒯, L i = L j → i = j
  FL : ∀ i ∈ 𝒯, F i ⊆ L i
  QL : ∀ i ∈ 𝒯, ∀ z ∈ Q i, z ∉ L i
  Sh : ∀ i ∈ 𝒯, #(S i) ≤ h
  Sl : ∀ i ∈ 𝒯, ∀ T ∈ S i, IsLine G T
  FS : ∀ i ∈ 𝒯, ∀ y ∈ F i, ∀ T ∈ S i, y ∉ T
  dis : ∀ i ∈ 𝒯, ∀ j ∈ 𝒯, i ≠ j → ∀ y ∈ F i, y ∉ F j
  E : ∀ i ∈ 𝒯, ∀ j ∈ 𝒯, i < j → ∀ y ∈ F i, ∀ w ∈ F j, G.Adj y w → ∃ T ∈ insert (L i) (S i), w ∈ T

theorem PD.mono {c h 𝒯 𝒯' L F Q S} (H : PD G c h 𝒯 L F Q S) (hs : 𝒯' ⊆ 𝒯) : PD G c h 𝒯' L F Q S :=
  ⟨fun i hi => H.line i (hs hi), fun i hi j hj => H.inj i (hs hi) j (hs hj),
   fun i hi => H.FL i (hs hi), fun i hi => H.QL i (hs hi), fun i hi => H.Sh i (hs hi),
   fun i hi => H.Sl i (hs hi), fun i hi => H.FS i (hs hi),
   fun i hi j hj => H.dis i (hs hi) j (hs hj), fun i hi j hj => H.E i (hs hi) j (hs hj)⟩

/-- `a ∈ F l` is a hub via `i`. -/
def HubV (G : SimpleGraph V) (I : Finset V) (L F Q : ℕ → Finset V) (N : ℕ) (l i : ℕ) (a : V) :
    Prop :=
  a ∉ L i ∧ ∃ ζ b : ℕ → V, (∀ s < N, ζ s ∈ I ∧ ζ s ∉ L l ∧ G.Adj a (ζ s) ∧ ζ s ∈ Q i ∧ b s ∈ F i ∧
    G.Adj (ζ s) (b s)) ∧ ∀ s t, s < t → t < N → ζ s ≠ ζ t ∧ b s ≠ b t

/-- Many vertices in boundedly many lines: one of the lines contains all common neighbours. -/
theorem pig (hF : KF G r) {𝒞 : Finset (Finset V)} {k : ℕ} (hk : #𝒞 ≤ k)
    (hl : ∀ T ∈ 𝒞, IsLine G T) {w : ℕ → V} {Q : ℕ} (hw : ∀ i j, i < j → j < Q → w i ≠ w j)
    (hQ : k * r < Q) (h : ∀ i < Q, ∃ T ∈ 𝒞, w i ∈ T) :
    ∃ T ∈ 𝒞, ∀ u, (∀ i < Q, G.Adj u (w i)) → u ∈ T := by
  by_contra hno
  push Not at hno
  have h1 : (range Q).image w ⊆ 𝒞.biUnion fun T => ((range Q).image w).filter (· ∈ T) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨T, hT, hT'⟩ := h i (mem_range.1 hi)
    exact mem_biUnion.2 ⟨T, hT, mem_filter.2 ⟨hx, hT'⟩⟩
  have h2 := card_biUnion_le_card_mul 𝒞 (fun T => ((range Q).image w).filter (· ∈ T)) r
    fun T hT => by
      obtain ⟨u, hu, huT⟩ := hno T hT
      refine le_trans (card_le_card fun x hx => ?_) (F1 hF (hl T hT) huT)
      obtain ⟨hx, hxT⟩ := mem_filter.1 hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨hxT, hu i (mem_range.1 hi)⟩
  have h3 := card_le_card h1
  rw [range_eq_Ico, card_Ico_image le_rfl hw] at h3
  have h4 := Nat.mul_le_mul_right r hk
  rw [range_eq_Ico] at h2
  omega

/-- A stable set meets few lines in few vertices. -/
theorem pig2 {𝒞 : Finset (Finset V)} {k : ℕ} (hk : #𝒞 ≤ k) (hl : ∀ T ∈ 𝒞, IsLine G T)
    {z : ℕ → V} {Q a b : ℕ} (hz : ∀ i j, i < j → j < Q → z i ≠ z j) (hb : b ≤ Q) (hab : k < b - a)
    (hI : ∀ i < Q, ∀ j < Q, ¬ G.Adj (z i) (z j)) (h : ∀ i, a ≤ i → i < b → ∃ T ∈ 𝒞, z i ∈ T) :
    False := by
  have : ∀ i, ∃ T, a ≤ i → i < b → T ∈ 𝒞 ∧ z i ∈ T := fun i => by
    by_cases hi : a ≤ i ∧ i < b
    · obtain ⟨T, hT⟩ := h i hi.1 hi.2; exact ⟨T, fun _ _ => hT⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose T hT using this
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := Ico a b) (t := 𝒞)
    (f := T) (by rw [Nat.card_Ico]; omega) fun i hi => (hT i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2).1
  rw [mem_Ico] at hi hj
  have h1 := hT i hi.1 hi.2
  have h2 := hT j hj.1 hj.2
  rw [← he] at h2
  have hne : z i ≠ z j := by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hz i j h' (by omega)
    · exact (hz j i h' (by omega)).symm
  exact hI i (by omega) j (by omega) ((hl _ h1.1).1 _ h1.2 _ h2.2 hne)

structure ExcFam (G : SimpleGraph V) (𝒯 : Finset ℕ) (L F Qq : ℕ → Finset V) (I : Finset V)
    (N1 M : ℕ) (i : ℕ → ℕ) (y z : ℕ → ℕ → V) (l : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → V) : Prop where
  i1 : ∀ f < M, i f ∈ 𝒯
  i2 : ∀ f g, f < g → g < M → i f ≠ i g
  y1 : ∀ f < M, ∀ j < M, y f j ∈ F (i f)
  y3 : ∀ f < M, ∀ j k, j < k → k < M → y f j ≠ y f k
  z1 : ∀ f < M, ∀ j < M, z f j ∈ I ∧ z f j ∈ Qq (i f) ∧ G.Adj (y f j) (z f j)
  z3 : ∀ f < M, ∀ j k, j < k → k < M → z f j ≠ z f k
  l1 : ∀ f < M, ∀ j < M, ∀ k < M, l f j k ∈ 𝒯 ∧ i f < l f j k
  l3 : ∀ f < M, ∀ j < M, ∀ k t, k < t → t < M → l f j k ≠ l f j t
  w1 : ∀ f < M, ∀ j < M, ∀ k < M, w f j k ∈ F (l f j k) ∧ G.Adj (z f j) (w f j k) ∧
    z f j ∈ Qq (l f j k)
  nh : ∀ f < M, ∀ j < M, ∀ k < M, ∀ g < M, i g ≠ l f j k →
    ¬ HubV G I L F Qq N1 (l f j k) (i g) (w f j k)

theorem ExcFam.reindex {𝒯 L F Qq I} {N1 N Q : ℕ} {i y z l w}
    (H : ExcFam G 𝒯 L F Qq I N1 N i y z l w) {α β γ} (h : Reindex N Q α β γ) :
    ExcFam G 𝒯 L F Qq I N1 Q (fun f => i (α f)) (fun f j => y (α f) (β f j))
      (fun f j => z (α f) (β f j)) (fun f j k => l (α f) (β f j) (γ f j k))
      (fun f j k => w (α f) (β f j) (γ f j k)) where
  i1 f hf := H.i1 _ (h.a f hf)
  i2 f g hfg hg := H.i2 _ _ (h.a' f g hfg hg) (h.a g hg)
  y1 f hf j hj := H.y1 _ (h.a f hf) _ (h.b f hf j hj)
  y3 f hf j k hjk hk := H.y3 _ (h.a f hf) _ _ (h.b' f hf j k hjk hk) (h.b f hf k hk)
  z1 f hf j hj := H.z1 _ (h.a f hf) _ (h.b f hf j hj)
  z3 f hf j k hjk hk := H.z3 _ (h.a f hf) _ _ (h.b' f hf j k hjk hk) (h.b f hf k hk)
  l1 f hf j hj k hk := H.l1 _ (h.a f hf) _ (h.b f hf j hj) _ (h.c f hf j hj k hk)
  l3 f hf j hj k t hkt ht := H.l3 _ (h.a f hf) _ (h.b f hf j hj) _ _ (h.c' f hf j hj k t hkt ht)
    (h.c f hf j hj t ht)
  w1 f hf j hj k hk := H.w1 _ (h.a f hf) _ (h.b f hf j hj) _ (h.c f hf j hj k hk)
  nh f hf j hj k hk g hg := H.nh _ (h.a f hf) _ (h.b f hf j hj) _ (h.c f hf j hj k hk) _ (h.a g hg)

theorem coreExc (r h m N1 : ℕ) : ∃ N, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    ∀ 𝒯 L F Qq S (I : Finset V), PD G (8 * m * r + 1) h 𝒯 L F Qq S →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      ∀ i y z l w, ExcFam G 𝒯 L F Qq I N1 N i y z l w → (eightPaths m).IsIndContained G := by
  obtain ⟨N, hN⟩ := tree 9 (N1 + (h + 1) * r + h + r + m + 5) (by omega)
  refine ⟨N, fun V G hF 𝒯 L F Qq S I P hI i0 y0 z0 l0 w0 H0 => ?_⟩
  obtain ⟨α, β, γ, hre, hom⟩ := hN ![
    fun e p _ f q _ => G.Adj (y0 e p) (y0 f q), fun e p _ f q _ => G.Adj (z0 e p) (y0 f q),
    fun e p s f _ _ => w0 e p s ∈ L (i0 f), fun e p s f q _ => G.Adj (w0 e p s) (y0 f q),
    fun e p s f q _ => G.Adj (w0 e p s) (z0 f q),
    fun e p s f q _ => ∃ T ∈ insert (L (l0 e p s)) (S (l0 e p s)), z0 f q ∈ T,
    fun e p s f q t => l0 e p s = l0 f q t,
    fun e p s f q t => ∃ T ∈ insert (L (l0 e p s)) (S (l0 e p s)), w0 f q t ∈ T,
    fun e p _ f _ _ => z0 e p ∈ L (i0 f)]
  have H := H0.reindex hre
  set Q := N1 + (h + 1) * r + h + r + m + 5 with hQ
  set i := fun e => i0 (α e)
  set y := fun e p => y0 (α e) (β e p)
  set z := fun e p => z0 (α e) (β e p)
  set l := fun e p s => l0 (α e) (β e p) (γ e p s)
  set w := fun e p s => w0 (α e) (β e p) (γ e p s)
  have k0 : Hom Q fun e p _ f q _ => G.Adj (y e p) (y f q) := hom 0
  have k1 : Hom Q fun e p _ f q _ => G.Adj (z e p) (y f q) := hom 1
  have k2 : Hom Q fun e p s f _ _ => w e p s ∈ L (i f) := hom 2
  have k3 : Hom Q fun e p s f q _ => G.Adj (w e p s) (y f q) := hom 3
  have k4 : Hom Q fun e p s f q _ => G.Adj (w e p s) (z f q) := hom 4
  have k5 : Hom Q fun e p s f q _ => ∃ T ∈ insert (L (l e p s)) (S (l e p s)), z f q ∈ T := hom 5
  have k6 : Hom Q fun e p s f q t => l e p s = l f q t := hom 6
  have k7 : Hom Q fun e p s f q t => ∃ T ∈ insert (L (l e p s)) (S (l e p s)), w f q t ∈ T := hom 7
  have k8 : Hom Q fun e p _ f _ _ => z e p ∈ L (i f) := hom 8
  clear_value i y z l w
  clear hom hre H0 hN
  have cl : ∀ j ∈ 𝒯, ∀ T ∈ insert (L j) (S j), IsLine G T := fun j hj T hT => by
    rcases mem_insert.1 hT with rfl | hT
    · exact (P.line j hj).1
    · exact P.Sl j hj T hT
  have cc : ∀ j ∈ 𝒯, #(insert (L j) (S j)) ≤ h + 1 := fun j hj =>
    (card_insert_le _ _).trans (by have := P.Sh j hj; omega)
  have ln : ∀ f < Q, IsLine G (L (i f)) := fun f hf => (P.line _ (H.i1 f hf)).1
  have yL : ∀ f < Q, ∀ j < Q, y f j ∈ L (i f) := fun f hf j hj => P.FL _ (H.i1 f hf) (H.y1 f hf j hj)
  have ine : ∀ e < Q, ∀ f < Q, e ≠ f → i e ≠ i f := fun e he f hf hne => by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact H.i2 e f h' hf
    · exact (H.i2 f e h' he).symm
  have wne : ∀ e < Q, ∀ p < Q, ∀ s t, s < t → t < Q → w e p s ≠ w e p t :=
    fun e he p hp s t hst ht h => P.dis _ (H.l1 e he p hp s (by omega)).1 _ (H.l1 e he p hp t ht).1
      (H.l3 e he p hp s t hst ht) _ (H.w1 e he p hp s (by omega)).1 (h ▸ (H.w1 e he p hp t ht).1)
  have n8 : ∀ e p f, e < Q → p < Q → f < Q → z e p ∉ L (i f) := by
    intro e p f he hp hf h
    by_cases hef : e = f
    · subst hef; exact P.QL _ (H.i1 e he) _ (H.z1 e he p hp).2.1 h
    · exact hI _ (H.z1 e he 0 (by omega)).1 _ (H.z1 e he 1 (by omega)).1 ((ln f hf).1 _
        (k8 e p 0 f 0 0 e 0 0 f 0 0 (by omega) (by omega) (by unfold ST; omega) h) _
        (k8 e p 0 f 0 0 e 1 0 f 0 0 (by omega) (by omega) (by unfold ST; omega) h)
        (H.z3 e he 0 1 (by omega) (by omega)))
  have n2 : ∀ e p s f, e < Q → p < Q → s < Q → f < Q → w e p s ∉ L (i f) := by
    intro e p s f he hp hs hf h
    refine n8 e p f he hp hf (F1seq hF (ln f hf) (wne e he p hp) 0 Q le_rfl (by omega)
      fun k h1 h2 => ⟨?_, (H.w1 e he p hp k h2).2.1⟩)
    by_cases hef : e = f
    · subst hef
      exact k2 e p s e p s e p k e p k (by omega) (by omega) (by unfold ST; omega) h
    · exact k2 e p s f 0 0 e p k f 0 0 (by omega) (by omega) (by unfold ST; omega) h
  have n0 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e ≠ f → ¬ G.Adj (y e p) (y f q) := by
    intro e p f q he hp hf hq hne h
    refine ine e he f hf hne (P.inj _ (H.i1 e he) _ (H.i1 f hf) ?_)
    exact F2seq hF (ln e he) (ln f hf) (H.y3 e he) 0 Q le_rfl (by omega) fun t h1 h2 =>
      ⟨yL e he t h2, F1seq hF (ln f hf) (H.y3 f hf) 0 Q le_rfl (by omega) fun k h3 h4 =>
      ⟨yL f hf k h4, k0 e p 0 f q 0 e t 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩⟩
  have n1 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (z e p) (y f q) := by
    intro e p f q he hp hf hq hne h
    have go : ∀ j a b, j < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → G.Adj (z e j) (y f k)) → False := fun j a b hj hb hab hk =>
      n8 e j f he hj hf (F1seq hF (ln f hf) (H.y3 f hf) a b hb hab fun k h1 h2 =>
        ⟨yL f hf k (by omega), hk k h1 h2⟩)
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 =>
          k1 e p 0 e q 0 e 0 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 =>
          k1 e p 0 e q 0 e (Q - 1) 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact go p 0 Q hp le_rfl (by omega) fun k h1 h2 =>
          k1 e p 0 f q 0 e p 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h
  have n3 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p s) (y f q) := by
    intro e p s f q he hp hs hf hq hne h
    have go : ∀ j a b, j < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → G.Adj (w e j s) (y f k)) → False := fun j a b hj hb hab hk =>
      n2 e j s f he hj hs hf (F1seq hF (ln f hf) (H.y3 f hf) a b hb hab fun k h1 h2 =>
        ⟨yL f hf k (by omega), hk k h1 h2⟩)
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 =>
          k3 e p s e q 0 e 0 s e k 0 (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 =>
          k3 e p s e q 0 e (Q - 1) s e k 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact go p 0 Q hp le_rfl (by omega) fun k h1 h2 =>
          k3 e p s f q 0 e p s f k 0 (by omega) (by omega) (by unfold ST; omega) h
  have n3' : ∀ e p s, e < Q → p < Q → s < Q → ¬ G.Adj (w e p s) (y e p) := by
    intro e p s he hp hs h
    have all : ∀ k < Q, G.Adj (y e p) (w e p k) := fun k hk =>
      (k3 e p s e p s e p k e p k (by omega) (by omega) (by unfold ST; omega) h).symm
    have hi := H.i1 e he
    obtain ⟨T, hT, hT'⟩ := pig hF (cc _ hi) (cl _ hi) (wne e he p hp) (by omega) fun k hk =>
      P.E _ hi _ (H.l1 e he p hp k hk).1 (H.l1 e he p hp k hk).2 _ (H.y1 e he p hp) _
        (H.w1 e he p hp k hk).1 (all k hk)
    rcases mem_insert.1 hT with rfl | hT
    · exact n8 e p e he hp he (hT' _ fun k hk => (H.w1 e he p hp k hk).2.1)
    · exact P.FS _ hi _ (H.y1 e he p hp) T hT (hT' _ all)
  have n5 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ ∃ T ∈ insert (L (l e p s)) (S (l e p s)), z f q ∈ T := by
    intro e p s f q he hp hs hf hq hne hh
    have go : ∀ j a b, j < Q → b ≤ Q → h + 1 < b - a → (∀ k, a ≤ k → k < b →
        ∃ T ∈ insert (L (l e j s)) (S (l e j s)), z f k ∈ T) → False := fun j a b hj hb hab hk =>
      pig2 (cc _ (H.l1 e he j hj s hs).1) (cl _ (H.l1 e he j hj s hs).1) (H.z3 f hf) hb hab
        (fun a ha b hb => hI _ (H.z1 f hf a ha).1 _ (H.z1 f hf b hb).1) hk
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 =>
          k5 e p s e q 0 e 0 s e k 0 (by omega) (by omega) (by unfold ST; omega) hh
      · omega
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 =>
          k5 e p s e q 0 e (Q - 1) s e k 0 (by omega) (by omega) (by unfold ST; omega) hh
    · exact go p 0 Q hp le_rfl (by omega) fun k h1 h2 =>
          k5 e p s f q 0 e p s f k 0 (by omega) (by omega) (by unfold ST; omega) hh
  have n4 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p s) (z f q) := by
    intro e p s f q he hp hs hf hq hne h
    have go : ∀ j a, j < Q → a + N1 ≤ Q → (∀ k, a ≤ k → k < a + N1 → ¬ (e = f ∧ j = k)) →
        (∀ k, a ≤ k → k < a + N1 → G.Adj (w e j s) (z f k)) → False := by
      intro j a hj ha hne hk
      have hw := n2 e j s f he hj hs hf
      refine H.nh e he j hj s hs f hf (fun h => hw (h ▸ P.FL _ (H.l1 e he j hj s hs).1
        (H.w1 e he j hj s hs).1)) ⟨hw, fun t => z f (a + t), fun t => y f (a + t), fun t ht => ?_,
        fun t u htu hu => ⟨H.z3 f hf _ _ (by omega) (by omega), H.y3 f hf _ _ (by omega) (by omega)⟩⟩
      obtain ⟨a1, a2, a3⟩ := H.z1 f hf (a + t) (by omega)
      exact ⟨a1, fun h' => n5 e j s f (a + t) he hj hs hf (by omega) (hne _ (by omega) (by omega))
        ⟨_, mem_insert_self _ _, h'⟩, hk _ (by omega) (by omega), a2, H.y1 f hf _ (by omega), a3.symm⟩
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 (by omega) (by omega) (by omega) fun k h1 h2 =>
          k4 e p s e q 0 e 0 s e k 0 (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go (Q - 1) 0 (by omega) (by omega) (by omega) fun k h1 h2 =>
          k4 e p s e q 0 e (Q - 1) s e k 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact go p 0 hp (by omega) (by omega) fun k h1 h2 =>
          k4 e p s f q 0 e p s f k 0 (by omega) (by omega) (by unfold ST; omega) h
  have n6 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      l e p s ≠ l f q t := by
    intro e p s f q t he hp hs hf hq ht hne h
    exact H.l3 f hf q hq 0 1 (by omega) (by omega)
      ((k6 e p s f q t e p s f q 0 (by omega) (by omega) (by unfold ST; omega) h).symm.trans
        (k6 e p s f q t e p s f q 1 (by omega) (by omega) (by unfold ST; omega) h))
  have n7 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ ∃ T ∈ insert (L (l e p s)) (S (l e p s)), w f q t ∈ T := by
    intro e p s f q t he hp hs hf hq ht hne h
    have hl := (H.l1 e he p hp s hs).1
    obtain ⟨T, hT, hT'⟩ := pig hF (cc _ hl) (cl _ hl) (wne f hf q hq) (by omega) fun k hk =>
      k7 e p s f q t e p s f q k (by omega) (by omega) (by unfold ST; omega) h
    exact n5 e p s f q he hp hs hf hq hne ⟨T, hT, hT' _ fun k hk => (H.w1 f hf q hq k hk).2.1⟩
  have n9 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p s) (w f q t) := by
    intro e p s f q t he hp hs hf hq ht hne h
    have a1 := H.l1 e he p hp s hs
    have a2 := H.l1 f hf q hq t ht
    rcases lt_or_gt_of_ne (n6 e p s f q t he hp hs hf hq ht hne) with h' | h'
    · exact n7 e p s f q t he hp hs hf hq ht hne (P.E _ a1.1 _ a2.1 h' _ (H.w1 e he p hp s hs).1 _
        (H.w1 f hf q hq t ht).1 h)
    · exact n7 f q t e p s hf hq ht he hp hs (by omega) (P.E _ a2.1 _ a1.1 h' _
        (H.w1 f hf q hq t ht).1 _ (H.w1 e he p hp s hs).1 h.symm)
  have o : (0 : ℕ) < Q := by omega
  refine finish3 hF y z (fun e p => w e p 0) (fun e p => L (l e p 0)) ?_ ?_ ?_ ?_ ?_
  · intro e p he hp
    have a1 := (H.l1 e (by omega) p (by omega) 0 o).1
    have a2 := H.w1 e (by omega) p (by omega) 0 o
    exact ⟨(P.line _ a1).1, (P.line _ a1).2, P.FL _ a1 a2.1, P.QL _ a1 _ a2.2.2⟩
  · intro e p he hp
    exact ⟨(H.z1 e (by omega) p (by omega)).2.2, (H.w1 e (by omega) p (by omega) 0 o).2.1,
      fun h => n3' e p 0 (by omega) (by omega) o h.symm⟩
  · intro e he
    exact (ln e (by omega)).1 _ (yL e (by omega) 0 o) _ (yL e (by omega) 1 (by omega))
      (H.y3 e (by omega) 0 1 (by omega) (by omega))
  · intro e f p q he hf hp hq hef
    exact n0 e p f q (by omega) (by omega) (by omega) (by omega) hef
  · intro e f p q he hf hp hq hne
    exact ⟨fun h => n1 f q e p (by omega) (by omega) (by omega) (by omega) (by omega) h.symm,
      fun h => n3 f q 0 e p (by omega) (by omega) o (by omega) (by omega) (by omega) h.symm,
      hI _ (H.z1 e (by omega) p (by omega)).1 _ (H.z1 f (by omega) q (by omega)).1,
      fun h => n4 f q 0 e p (by omega) (by omega) o (by omega) (by omega) (by omega) h.symm,
      n9 e p 0 f q 0 (by omega) (by omega) o (by omega) (by omega) o hne⟩

end PTDMAXP
