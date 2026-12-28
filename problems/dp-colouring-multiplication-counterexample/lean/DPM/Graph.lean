import DPM.Basic
import DPM.Check

/-! The graph `G_a` with `a = n + 2`, `n ≥ 1`. -/
namespace DPM
open Finset

/-- 2-subsets of `{1, ..., 2a}`. -/
abbrev Pr (n : ℕ) := {P : Finset (Fin (2 * (n + 2))) // P.card = 2}

/-- Vertices: `z_1, ..., z_n`, and a copy of the gadget for each choice of 2-subsets. -/
abbrev Vt (n : ℕ) := Fin n ⊕ ((Fin n → Pr n) × HV)

/-- `z_k` is joined to a gadget vertex `v`: always if `v` has degree 2, except the last `z_k`
if `v` is a branch vertex. -/
def J (n : ℕ) (v : HV) (k : Fin n) : Prop := big v = true → k.val + 1 < n

instance (n : ℕ) (v : HV) (k : Fin n) : Decidable (J n v k) := by unfold J; infer_instance

theorem hadj_symm {a b : HV} (h : hadj a b = true) : hadj b a = true := by
  unfold hadj at *; rwa [Bool.or_comm]

theorem hadj_irrefl (a : HV) : ¬ hadj a a = true := by revert a; decide

def GAdj (n : ℕ) : Vt n → Vt n → Prop
  | .inl _, .inl _ => False
  | .inl k, .inr p => J n p.2 k
  | .inr p, .inl k => J n p.2 k
  | .inr p, .inr q => p.1 = q.1 ∧ hadj p.2 q.2 = true

def Gr (n : ℕ) : SimpleGraph (Vt n) where
  Adj := GAdj n
  symm := ⟨by
    rintro (k | p) (l | q) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, hadj_symm h.2⟩⟩
  loopless := ⟨by
    rintro (k | p) h
    · exact h
    · exact hadj_irrefl _ h.2⟩

theorem cardJ (n : ℕ) (hn : 1 ≤ n) (v : HV) :
    Fintype.card {k : Fin n // J n v k} + need v = n + 2 := by
  cases hb : big v
  · have : Fintype.card {k : Fin n // J n v k} = n := by
      rw [Fintype.card_of_subtype univ (fun k => by simp [J, hb])]
      simp
    rw [this]; simp [need, hb]
  · have : Fintype.card {k : Fin n // J n v k} = n - 1 := by
      rw [← Fintype.card_fin (n - 1)]
      refine Fintype.card_congr ⟨fun k => ⟨k.1.val, by have := k.2 hb; omega⟩,
        fun k => ⟨⟨k.val, by omega⟩, fun _ => by have := k.2; simp only; omega⟩, ?_, ?_⟩
      · intro k; rfl
      · intro k; rfl
    rw [this]; simp only [need, hb, ite_true]; omega

/-- `G_a` is `(a,1)`-DP-colorable. -/
theorem pos (n : ℕ) (hn : 1 ≤ n) : DPColorable (Gr n) (n + 2) 1 := by
  classical
  intro W H L hc hL
  obtain ⟨hf, F, hF, hFc⟩ := fibres (by omega) hL
  have hne : ∀ k : Fin n, ∃ g, g ∈ F (.inl k) := fun k =>
    card_pos.1 (by rw [hFc]; omega)
  choose g hg using hne
  have step : ∀ P : Fin n → Pr n, ∃ s : HV → W, (∀ v, s v ∈ F (.inr (P, v)) ∧
      ∀ k, J n v k → ¬ H.Adj (g k) (s v)) ∧ ∀ a b, hadj a b = true → ¬ H.Adj (s a) (s b) := by
    intro P
    have hk := fun v : HV => keep (F (.inr (P, v))) (univ.filter (J n v)) (fun k w => H.Adj (g k) w)
      (by
        intro k hk w hw w' hw'
        rw [hF] at hw hw'
        exact hc.matching (.inl k) (.inr (P, v)) (mem_filter.1 hk).2 _ ((hF _ _).1 (hg k)) w hw w' hw')
    choose F' hF' hcd hno using hk
    obtain ⟨s, hs, hsa⟩ := lemma1 (R := H.Adj) (fun _ _ h => h.symm) F'
      (by
        intro v
        have h1 := hcd v
        have h2 := cardJ n hn v
        rw [Fintype.card_subtype] at h2
        have h3 : (univ.filter (J n v)).card + need v = n + 2 := by convert h2
        rw [hFc] at h1
        omega)
      (by
        intro a b hab c hc' d hd d' hd'
        exact hc.matching (.inr (P, a)) (.inr (P, b)) ⟨rfl, hab⟩ c ((hF _ _).1 (hF' a hc'))
          d ((hF _ _).1 (hF' b hd)) d' ((hF _ _).1 (hF' b hd')))
    exact ⟨s, fun v => ⟨hF' v (hs v), fun k hk => hno v _ (hs v) k (by simpa using hk)⟩, hsa⟩
  choose s hs hsa using step
  refine colorable_of_choice hc hf (fun | .inl k => {g k} | .inr p => {s p.1 p.2}) ?_ ?_ ?_
  · rintro (k | p) a ha
    · rw [mem_singleton.1 ha]; exact (hF _ _).1 (hg k)
    · rw [mem_singleton.1 ha]; exact (hF _ _).1 (hs p.1 p.2).1
  · rintro (k | p) <;> simp
  · rintro (k | ⟨P, v⟩) (l | ⟨Q, v'⟩) h a ha b hb <;> rw [mem_singleton.1 ha, mem_singleton.1 hb]
    · exact h.elim
    · exact (hs Q v').2 k h
    · exact fun e => (hs P v).2 l h e.symm
    · obtain ⟨h1, h2⟩ := h
      have h1 : P = Q := h1
      subst h1
      exact hsa P v v' h2

/-- Colours of the bad `2a`-fold cover. The two colours of `Q_k` at a gadget vertex are
labelled by the two elements of `P_k`. -/
inductive Co (n : ℕ)
  | z (k : Fin n) (c : Fin (2 * (n + 2)))
  | core (P : Fin n → Pr n) (v : HV) (i : Fin 6) (h : i.val < cs v)
  | q (P : Fin n → Pr n) (v : HV) (k : Fin n) (h : J n v k) (c : Fin (2 * (n + 2)))
      (hc : c ∈ (P k).1)

def base {n : ℕ} : Co n → Vt n
  | .z k _ => .inl k
  | .core P v _ _ => .inr (P, v)
  | .q P v _ _ _ _ => .inr (P, v)

def CAdj {n : ℕ} : Co n → Co n → Prop
  | .z k c, .q _ _ k' _ c' _ => k = k' ∧ c = c'
  | .q _ _ k' _ c' _, .z k c => k = k' ∧ c = c'
  | .core P v i _, .core P' v' i' _ => P = P' ∧ hadj v v' = true ∧ mm v v' i i' = true
  | _, _ => False

theorem CAdj_symm {n : ℕ} (a b : Co n) (h : CAdj a b) : CAdj b a := by
  cases a <;> cases b <;> simp only [CAdj] at h ⊢
  · exact h
  · refine ⟨h.1.symm, hadj_symm h.2.1, ?_⟩
    have := h.2.2
    unfold mm at *; rwa [Bool.or_comm]
  · exact h

theorem CAdj_base {n : ℕ} (a b : Co n) (h : CAdj a b) : (Gr n).Adj (base a) (base b) := by
  cases a <;> cases b <;> simp only [CAdj] at h
  · obtain ⟨rfl, -⟩ := h; assumption
  · exact ⟨h.1, h.2.1⟩
  · obtain ⟨rfl, -⟩ := h; assumption

def CH (n : ℕ) : SimpleGraph (Co n) where
  Adj := CAdj
  symm := ⟨CAdj_symm⟩
  loopless := ⟨fun a h => (Gr n).loopless.irrefl _ (CAdj_base a a h)⟩

theorem CAdj_match {n : ℕ} (a b b' : Co n) (h : CAdj a b) (h' : CAdj a b')
    (e : base b = base b') : b = b' := by
  cases a <;> cases b <;> simp only [CAdj] at h <;> cases b' <;> simp only [CAdj] at h' <;>
    simp only [base, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at e
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨rfl, rfl⟩ := e
    rfl
  · obtain ⟨rfl, rfl⟩ := e
    have := mm_match _ _ h.2.1 _ _ _ (by assumption) (by assumption) (by assumption) h.2.2 h'.2.2
    subst this
    rfl
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    rfl

def CL (n : ℕ) (u : Vt n) : Set (Co n) := {a | base a = u}

theorem cs_pos (v : HV) : 0 < cs v := by revert v; decide
theorem cs_need (v : HV) : cs v = 2 * need v := by revert v; decide

theorem cover (n : ℕ) : IsCover (Gr n) (CH n) (CL n) where
  nonempty := by
    rintro (k | ⟨P, v⟩)
    · exact ⟨.z k ⟨0, by omega⟩, rfl⟩
    · exact ⟨.core P v 0 (cs_pos v), rfl⟩
  disjoint := fun u v h => Set.disjoint_left.2 (by rintro a rfl hb; exact h hb)
  union := by ext x; simp [CL]
  indep := by
    rintro u a rfl b hb - hab
    have h1 := CAdj_base a b hab
    have h2 : base b = base a := hb
    rw [h2] at h1
    exact (Gr n).loopless.irrefl _ h1
  edge := by rintro u v - ⟨a, rfl, b, rfl, h⟩; exact CAdj_base a b h
  matching := by
    rintro u v - a - b hb b' hb' h h'
    exact CAdj_match a b b' h h' (Eq.trans hb (Eq.symm hb'))

theorem fold (n : ℕ) (hn : 1 ≤ n) (u : Vt n) : (CL n u).ncard = 2 * (n + 2) := by
  classical
  rcases u with k | ⟨P, v⟩
  · have : CL n (.inl k) = Co.z k '' Set.univ := by
      ext a; cases a <;> simp [CL, base, eq_comm]
    rw [this, Set.ncard_image_of_injective _ (fun i j h => by simpa using h), Set.ncard_univ]
    simp
  · let f : Fin (cs v) ⊕ (Σ k : {k : Fin n // J n v k}, {c // c ∈ (P k.1).1}) → Co n
      | .inl i => .core P v ⟨i.val, lt_of_lt_of_le i.2 (by cases v <;> decide)⟩ i.2
      | .inr s => .q P v s.1.1 s.1.2 s.2.1 s.2.2
    have hf : Function.Injective f := by
      rintro (i | ⟨⟨k, hk⟩, c, hc⟩) (j | ⟨⟨k', hk'⟩, c', hc'⟩) h
      · simp only [f, Co.core.injEq, Fin.mk.injEq, true_and] at h
        rw [Fin.ext h]
      · simp [f] at h
      · simp [f] at h
      · simp only [f, Co.q.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    have hr : CL n (.inr (P, v)) = f '' Set.univ := by
      ext a
      simp only [Set.image_univ, Set.mem_range]
      constructor
      · intro ha
        cases a with
        | z k c => simp [CL, base] at ha
        | core P' v' i h =>
          simp only [CL, base, Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          exact ⟨.inl ⟨i.val, h⟩, rfl⟩
        | q P' v' k h c hc =>
          simp only [CL, base, Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          exact ⟨.inr ⟨⟨k, h⟩, c, hc⟩, rfl⟩
      · rintro ⟨i | s, rfl⟩ <;> rfl
    rw [hr, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have h2 : ∀ k : {k : Fin n // J n v k}, Fintype.card {c // c ∈ (P k.1).1} = 2 := fun k => by
      rw [Fintype.card_coe]; exact (P k.1).2
    simp only [h2, sum_const, card_univ, smul_eq_mul]
    have := cardJ n hn v
    have := cs_need v
    omega

/-- `G_a` is not `(2a,2)`-DP-colorable. -/
theorem neg (n : ℕ) (hn : 1 ≤ n) : ¬ DPColorable (Gr n) (2 * (n + 2)) 2 := by
  classical
  intro h
  obtain ⟨S, hS, h2⟩ := h (Co n) (CH n) (CL n) (cover n) (fold n hn)
  have ind : ∀ a ∈ S, ∀ b ∈ S, ¬ CAdj a b := fun a ha b hb hab =>
    hS ha hb (SimpleGraph.Adj.ne (G := CH n) hab) hab
  have two : ∀ u, ∃ a b, a ∈ S ∩ CL n u ∧ b ∈ S ∩ CL n u ∧ a ≠ b := fun u =>
    (Set.one_lt_ncard_iff (Set.finite_of_ncard_pos (by have := h2 u; omega))).1 (h2 u)
  have hP : ∀ k : Fin n, ∃ P : Pr n, ∀ c ∈ P.1, Co.z k c ∈ S := by
    intro k
    obtain ⟨a, b, ⟨ha, ha'⟩, ⟨hb, hb'⟩, hab⟩ := two (.inl k)
    rcases a with ⟨ka, c⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> simp [CL, base] at ha'
    rcases b with ⟨kb, d⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> simp [CL, base] at hb'
    subst ha' hb'
    have hcd : c ≠ d := fun e => hab (by rw [e])
    refine ⟨⟨{c, d}, card_pair hcd⟩, fun e he => ?_⟩
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  choose P hP using hP
  refine lemma2 (fun v i => ∃ h : i.val < cs v, Co.core P v i h ∈ S) (fun v i h => h.1) ?_ ?_
  · intro v
    have hcore : ∀ a ∈ S ∩ CL n (.inr (P, v)), ∃ i, ∃ h : i.val < cs v, a = Co.core P v i h := by
      rintro a ⟨ha, ha'⟩
      cases a with
      | z k c => simp [CL, base] at ha'
      | core P' v' i h =>
        simp only [CL, base, Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        exact ⟨i, h, rfl⟩
      | q P' v' k h c hc =>
        simp only [CL, base, Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        exact absurd ⟨rfl, rfl⟩ (ind _ (hP k c hc) _ ha)
    obtain ⟨a, b, ha, hb, hab⟩ := two (.inr (P, v))
    obtain ⟨i, hi, rfl⟩ := hcore a ha
    obtain ⟨j, hj, rfl⟩ := hcore b hb
    exact ⟨i, j, fun e => hab (by subst e; rfl), ⟨hi, ha.1⟩, ⟨hj, hb.1⟩⟩
  · rintro a b hab i j ⟨hi, hi'⟩ ⟨hj, hj'⟩
    by_contra hne
    exact ind _ hi' _ hj' ⟨rfl, hab, by simpa using hne⟩

theorem cardVt (n : ℕ) : Fintype.card (Vt n) = n + 8 * (2 * (n + 2)).choose 2 ^ n := by
  have h8 : Fintype.card HV = 8 := by decide
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, h8, Fintype.card_finset_len,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

end DPM
