import CSUBDIR.Basic

/-! Countability and finiteness of the set of subdirect products. -/
open Cardinal
namespace CSUBDIR
universe u v
variable {S : Type v} [Semigroup S]

theorem countable_upperSet (α : Type*) [PartialOrder α] [WellQuasiOrderedLE α] [Countable α] :
    Countable (UpperSet α) := by
  have hfin : ∀ U : UpperSet α, {x | Minimal (· ∈ U) x}.Finite := fun U =>
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  refine Function.Injective.countable (f := fun U : UpperSet α => (hfin U).toFinset) ?_
  intro U V h
  have h' : ∀ x, Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x := by
    intro x
    have := Finset.ext_iff.1 h x
    simpa using this
  have sub : ∀ U V : UpperSet α, (∀ x, Minimal (· ∈ U) x → Minimal (· ∈ V) x) →
      ∀ x ∈ U, x ∈ V := by
    intro U V hUV x hx
    obtain ⟨m, hm, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) x hx
    exact V.upper hm (hUV m hmin).prop
  ext x
  exact ⟨sub U V (fun x => (h' x).1) x, sub V U (fun x => (h' x).2) x⟩

theorem countable_upperSet_int : Countable (UpperSet ℤ) := by
  let g : Option (Option ℤ) → UpperSet ℤ := fun o =>
    match o with
    | none => ⊥
    | some none => ⊤
    | some (some m) => UpperSet.Ici m
  refine Function.Surjective.countable (f := g) fun U => ?_
  by_cases hne : ∃ z, z ∈ U
  · by_cases hb : ∃ b : ℤ, ∀ z, z ∈ U → b ≤ z
    · obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := (· ∈ U)) hb hne
      refine ⟨some (some m), ?_⟩
      ext z
      exact ⟨fun hz => U.upper (show m ≤ z from hz) hm, fun hz => hmin z hz⟩
    · push Not at hb
      refine ⟨none, ?_⟩
      ext z
      obtain ⟨w, hw, hwz⟩ := hb z
      exact ⟨fun _ => U.upper hwz.le hw, fun _ => trivial⟩
  · push Not at hne
    refine ⟨some none, ?_⟩
    ext z
    exact ⟨fun hz => hz.elim, fun hz => hne z hz⟩

/-- Condition (1) ⇒ (2) of Theorem B, for `C` in any universe. -/
theorem countable_of_absorb [Finite S] {C : Type u} [CommSemigroup C] (hC : SemigroupFG C)
    {n : ℕ} (hn : 0 < n)
    (h : (∀ s t : S, (s : WithOne S) * (t : WithOne S) ^ n = s) ∨
      (∀ s t : S, (t : WithOne S) ^ n * (s : WithOne S) = s)) : Countable (SP C S) := by
  obtain ⟨T, hT, hgen⟩ := hC
  have := hT.fintype
  have : NeZero n := ⟨hn.ne'⟩
  let π : (T → ℕ) → WithOne C := fun v => ∏ i : T, ((i : C) : WithOne C) ^ v i
  have hπ : ∀ v w, π (v + w) = π v * π w := fun v w => by
    simp [π, pow_add, Finset.prod_mul_distrib]
  have hπs : ∀ c : C, ∃ v, π v = c := by
    intro c
    have hc : c ∈ Subsemigroup.closure T := hgen ▸ Subsemigroup.mem_top c
    induction hc using Subsemigroup.closure_induction with
    | mem x hx =>
      classical
      refine ⟨Pi.single ⟨x, hx⟩ 1, ?_⟩
      simp only [π]
      rw [Finset.prod_eq_single ⟨x, hx⟩]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    | mul x y _ _ hx hy =>
      obtain ⟨v, hv⟩ := hx; obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by rw [hπ, hv, hw, WithOne.coe_mul]⟩
  have hstep : ∀ (P : SP C S) (i : T) (c : C) (s : S), (c, s) ∈ P.1 →
      ∃ c' : C, (c' : WithOne C) = c * ((i : C) : WithOne C) ^ n ∧ (c', s) ∈ P.1 := by
    intro P i c s hcs
    obtain ⟨t, ht⟩ := P.2.1 i
    rcases h with h | h
    · have : ∀ m : ℕ, ∃ p ∈ P.1, (p.1 : WithOne C) = c * ((i : C) : WithOne C) ^ m ∧
          (p.2 : WithOne S) = s * (t : WithOne S) ^ m := by
        intro m
        induction m with
        | zero => exact ⟨_, hcs, by simp, by simp⟩
        | succ m ih =>
          obtain ⟨p, hp, h1, h2⟩ := ih
          refine ⟨p * (↑i, t), P.1.mul_mem hp ht, ?_, ?_⟩
          · rw [Prod.fst_mul, WithOne.coe_mul, h1, pow_succ, mul_assoc]
          · rw [Prod.snd_mul, WithOne.coe_mul, h2, pow_succ, mul_assoc]
      obtain ⟨⟨c', s'⟩, hp, h1, h2⟩ := this n
      rw [h] at h2
      obtain rfl : s' = s := by exact_mod_cast h2
      exact ⟨c', h1, hp⟩
    · have : ∀ m : ℕ, ∃ p ∈ P.1, (p.1 : WithOne C) = c * ((i : C) : WithOne C) ^ m ∧
          (p.2 : WithOne S) = (t : WithOne S) ^ m * s := by
        intro m
        induction m with
        | zero => exact ⟨_, hcs, by simp, by simp⟩
        | succ m ih =>
          obtain ⟨p, hp, h1, h2⟩ := ih
          refine ⟨(↑i, t) * p, P.1.mul_mem ht hp, ?_, ?_⟩
          · rw [Prod.fst_mul, WithOne.coe_mul, h1, pow_succ, mul_comm, mul_assoc]
          · rw [Prod.snd_mul, WithOne.coe_mul, h2, pow_succ', mul_assoc]
      obtain ⟨⟨c', s'⟩, hp, h1, h2⟩ := this n
      rw [h] at h2
      obtain rfl : s' = s := by exact_mod_cast h2
      exact ⟨c', h1, hp⟩
  have hbig : ∀ (P : SP C S) (δ : T → ℕ) (c : C) (s : S), (c, s) ∈ P.1 →
      ∃ c' : C, (c' : WithOne C) = c * π (n • δ) ∧ (c', s) ∈ P.1 := by
    intro P δ
    let Q : Submonoid (WithOne C) :=
      { carrier := {z | ∀ (c : C) (s : S), (c, s) ∈ P.1 →
          ∃ c' : C, (c' : WithOne C) = c * z ∧ (c', s) ∈ P.1}
        one_mem' := fun c s hcs => ⟨c, by simp, hcs⟩
        mul_mem' := by
          intro a b ha hb c s hcs
          obtain ⟨c1, h1, h1'⟩ := ha c s hcs
          obtain ⟨c2, h2, h2'⟩ := hb c1 s h1'
          exact ⟨c2, by rw [h2, h1, mul_assoc], h2'⟩ }
    have : π (n • δ) ∈ Q := by
      refine Q.prod_mem fun i _ => ?_
      rw [show (n • δ) i = n * δ i from rfl, pow_mul]
      exact Q.pow_mem (fun c s hcs => hstep P i c s hcs) _
    exact this
  let Φ : SP C S → S → (T → Fin n) → UpperSet (T → ℕ) := fun P s r =>
    ⟨{q | ∃ c : C, (c, s) ∈ P.1 ∧ π (n • q + fun i => (r i : ℕ)) = c}, by
      rintro q q' hq ⟨c, hc, hcq⟩
      obtain ⟨δ, rfl⟩ := exists_add_of_le hq
      obtain ⟨c', h1, h2⟩ := hbig P δ c s hc
      refine ⟨c', h2, ?_⟩
      rw [h1, ← hcq, ← hπ]; congr 1; rw [smul_add]; abel⟩
  have hsub : ∀ P P' : SP C S, Φ P = Φ P' → ∀ p ∈ P.1, p ∈ P'.1 := by
    rintro P P' hPP ⟨c, s⟩ hcs
    obtain ⟨v, hv⟩ := hπs c
    let q : T → ℕ := fun i => v i / n
    let r : T → Fin n := fun i => ⟨v i % n, Nat.mod_lt _ hn⟩
    have hqr : (n • q + fun i => (r i : ℕ)) = v := by
      funext i; exact Nat.div_add_mod (v i) n
    have h1 : q ∈ Φ P s r := ⟨c, hcs, by rw [hqr, hv]⟩
    rw [hPP] at h1
    obtain ⟨c', h2, h3⟩ := h1
    rw [hqr, hv] at h3
    obtain rfl : c = c' := by exact_mod_cast h3
    exact h2
  have := countable_upperSet (T → ℕ)
  exact Function.Injective.countable (f := Φ) fun P P' h =>
    Subtype.ext (SetLike.ext fun p => ⟨hsub P P' h p, hsub P' P h.symm p⟩)

theorem pow_mem_pair {C : Type u} [Monoid C] {P : Subsemigroup (C × S)} {c : C} {s : S}
    (h : (c, s) ∈ P) (m : ℕ) :
    ∃ g : S, (g : WithOne S) = (s : WithOne S) ^ (m + 1) ∧ (c ^ (m + 1), g) ∈ P := by
  induction m with
  | zero => exact ⟨s, by simp, by simpa using h⟩
  | succ m ih =>
    obtain ⟨g, h1, h2⟩ := ih
    exact ⟨g * s, by rw [WithOne.coe_mul, h1, ← pow_succ],
      by simpa [pow_succ] using P.mul_mem h2 h⟩

/-- Proposition 3: `S` simple gives finitely many. -/
theorem simple_finite [Finite S] (hS : Simple S) (G : Type u) [CommGroup G] [Group.FG G] :
    Finite (SP G S) := by
  obtain ⟨n, hn, hid⟩ := exists_pow_idem (W := WithOne S)
  let K : Subgroup G := (powMonoidHom n : G →* G).range
  have hK : Finite (G ⧸ K) := by
    refine CommGroup.finite_of_fg_torsion (G ⧸ K) ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨g, rfl⟩
  have stab : ∀ (P : SP G S) (c d : G) (s : S), (c, s) ∈ P.1 → (c * d ^ n, s) ∈ P.1 := by
    intro P c d s hcs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w, hw⟩ := hS.right s s
    obtain ⟨e, he⟩ := pow_coe (s * w) m
    have hee : e * e = e := by
      have := hid ((s * w : S) : WithOne S)
      rw [he] at this; exact_mod_cast this
    have hse : s * e = s := by
      have : ∀ k : ℕ, (s : WithOne S) * ((s * w : S) : WithOne S) ^ k = s := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← mul_assoc, ih, ← WithOne.coe_mul, ← mul_assoc, hw]
      have := this (m + 1)
      rw [he] at this; exact_mod_cast this
    obtain ⟨x, hx⟩ := P.2.2 e
    obtain ⟨t, ht⟩ := P.2.1 (d * x⁻¹ * x⁻¹)
    have h1 : (d, e * t * e) ∈ P.1 := by
      have := P.1.mul_mem (P.1.mul_mem hx ht) hx
      have e1 : x * (d * x⁻¹ * x⁻¹) * x = d := by
        rw [mul_comm x, inv_mul_cancel_right, inv_mul_cancel_right]
      simpa [e1] using this
    obtain ⟨g, hg, hgP⟩ := pow_mem_pair h1 m
    have hgg : g * g = g := by
      have := hid ((e * t * e : S) : WithOne S)
      rw [← hg] at this; exact_mod_cast this
    have hge : g * e = g := by
      have : (g : WithOne S) * e = g := by
        rw [hg, pow_succ, mul_assoc, ← WithOne.coe_mul (e * t * e), mul_assoc (e * t), hee]
      exact_mod_cast this
    have heg : e * g = g := by
      have : (e : WithOne S) * g = g := by
        rw [hg, pow_succ', ← mul_assoc, ← WithOne.coe_mul e, ← mul_assoc, ← mul_assoc, hee]
      exact_mod_cast this
    have hg' : g = e := by
      obtain ⟨w, hw⟩ := hS.right e g
      rw [heg] at hw
      calc g = g * e := hge.symm
        _ = g * (g * w) := by rw [hw]
        _ = e := by rw [← mul_assoc, hgg, hw]
    have := P.1.mul_mem hcs hgP
    simpa [hg', hse] using this
  let Φ : SP G S → S → Set (G ⧸ K) := fun P s => {q | ∃ c, (c, s) ∈ P.1 ∧ (c : G ⧸ K) = q}
  have hsub : ∀ P P' : SP G S, Φ P = Φ P' → ∀ p ∈ P.1, p ∈ P'.1 := by
    rintro P P' hPP ⟨c, s⟩ hcs
    have h1 : (c : G ⧸ K) ∈ Φ P s := ⟨c, hcs, rfl⟩
    rw [hPP] at h1
    obtain ⟨c', h2, h3⟩ := h1
    obtain ⟨d, hd⟩ := QuotientGroup.eq.1 h3
    have := stab P' c' d s h2
    have hd' : d ^ n = c'⁻¹ * c := hd
    rwa [hd', mul_inv_cancel_left] at this
  exact Finite.of_injective Φ fun P P' h =>
    Subtype.ext (SetLike.ext fun p => ⟨hsub P P' h p, hsub P' P h.symm p⟩)

/-- Rank one, `S` regular. The paper cites the source's Main Theorem here; this is a direct proof. -/
theorem regular_countable [Finite S] (hS : Regular S) (G : Type u) [CommGroup G] [Group.FG G]
    [Countable G] (θ : G →* Multiplicative ℤ) (hθ : {g | θ g = 1}.Finite) :
    Countable (SP G S) := by
  have hker : ∀ g, θ g = 1 → IsOfFinOrder g := by
    intro g hg
    refine isOfFinOrder_iff_pow_eq_one.2 ?_
    obtain ⟨a, b, hab, h⟩ : ∃ a b : ℕ, a ≠ b ∧ g ^ a = g ^ b := by
      have := hθ.to_subtype
      obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun k : ℕ => (⟨g ^ k, by simp [hg]⟩ : {g | θ g = 1}))
      exact ⟨a, b, hab, congrArg Subtype.val h⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm h.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    rw [pow_sub g hlt.le, h, mul_inv_cancel]
  have htor : ∀ g, IsOfFinOrder g → θ g = 1 := by
    intro g hg
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    have h1 : θ g ^ k = 1 := by rw [← map_pow, h, map_one]
    have h2 : k • (θ g).toAdd = 0 := h1
    have h3 : (θ g).toAdd = 0 := by
      rcases smul_eq_zero.1 h2 with h | h
      · omega
      · exact h
    exact h3
  have hquot : ∀ a : G, ¬ IsOfFinOrder a → Finite (G ⧸ Subgroup.zpowers a) := by
    intro a ha
    have ha' : (θ a).toAdd ≠ 0 := fun h => ha (hker a h)
    refine CommGroup.finite_of_fg_torsion _ ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 : IsOfFinOrder (g ^ (θ a).toAdd * (a ^ (θ g).toAdd)⁻¹) := by
      apply hker
      apply Multiplicative.toAdd.injective
      simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_one,
        smul_eq_mul]
      ring
    have h2 := (QuotientGroup.mk' (Subgroup.zpowers a)).isOfFinOrder h1
    have h3 : (QuotientGroup.mk' (Subgroup.zpowers a)) (g ^ (θ a).toAdd * (a ^ (θ g).toAdd)⁻¹)
        = ((g : G ⧸ Subgroup.zpowers a)) ^ (θ a).toAdd := by
      rw [map_mul, map_inv]
      have : (QuotientGroup.mk' (Subgroup.zpowers a)) (a ^ (θ g).toAdd) = 1 :=
        (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩
      rw [this, inv_one, mul_one, map_zpow]; rfl
    rw [h3] at h2
    obtain ⟨k, hk, h4⟩ := isOfFinOrder_iff_pow_eq_one.1 h2
    refine isOfFinOrder_iff_zpow_eq_one.2 ⟨(θ a).toAdd * k, mul_ne_zero ha' (by omega), ?_⟩
    rw [zpow_mul, zpow_natCast, h4]
  let Good : Set (Set G) :=
    {X | X.Finite} ∪ ⋃ a : {a : G // ¬ IsOfFinOrder a}, {X | ∀ x ∈ X, x * a.1 ∈ X}
  have hGood : Good.Countable := by
    refine Set.Countable.union Set.Countable.ofPred_finite (Set.countable_iUnion fun a => ?_)
    have := hquot a.1 a.2
    have := countable_upperSet_int
    have hz : ∀ X : Set G, (∀ x ∈ X, x * a.1 ∈ X) → ∀ (k : ℕ), ∀ x ∈ X, x * a.1 ^ k ∈ X := by
      intro X hX k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih => intro x hx; rw [pow_succ, ← mul_assoc]; exact hX _ (ih x hx)
    let Ψ : {X : Set G | ∀ x ∈ X, x * a.1 ∈ X} → (G ⧸ Subgroup.zpowers a.1) → UpperSet ℤ :=
      fun X q => ⟨{k | q.out * a.1 ^ k ∈ X.1}, by
        intro k l hkl hk
        obtain ⟨m, rfl⟩ := Int.le.dest hkl
        have := hz X.1 X.2 m _ hk
        rwa [mul_assoc, ← zpow_natCast, ← zpow_add] at this⟩
    have hsub : ∀ X Y, Ψ X = Ψ Y → ∀ x ∈ X.1, x ∈ Y.1 := by
      intro X Y hXY x hx
      obtain ⟨k, hk⟩ := QuotientGroup.eq.1
        (QuotientGroup.out_eq' (x : G ⧸ Subgroup.zpowers a.1))
      have hk' : (x : G ⧸ Subgroup.zpowers a.1).out * a.1 ^ k = x := by
        have : a.1 ^ k = (x : G ⧸ Subgroup.zpowers a.1).out⁻¹ * x := hk
        rw [this, mul_inv_cancel_left]
      have h1 : k ∈ Ψ X (x : G ⧸ Subgroup.zpowers a.1) := by
        change _ ∈ X.1; rwa [hk']
      rw [hXY] at h1
      have h2 : (x : G ⧸ Subgroup.zpowers a.1).out * a.1 ^ k ∈ Y.1 := h1
      rwa [hk'] at h2
    exact Set.countable_coe_iff.1 (Function.Injective.countable (f := Ψ) fun X Y h =>
      Subtype.ext (Set.ext fun x => ⟨hsub X Y h x, hsub Y X h.symm x⟩))
  have hmem : ∀ (P : SP G S) (x : S), {g | (g, x) ∈ P.1} ∈ Good := by
    intro P x
    obtain ⟨y, hy⟩ := hS x
    by_cases hA : ∃ a, (a, x * y) ∈ P.1 ∧ ¬ IsOfFinOrder a
    · obtain ⟨a, ha, ha'⟩ := hA
      refine Or.inr (Set.mem_iUnion.2 ⟨⟨a, ha'⟩, fun g hg => ?_⟩)
      have := P.1.mul_mem ha hg
      rw [Prod.mk_mul_mk, hy, mul_comm] at this
      exact this
    · push Not at hA
      left
      obtain ⟨h, hh⟩ := P.2.2 y
      refine Set.Finite.subset (hθ.preimage (f := fun g => g * h) (mul_left_injective h).injOn) ?_
      intro g hg
      exact htor _ (hA _ (P.1.mul_mem hg hh))
  have := hGood.to_subtype
  refine Function.Injective.countable
    (f := fun (P : SP G S) (x : S) => (⟨_, hmem P x⟩ : Good)) ?_
  intro P P' h
  refine Subtype.ext (SetLike.ext ?_)
  rintro ⟨g, x⟩
  exact Set.ext_iff.1 (congrArg Subtype.val (congrFun h x)) g

end CSUBDIR
