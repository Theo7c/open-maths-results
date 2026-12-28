import Mathlib

/-! Subgroups of `∏ ZMod (q i ^ a i)`. -/

namespace ABSCEN

open Finset

/-- `X[r] ∩ r^(t-1) X`; its order counts the cyclic factors of order at least `r ^ t`. -/
def soc (r t : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  (nsmulAddMonoidHom (α := X) r).ker ⊓ (nsmulAddMonoidHom (α := X) (r ^ (t - 1))).range

theorem mem_soc {r t : ℕ} {X : Type*} [AddCommGroup X] {x : X} :
    x ∈ soc r t X ↔ r • x = 0 ∧ ∃ y, r ^ (t - 1) • y = x := by
  simp [soc, AddMonoidHom.mem_ker]

theorem card_soc_le {r t : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite Y]
    (f : X →+ Y) (hf : Function.Injective f) : Nat.card (soc r t X) ≤ Nat.card (soc r t Y) := by
  refine Nat.card_le_card_of_injective (fun x : soc r t X => (⟨f x, ?_⟩ : soc r t Y)) ?_
  · obtain ⟨h1, y, h2⟩ := mem_soc.mp x.2
    exact mem_soc.mpr ⟨by rw [← map_nsmul, h1, map_zero], f y, by rw [← map_nsmul, h2]⟩
  · intro a b h
    exact Subtype.ext (hf (congrArg Subtype.val h))

theorem card_soc_pi {ι : Type*} [Fintype ι] (r t : ℕ) (X : ι → Type*) [∀ i, AddCommGroup (X i)] :
    Nat.card (soc r t (∀ i, X i)) = ∏ i, Nat.card (soc r t (X i)) := by
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun x i => ⟨x.1 i, ?_⟩
      invFun := fun x => ⟨fun i => x i, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  · obtain ⟨h1, y, h2⟩ := mem_soc.mp x.2
    exact mem_soc.mpr ⟨congrFun h1 i, y i, congrFun h2 i⟩
  · choose h1 y h2 using fun i => mem_soc.mp (x i).2
    exact mem_soc.mpr ⟨funext h1, y, funext h2⟩

theorem card_soc_zmod {r t q a : ℕ} (hr : r.Prime) (hq : q.Prime) (ht : 1 ≤ t) :
    Nat.card (soc r t (ZMod (q ^ a))) = if q = r ∧ t ≤ a then r else 1 := by
  classical
  have : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  split_ifs with h
  · obtain ⟨rfl, hta⟩ := h
    apply le_antisymm
    · refine le_trans ?_ (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (q ^ a)) hq.pos)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _, (mem_soc.mp (mem_filter.mp hx).2).1⟩
    · have hx : ((q ^ (a - 1) : ℕ) : ZMod (q ^ a)) ∈ soc q t (ZMod (q ^ a)) := by
        refine mem_soc.mpr ⟨?_, ((q ^ (a - t) : ℕ) : ZMod (q ^ a)), ?_⟩
        · rw [nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel (ht.trans hta),
            ZMod.natCast_self]
        · rw [nsmul_eq_mul, ← Nat.cast_mul, ← pow_add]
          congr 2; omega
      have h0 : (⟨_, hx⟩ : soc q t (ZMod (q ^ a))) ≠ 0 := by
        intro h
        have h2 := congrArg Subtype.val h
        change ((q ^ (a - 1) : ℕ) : ZMod (q ^ a)) = 0 at h2
        rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hq.one_lt] at h2
        omega
      have h1 : addOrderOf (⟨_, hx⟩ : soc q t (ZMod (q ^ a))) = q := by
        have : Fact q.Prime := ⟨hq⟩
        exact addOrderOf_eq_prime (Subtype.ext (mem_soc.mp hx).1) h0
      exact Nat.le_of_dvd Nat.card_pos (by nth_rewrite 1 [← h1]; exact addOrderOf_dvd_natCard _)
  · rw [Nat.card_eq_one_iff_unique]
    have h0 : ∀ x : soc r t (ZMod (q ^ a)), x = 0 := by
      intro x
      apply Subtype.ext
      change (x : ZMod (q ^ a)) = 0
      obtain ⟨h1, y, h2⟩ := mem_soc.mp x.2
      by_cases hqr : q = r
      · subst hqr
        have h3 : a ≤ t - 1 := by
          have : ¬ t ≤ a := fun h4 => h ⟨rfl, h4⟩
          omega
        rw [← h2, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow q h3), zero_mul]
      · have hu : IsUnit ((r : ℕ) : ZMod (q ^ a)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))
        rw [nsmul_eq_mul] at h1
        exact hu.mul_right_eq_zero.mp h1
    exact ⟨⟨fun x y => by rw [h0 x, h0 y]⟩, ⟨0⟩⟩

theorem card_soc_prod {ι : Type*} [Fintype ι] {r t : ℕ} (q a : ι → ℕ) (hr : r.Prime)
    (hq : ∀ i, (q i).Prime) (ht : 1 ≤ t) :
    Nat.card (soc r t (∀ i, ZMod (q i ^ a i))) = r ^ #{i | q i = r ∧ t ≤ a i} := by
  rw [card_soc_pi, Finset.prod_congr rfl fun i _ => card_soc_zmod hr (hq i) ht, Finset.prod_ite]
  simp

/-- Cyclic factors of a subgroup can be matched with larger cyclic factors of the group. -/
theorem exists_match {ι κ : Type} [Fintype ι] [Fintype κ] (q a : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (r d : κ → ℕ) (hr : ∀ k, (r k).Prime) (hd : ∀ k, 1 ≤ d k)
    (f : (∀ k, ZMod (r k ^ d k)) →+ ∀ i, ZMod (q i ^ a i)) (hf : Function.Injective f) :
    ∃ m : κ → ι, Function.Injective m ∧ ∀ k, q (m k) = r k ∧ d k ≤ a (m k) := by
  classical
  have : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have hcount : ∀ ρ t, ρ.Prime → 1 ≤ t →
      #{k | r k = ρ ∧ t ≤ d k} ≤ #{i | q i = ρ ∧ t ≤ a i} := by
    intro ρ t hρ ht
    have h := card_soc_le (r := ρ) (t := t) f hf
    rw [card_soc_prod r d hρ hr ht, card_soc_prod q a hρ hq ht] at h
    exact (Nat.pow_le_pow_iff_right hρ.one_lt).mp h
  let N : κ → Finset ι := fun k => {i | q i = r k ∧ d k ≤ a i}
  obtain ⟨m, hm1, hm2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro S
    have h1 : (S : Set κ).MapsTo r (S.image r) := fun k hk => by
      exact_mod_cast mem_image_of_mem r hk
    have h2 : (S.biUnion N : Set ι).MapsTo q (S.image r) := fun i hi => by
      obtain ⟨k, hk, hi⟩ := mem_biUnion.mp (by exact_mod_cast hi)
      rw [(mem_filter.mp hi).2.1]; exact_mod_cast mem_image_of_mem r hk
    rw [card_eq_sum_card_fiberwise h1, card_eq_sum_card_fiberwise h2]
    refine sum_le_sum fun ρ hρ => ?_
    obtain ⟨k0, hk0, rfl⟩ := mem_image.mp hρ
    obtain ⟨k, hk, hmin⟩ := exists_min_image {k ∈ S | r k = r k0} d
      ⟨k0, mem_filter.mpr ⟨hk0, rfl⟩⟩
    obtain ⟨hkS, hkr⟩ := mem_filter.mp hk
    calc #{k ∈ S | r k = r k0} ≤ #{l | r l = r k0 ∧ d k ≤ d l} :=
          card_le_card fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2, hmin l hl⟩
      _ ≤ #{i | q i = r k0 ∧ d k ≤ a i} := hcount _ _ (hr k0) (hd k)
      _ ≤ _ := card_le_card fun i hi => by
          obtain ⟨-, h3, h4⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k, hkS,
            mem_filter.mpr ⟨mem_univ _, h3.trans hkr.symm, h4⟩⟩, h3⟩)
  exact ⟨m, hm1, fun k => (mem_filter.mp (hm2 k)).2⟩

/-- Adding or dropping trivial factors. -/
theorem reindex {ι κ : Type} (m : κ → ι) (hm : Function.Injective m)
    (M : ι → ℕ) (L : κ → ℕ) (h1 : ∀ k, M (m k) = L k) (h2 : ∀ i, i ∉ Set.range m → M i = 1) :
    Nonempty ((∀ i, ZMod (M i)) ≃+ ∀ k, ZMod (L k)) := by
  classical
  let F : (∀ i, ZMod (M i)) →+ ∀ k, ZMod (L k) :=
    { toFun := fun v k => ZMod.ringEquivCongr (h1 k) (v (m k))
      map_zero' := by funext k; simp
      map_add' := fun v w => by funext k; simp }
  refine ⟨AddEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro v w h
    funext i
    by_cases hi : i ∈ Set.range m
    · obtain ⟨k, rfl⟩ := hi
      exact (ZMod.ringEquivCongr (h1 k)).injective (congrFun h k)
    · have : Subsingleton (ZMod (M i)) := by rw [h2 i hi]; infer_instance
      exact Subsingleton.elim _ _
  · intro w
    refine ⟨fun i => if h : ∃ k, m k = i then
      h.choose_spec ▸ (ZMod.ringEquivCongr (h1 h.choose)).symm (w h.choose) else 0, ?_⟩
    funext k
    change ZMod.ringEquivCongr (h1 k) _ = w k
    have h : ∃ k', m k' = m k := ⟨k, rfl⟩
    dsimp only
    rw [dite_eq_left h, ← RingEquiv.eq_symm_apply]
    have key : ∀ (k' : κ) (h' : m k' = m k),
        (h' ▸ (ZMod.ringEquivCongr (h1 k')).symm (w k') : ZMod (M (m k))) =
          (ZMod.ringEquivCongr (h1 k)).symm (w k) := by
      intro k' h'
      obtain rfl := hm h'
      rfl
    exact key _ _

/-- A finite abelian group as a product of nontrivial cyclic groups of prime power order. -/
theorem structure_pi (X : Type) [AddCommGroup X] [Finite X] :
    ∃ (κ : Type) (_ : Fintype κ) (r d : κ → ℕ), (∀ k, (r k).Prime) ∧ (∀ k, 1 ≤ d k) ∧
      Nonempty (X ≃+ ∀ k, ZMod (r k ^ d k)) := by
  classical
  obtain ⟨κ, _, r, hr, d, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite X
  let e2 : (DirectSum κ fun k => ZMod (r k ^ d k)) ≃+ ∀ k, ZMod (r k ^ d k) :=
    DirectSum.addEquivProd _
  obtain ⟨e3⟩ := reindex (Subtype.val : {k // 1 ≤ d k} → κ) Subtype.val_injective
    (fun k => r k ^ d k) (fun k => r k ^ d k) (fun _ => rfl) (by
      intro k hk
      have : ¬ 1 ≤ d k := fun h => hk ⟨⟨k, h⟩, rfl⟩
      rw [show d k = 0 by omega, pow_zero])
  exact ⟨{k // 1 ≤ d k}, inferInstance, fun k => r k, fun k => d k, fun k => hr k, fun k => k.2,
    ⟨(e.trans e2).trans e3⟩⟩

/-- The type of a subgroup. -/
theorem subgroup_type {ι : Type} [Fintype ι] (q a : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (X : Type) [AddCommGroup X] [Finite X] (f : X →+ ∀ i, ZMod (q i ^ a i))
    (hf : Function.Injective f) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ a i) ∧ Nonempty (X ≃+ ∀ i, ZMod (q i ^ c i)) := by
  classical
  obtain ⟨κ, _, r, d, hr, hd, ⟨e⟩⟩ := structure_pi X
  obtain ⟨m, hm, h⟩ := exists_match q a hq r d hr hd (f.comp e.symm.toAddMonoidHom)
    (hf.comp e.symm.injective)
  refine ⟨Function.extend m d 0, fun i => ?_, ?_⟩
  · by_cases hi : ∃ k, m k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [hm.extend_apply]; exact (h k).2
    · rw [Function.extend_apply' _ _ _ hi]; exact Nat.zero_le _
  · obtain ⟨e3⟩ := reindex m hm (fun i => q i ^ Function.extend m d 0 i) (fun k => r k ^ d k)
      (fun k => by rw [hm.extend_apply, (h k).1])
      (fun i hi => by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, pow_zero])
    exact ⟨e.trans e3.symm⟩

/-- Every finite abelian group, padded with trivial factors to at least two factors. -/
theorem group_type (X : Type) [AddCommGroup X] [Finite X] :
    ∃ (n : ℕ) (q a : Fin (n + 2) → ℕ), (∀ i, (q i).Prime) ∧
      Nonempty (X ≃+ ∀ i, ZMod (q i ^ a i)) := by
  classical
  obtain ⟨κ, _, r, d, hr, hd, ⟨e⟩⟩ := structure_pi X
  let m : κ → Fin (Fintype.card κ + 2) := fun k => Fin.castAdd 2 (Fintype.equivFin κ k)
  have hm : Function.Injective m :=
    (Fin.castAdd_injective _ _).comp (Fintype.equivFin κ).injective
  refine ⟨Fintype.card κ, Function.extend m r fun _ => 2, Function.extend m d 0, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ k, m k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [hm.extend_apply]; exact hr k
    · rw [Function.extend_apply' _ _ _ hi]; exact Nat.prime_two
  · obtain ⟨e3⟩ := reindex m hm
      (fun i => Function.extend m r (fun _ => 2) i ^ Function.extend m d 0 i) (fun k => r k ^ d k)
      (fun k => by rw [hm.extend_apply, hm.extend_apply])
      (fun i hi => by rw [Function.extend_apply' (f := m) d 0 i hi, Pi.zero_apply, pow_zero])
    exact ⟨e.trans e3.symm⟩

end ABSCEN
