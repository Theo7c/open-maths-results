import UFDN.Inv

/-! The limit ring and the final theorems (paper, Section 4). -/

namespace UFDN
universe u
noncomputable section
variable {k : Type u} [Field k]

/-- the elements split at some stage -/
def Bad (N : ℕ) (R : Subalgebra k (A k)) (a : A k) : Prop :=
  Atom R a ∧ 2 ≤ deg wt a ∧ ¬ ∃ c : k, a = al c * pp k N

open Classical in
/-- the chain of rings; `en` enumerates the big ring -/
def Rn (N : ℕ) (en : ℕ → A k) : ℕ → Subalgebra k (A k)
  | 0 => Rstart k N
  | m + 1 => if h : Bad N (Rn N en m) (en m.unpair.1) then
      Split (Rn N en m) (en m.unpair.1) h.1.1 (m, 1) else Rn N en m

variable {N : ℕ} {en : ℕ → A k}

theorem Rn_inv (hN : 2 ≤ N) (m : ℕ) : Inv N m (Rn N en m) := by
  induction m with
  | zero => exact Inv_start N hN
  | succ m ih =>
    rw [Rn]
    split_ifs with h
    · exact ih.step h.1 h.2.1 h.2.2
    · exact ih.succ

theorem Rn_mono (hN : 2 ≤ N) : Monotone (Rn N en) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [Rn]
  split_ifs with h
  · exact le_Split ((Rn_inv hN m).fresh m le_rfl)
  · exact le_rfl

/-- the limit ring `S` -/
def SS (N : ℕ) (en : ℕ → A k) : Subalgebra k (A k) := ⨆ m, Rn N en m

theorem mem_SS (hN : 2 ≤ N) {f : A k} : f ∈ SS N en ↔ ∃ m, f ∈ Rn N en m := by
  rw [← SetLike.mem_coe, SS, Subalgebra.coe_iSup_of_directed (Rn_mono hN).directed_le,
    Set.mem_iUnion]
  rfl

theorem Rn_le (m : ℕ) : Rn N en m ≤ SS N en := le_iSup (Rn N en) m

theorem SS_gd (hN : 2 ≤ N) : GD 1 (SS N en) := by
  intro f hf h0
  obtain ⟨m, hm⟩ := (mem_SS hN).mp hf
  exact (Rn_inv hN m).gd f hm h0

theorem finset_stage (hN : 2 ≤ N) {ι : Type*} (s : Finset ι) (f : ι → A k)
    (h : ∀ i ∈ s, f i ∈ SS N en) : ∃ M, ∀ m ≥ M, ∀ i ∈ s, f i ∈ Rn N en m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨M, hM⟩ := ih fun i hi => h i (by simp [hi])
    obtain ⟨M', hM'⟩ := (mem_SS hN).mp (h a (by simp))
    refine ⟨max M M', fun m hm i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Rn_mono hN (le_trans (le_max_right _ _) hm) hM'
    · exact hM m (le_trans (le_max_left _ _) hm) i hi

theorem SS_icl (hN : 2 ≤ N) : IsIntegrallyClosed (SS N en) := by
  let ψ : SS N en →+* KK k := (algebraMap (A k) (KK k)).comp (SS N en).val.toRingHom
  refine icl_of_elem ψ (fun s t h => Subtype.ext (io_inj h)) fun F G z hG h hz => ?_
  obtain ⟨p, hp, hp'⟩ := hz
  obtain ⟨M1, h1⟩ := finset_stage hN p.support (fun i => (p.coeff i : A k))
    fun i _ => (p.coeff i).2
  obtain ⟨M2, h2⟩ := (mem_SS hN).mp F.2
  obtain ⟨M3, h3⟩ := (mem_SS hN).mp G.2
  let m := max M1 (max M2 M3)
  have hF : (F : A k) ∈ Rn N en m := Rn_mono hN (by simp [m]) h2
  have hG1 : (G : A k) ∈ Rn N en m := Rn_mono hN (by simp [m]) h3
  let ι : Rn N en m →+* SS N en := (Subalgebra.inclusion (Rn_le m)).toRingHom
  have hl : p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    by_cases hi : i ∈ p.support
    · exact ⟨⟨_, h1 m (le_max_left _ _) i hi⟩, Subtype.ext rfl⟩
    · exact ⟨0, by rw [map_zero, Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  have := (Rn_inv (en := en) hN m).icl
  obtain ⟨H, hH⟩ := icl_elem (ψ.comp ι) (fun s t h => Subtype.ext (io_inj h))
    (F := ⟨F, hF⟩) (G := ⟨G, hG1⟩)
    (fun h => hG (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))) (z := z) h
    ⟨q, hqm, by rw [← Polynomial.eval₂_map, hq, hp']⟩
  exact ⟨ι H, hH⟩

theorem Atom.anti {R S : Subalgebra k (A k)} (h : R ≤ S) {q : A k} (hq : Atom S q) (hR : q ∈ R) :
    Atom R q := ⟨hR, hq.2.1, hq.2.2.1, fun f hf g hg => hq.2.2.2 f (h hf) g (h hg)⟩

theorem SS_atom_p (hN : 2 ≤ N) : Atom (SS N en) (pp k N) := by
  have h0 := (Rn_inv (en := en) hN 0).atom
  refine ⟨Rn_le 0 h0.1, h0.2.1, h0.2.2.1, fun f hf g hg e => ?_⟩
  obtain ⟨m, hm⟩ := (mem_SS hN).mp hf
  obtain ⟨m', hm'⟩ := (mem_SS hN).mp hg
  exact (Rn_inv (en := en) hN (max m m')).atom.2.2.2 f (Rn_mono hN (le_max_left _ _) hm) g
    (Rn_mono hN (le_max_right _ _) hm') e

/-- every atom of `S` has degree one or is associate to `p` -/
theorem SS_atoms (hN : 2 ≤ N) (hen : Function.Surjective en) {a : A k} (ha : Atom (SS N en) a) :
    deg wt a = 1 ∨ ∃ c : k, a = al c * pp k N := by
  by_contra hc
  push Not at hc
  have hd : 2 ≤ deg wt a := by
    have := ha.2.2.1
    have := hc.1
    omega
  obtain ⟨M, hM⟩ := (mem_SS hN).mp ha.1
  obtain ⟨n, rfl⟩ := hen a
  let m := Nat.pair n M
  have hm1 : m.unpair.1 = n := by simp [m]
  have hmem : en n ∈ Rn N en m := Rn_mono hN (Nat.right_le_pair n M) hM
  have hat := ha.anti (Rn_le m) hmem
  have hb : Bad N (Rn N en m) (en m.unpair.1) := by
    rw [hm1]; exact ⟨hat, hd, fun ⟨c, h⟩ => hc.2 c h⟩
  have hs : Rn N en (m + 1) = Split (Rn N en m) (en m.unpair.1) hb.1.1 (m, 1) := by
    rw [Rn, dite_eq_left hb]
  have hF := (Rn_inv (en := en) hN m).fresh m le_rfl
  have hx : X (m, 1) 1 ∈ SS N en := Rn_le (m + 1) (hs ▸ X_mem_Split (by norm_num))
  have hy : en m.unpair.1 * X (m, 1) (-1) ∈ SS N en := Rn_le (m + 1) (hs ▸ y_mem_Split hF)
  rw [hm1] at hy
  have h1 := ha.2.2.2 _ hx _ hy xy_eq.symm
  rw [deg_mul wt ha.2.1 (X_ne _ _), deg_X, deg_X, wt_single, wt_single] at h1
  have h2 : ((((m, 1) : Ix).2 : ℕ) : ℤ) = 1 := Nat.cast_one
  rw [h2] at h1
  omega

theorem deg_prod {ι : Type*} (s : Finset ι) (f : ι → A k) (h : ∀ i, f i ≠ 0) :
    deg wt (∏ i ∈ s, f i) = ∑ i ∈ s, deg wt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deg_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      deg_mul wt (h a) (Finset.prod_ne_zero_iff.mpr fun i _ => h i), ih]

theorem SS_quasi (hN : 2 ≤ N) (hen : Function.Surjective en) {n : ℕ} (hn : n ≤ N) :
    QuasiFactorial n (SS N en) := by
  classical
  intro α β hα hβ e
  have hG := SS_gd (en := en) hN
  let P : A k → Prop := fun a => ∃ c : k, a = al c * pp k N
  have hp0 : pp k N ≠ 0 := X_ne _ _
  have hPd : ∀ {a : A k}, a ≠ 0 → P a → ∃ c : k, c ≠ 0 ∧ a = al c * pp k N := by
    rintro a h0 ⟨c, hc⟩
    exact ⟨c, by rintro rfl; rw [al, map_zero, zero_mul] at hc; exact h0 hc, hc⟩
  have aα := fun i => (irr_iff hG _).mp (hα i)
  have aβ := fun i => (irr_iff hG _).mp (hβ i)
  have hdeg : ∀ γ : Fin n → SS N en, (∀ i, Atom (SS N en) (γ i : A k)) →
      deg wt (∏ i, (γ i : A k)) = n + N * (Fintype.card {i // P (γ i)} : ℤ) := by
    intro γ hγ
    rw [deg_prod _ _ fun i => (hγ i).2.1, Fintype.card_subtype, Finset.card_filter]
    have : ∀ i, deg wt (γ i : A k) = 1 + N * (if P (γ i) then 1 else 0) := by
      intro i
      split_ifs with h
      · obtain ⟨c, hc, h⟩ := hPd (hγ i).2.1 h
        rw [h, deg_mul wt (al_ne hc) hp0, deg_al, deg_pp]; ring
      · rcases SS_atoms hN hen (hγ i) with h1 | h1
        · rw [h1]; ring
        · exact absurd h1 h
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have e' : ∏ i, (α i : A k) = ∏ i, (β i : A k) := by
    have := congrArg Subtype.val e
    rwa [coe_fprod, coe_fprod] at this
  have hcard : Fintype.card {i // P (α i)} = Fintype.card {i // P (β i)} := by
    have h1 := hdeg α aα
    rw [e', hdeg β aβ] at h1
    have h2 : (N : ℤ) ≠ 0 := by omega
    have := mul_left_cancel₀ h2 (add_left_cancel h1)
    exact_mod_cast this.symm
  -- the product of the `p`-associates is a constant times a power of `p`
  have hpart : ∀ γ : Fin n → SS N en, (∀ i, Atom (SS N en) (γ i : A k)) →
      ∃ c : k, c ≠ 0 ∧ ∏ i : {i // P (γ i)}, (γ i : A k) =
        al c * pp k N ^ Fintype.card {i // P (γ i)} := by
    intro γ hγ
    choose c hc hc' using fun i : {i // P (γ i)} => hPd (hγ i).2.1 i.2
    refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr fun i _ => hc i, ?_⟩
    rw [Finset.prod_congr rfl fun i _ => hc' i, Finset.prod_mul_distrib, Finset.prod_const,
      al, map_prod, Finset.card_univ]
  obtain ⟨c, hc, h1⟩ := hpart α aα
  obtain ⟨d, hd, h2⟩ := hpart β aβ
  have h3 := Fintype.prod_subtype_mul_prod_subtype (fun i => P (α i)) (fun i => (α i : A k))
  have h4 := Fintype.prod_subtype_mul_prod_subtype (fun i => P (β i)) (fun i => (β i : A k))
  have h5 : ∏ i : {i // ¬ P (α i)}, (α i : A k) =
      al (c⁻¹ * d) * ∏ i : {i // ¬ P (β i)}, (β i : A k) := by
    rw [← h3, ← h4, h1, h2, ← hcard] at e'
    apply mul_left_cancel₀ (mul_ne_zero (al_ne hc) (pow_ne_zero (Fintype.card {i // P (α i)}) hp0))
    rw [e']
    have : (al c * al (c⁻¹ * d) : A k) = al d := by
      rw [al, al, al, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [← this]; ring
  obtain ⟨M1, g1⟩ := finset_stage hN Finset.univ (fun i => (α i : A k)) fun i _ => (α i).2
  obtain ⟨M2, g2⟩ := finset_stage hN Finset.univ (fun i => (β i : A k)) fun i _ => (β i).2
  have cle : ∀ (Q : Fin n → Prop) [DecidablePred Q], Fintype.card {i // Q i} ≤ N := fun Q _ =>
    ((Fintype.card_subtype_le Q).trans_eq (Fintype.card_fin n)).trans hn
  obtain ⟨σ, hσ⟩ := lemma3 (Rn_inv (en := en) hN (max M1 M2)) (cle _) (cle _)
    (fun i : {i // ¬ P (α i)} => (α i : A k)) (fun i : {i // ¬ P (β i)} => (β i : A k))
    (fun i => g1 _ (le_max_left _ _) _ (Finset.mem_univ _))
    (fun i => g2 _ (le_max_right _ _) _ (Finset.mem_univ _))
    (fun i => (SS_atoms hN hen (aα i)).resolve_right i.2)
    (fun i => (SS_atoms hN hen (aβ i)).resolve_right i.2)
    (mul_ne_zero (inv_ne_zero hc) hd) h5
  have assoc : ∀ {s t : SS N en} {c : k}, c ≠ 0 → (s : A k) = al c * t → Associated s t := by
    intro s t c hc h
    have : s = algebraMap k (SS N en) c * t := Subtype.ext h
    rw [this]
    exact assoc_mul ((IsUnit.mk0 c hc).map (algebraMap k (SS N en))) _
  let τ : {i // P (α i)} ≃ {i // P (β i)} := Fintype.equivOfCardEq hcard
  refine ⟨Equiv.subtypeCongr τ σ, fun i => ?_⟩
  by_cases hi : P (α i)
  · have : Equiv.subtypeCongr τ σ i = τ ⟨i, hi⟩ := by simp [Equiv.subtypeCongr, hi]
    rw [this]
    obtain ⟨c, hc, h⟩ := hPd (aα i).2.1 hi
    obtain ⟨d, hd, h'⟩ := hPd (aβ (τ ⟨i, hi⟩)).2.1 (τ ⟨i, hi⟩).2
    refine assoc (c := c * d⁻¹) (mul_ne_zero hc (inv_ne_zero hd)) ?_
    have : (al (c * d⁻¹) * al d : A k) = al c := by
      rw [al, al, al, ← map_mul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    rw [h, h', ← mul_assoc, this]
  · have : Equiv.subtypeCongr τ σ i = σ ⟨i, hi⟩ := by simp [Equiv.subtypeCongr, hi]
    rw [this]
    obtain ⟨c, hc, h⟩ := hσ ⟨i, hi⟩
    exact assoc hc h

theorem GD.bfd {R : Subalgebra k (A k)} (hG : GD 1 R) : BoundedFactorization R := by
  have pos : ∀ {s : R}, s ≠ 0 → ¬ IsUnit s → 0 < deg wt (s : A k) := by
    intro s h0 h1
    have := hG.nonneg (by norm_num) s.2
    have : deg wt (s : A k) ≠ 0 := fun h => h1 ((isUnit_iff_deg hG h0).mpr h)
    omega
  have dm : ∀ {s t : R}, s ≠ 0 → t ≠ 0 →
      deg wt ((s * t : R) : A k) = deg wt (s : A k) + deg wt (t : A k) := fun hs ht =>
    deg_mul wt (fun h => hs (Subtype.ext h)) (fun h => ht (Subtype.ext h))
  constructor
  · have : ∀ n : ℕ, ∀ s : R, s ≠ 0 → ¬ IsUnit s → deg wt (s : A k) ≤ n →
        ∃ m : Multiset R, (∀ a ∈ m, Irreducible a) ∧ m.prod = s := by
      intro n
      induction n with
      | zero => intro s h0 h1 h2; have := pos h0 h1; omega
      | succ n ih =>
        intro s h0 h1 h2
        by_cases hi : Irreducible s
        · exact ⟨{s}, by simpa using hi, by simp⟩
        · have : ∃ f g : R, s = f * g ∧ ¬ IsUnit f ∧ ¬ IsUnit g := by
            by_contra hc
            push Not at hc
            exact hi ⟨h1, fun f g e => or_iff_not_imp_left.mpr fun hf => hc f g e hf⟩
          obtain ⟨f, g, rfl, hf, hg⟩ := this
          have hf0 := left_ne_zero_of_mul h0
          have hg0 := right_ne_zero_of_mul h0
          rw [dm hf0 hg0] at h2
          have p1 := pos hf0 hf
          have p2 := pos hg0 hg
          push_cast at h2
          obtain ⟨m1, a1, b1⟩ := ih f hf0 hf (by omega)
          obtain ⟨m2, a2, b2⟩ := ih g hg0 hg (by omega)
          exact ⟨m1 + m2, fun a ha => (Multiset.mem_add.mp ha).elim (a1 a) (a2 a),
            by rw [Multiset.prod_add, b1, b2]⟩
    intro s h0 h1
    exact this (deg wt (s : A k)).toNat s h0 h1 (by omega)
  · intro s h0 h1
    refine ⟨(deg wt (s : A k)).toNat, fun m hm e => ?_⟩
    have : ∀ m : Multiset R, (∀ a ∈ m, ¬ IsUnit a) → m.prod ≠ 0 →
        (Multiset.card m : ℤ) ≤ deg wt ((m.prod : R) : A k) := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _ _; simp [deg_one]
      | cons a m ih =>
        intro h hp
        rw [Multiset.prod_cons] at hp ⊢
        have ha0 := left_ne_zero_of_mul hp
        have hm0 := right_ne_zero_of_mul hp
        have := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)) hm0
        have := pos ha0 (h a (Multiset.mem_cons_self a m))
        rw [dm ha0 hm0, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        omega
    have := this m hm (e ▸ h0)
    rw [e] at this
    omega

theorem SS_not_ufd (hN : 2 ≤ N) : ¬ UniqueFactorizationMonoid (SS N en) := by
  intro _
  have h0 := Rn_inv (en := en) hN 0
  have hp := SS_atom_p (en := en) hN
  have hpr := ((irr_iff (SS_gd hN) ⟨_, hp.1⟩).mpr hp).prime
  have hd : (⟨pp k N, hp.1⟩ : SS N en) ∣ ⟨qq k N, Rn_le 0 h0.q_mem⟩ * ⟨qq k N, Rn_le 0 h0.q_mem⟩ :=
    ⟨⟨ww k N, Rn_le 0 h0.w_mem⟩, Subtype.ext (pw_eq N).symm⟩
  have : (⟨pp k N, hp.1⟩ : SS N en) ∣ ⟨qq k N, Rn_le 0 h0.q_mem⟩ := (hpr.dvd_or_dvd hd).elim id id
  obtain ⟨⟨s, hs⟩, e⟩ := this
  obtain ⟨m, hm⟩ := (mem_SS hN).mp hs
  exact (Rn_inv (en := en) hN m).ndvd ⟨s, hm, congrArg Subtype.val e⟩

theorem countable_A [Countable k] : Countable (A k) :=
  (AddMonoidAlgebra.coeff_injective (R := k) (M := E)).countable

/-- **The Theorem.** -/
theorem main : MainStatement.{u} := by
  intro N hN k _ _
  have := countable_A (k := k)
  obtain ⟨en, hen⟩ := exists_surjective_nat (A k)
  exact ⟨SS N en, inferInstance, inferInstance, inferInstance, (SS_gd hN).bfd,
    isUnit_iff (SS_gd hN), SS_icl hN, fun n _ hn => SS_quasi hN hen hn, SS_not_ufd hN⟩

theorem quasiTwo : QuasiTwoStatement := by
  obtain ⟨S, i1, i2, _, h1, _, _, h2, h3⟩ := main 2 le_rfl ℚ
  exact ⟨S, i1, i2, h1.1, h2 2 le_rfl le_rfl, h3⟩

theorem noFiniteSet : NoFiniteSetStatement := by
  intro F
  obtain ⟨S, i1, i2, _, h1, _, _, h2, h3⟩ := main (max 2 (F.sup id)) (le_max_left _ _) ℚ
  refine ⟨S, i1, i2, h1.1, fun n hn => ?_, h3⟩
  have hle : n ≤ F.sup id := Finset.le_sup (f := id) hn
  match n, hle with
  | 0, _ => exact quasi_zero S
  | 1, _ => exact quasi_one S
  | n + 2, hle => exact h2 _ (by omega) (le_trans hle (le_max_right _ _))

/-- Sanity check: in a UFD every `QuasiFactorial n` holds. -/
theorem quasi_of_ufd (S : Type u) [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (n : ℕ) :
    QuasiFactorial n S := by
  intro α β hα hβ e
  exact equiv_of_assoc α β hα hβ (e ▸ Associated.refl _)

end
end UFDN

#print axioms UFDN.main
#print axioms UFDN.quasiTwo
#print axioms UFDN.noFiniteSet
#print axioms UFDN.not_quasi_two_sqrt
#print axioms UFDN.quasi_of_ufd
