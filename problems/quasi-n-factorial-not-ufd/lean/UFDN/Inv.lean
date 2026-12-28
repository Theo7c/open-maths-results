import UFDN.Corr
import UFDN.Norm
import UFDN.Ufd

/-! The starting ring, the invariant kept by each splitting step, and Lemma 3. -/

namespace UFDN
universe u
noncomputable section
variable {k : Type u} [Field k]

/-! ### Units and atoms of a subalgebra -/
theorem coe_fprod (R : Subalgebra k (A k)) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ((∏ i ∈ s, f i : R) : A k) = ∏ i ∈ s, (f i : A k) := map_prod R.val f s
theorem assoc_mul {S : Type*} [CommRing S] {v : S} (hv : IsUnit v) (b : S) :
    Associated (v * b) b := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨w⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩

section
variable {R : Subalgebra k (A k)}

theorem isUnit_iff (hG : GD 1 R) (s : R) :
    IsUnit s ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k R c = s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.exists_right_inv
    have h1 : (s : A k) * t = 1 := congrArg Subtype.val ht
    have hs : (s : A k) ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    have ht : (t : A k) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
    have h2 := deg_mul wt hs ht
    rw [h1, deg_one] at h2
    have := hG.nonneg (by norm_num) s.2
    have := hG.nonneg (by norm_num) t.2
    obtain ⟨c, hc, h3⟩ := hG.const s.2 hs (by omega)
    exact ⟨c, hc, Subtype.ext h3.symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (algebraMap k R)

theorem isUnit_iff_deg (hG : GD 1 R) {s : R} (hs : s ≠ 0) : IsUnit s ↔ deg wt (s : A k) = 0 := by
  rw [isUnit_iff hG]
  constructor
  · rintro ⟨c, -, rfl⟩; exact deg_al wt c
  · intro h
    obtain ⟨c, hc, h⟩ := hG.const s.2 (fun h => hs (Subtype.ext h)) h
    exact ⟨c, hc, Subtype.ext h.symm⟩

theorem irr_iff (hG : GD 1 R) (q : R) : Irreducible q ↔ Atom R (q : A k) := by
  constructor
  · intro h
    have h0 : (q : A k) ≠ 0 := fun e => h.ne_zero (Subtype.ext e)
    refine ⟨q.2, h0, ?_, fun f hf g hg e => ?_⟩
    · have h1 := hG.nonneg (by norm_num) q.2
      have h2 : deg wt (q : A k) ≠ 0 := fun e => h.not_isUnit ((isUnit_iff_deg hG h.ne_zero).mpr e)
      omega
    · have hf0 : (⟨f, hf⟩ : R) ≠ 0 := fun h => h0 (by
        rw [e, show f = 0 from congrArg Subtype.val h, zero_mul])
      have hg0 : (⟨g, hg⟩ : R) ≠ 0 := fun h => h0 (by
        rw [e, show g = 0 from congrArg Subtype.val h, mul_zero])
      exact (h.isUnit_or_isUnit (a := ⟨f, hf⟩) (b := ⟨g, hg⟩) (Subtype.ext e)).imp
        (isUnit_iff_deg hG hf0).mp (isUnit_iff_deg hG hg0).mp
  · rintro ⟨_, h0, h1, h2⟩
    have hq0 : q ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    refine ⟨fun h => ?_, fun f g e => ?_⟩
    · have := (isUnit_iff_deg hG hq0).mp h; omega
    · have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at e; exact hq0 e
      have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact hq0 e
      exact (h2 f f.2 g g.2 (congrArg Subtype.val e)).imp
        (isUnit_iff_deg hG hf0).mpr (isUnit_iff_deg hG hg0).mpr

theorem Atom.of_deg_one (hG : GD 1 R) {q : A k} (hq : q ∈ R) (h : deg wt q = 1) : Atom R q := by
  have h0 : q ≠ 0 := by rintro rfl; simp [deg] at h
  refine ⟨hq, h0, by omega, fun f hf g hg e => ?_⟩
  have h1 := deg_mul wt (f := f) (g := g) (by rintro rfl; rw [zero_mul] at e; exact h0 e)
    (by rintro rfl; rw [mul_zero] at e; exact h0 e)
  rw [← e, h] at h1
  have := hG.nonneg (by norm_num) hf
  have := hG.nonneg (by norm_num) hg
  omega
end

/-! ### The base field -/
theorem Fresh_bot (j : Ix) : Fresh (⊥ : Subalgebra k (A k)) j := by
  intro f hf
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hf
  exact Fr_alg j c
theorem GD_bot (M : ℤ) : GD M (⊥ : Subalgebra k (A k)) := by
  intro f hf _
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hf
  exact Or.inl ⟨c, rfl⟩
def botE : k ≃+* (⊥ : Subalgebra k (A k)) := (Algebra.botEquiv k (A k)).symm.toRingEquiv
theorem ufd_bot : UniqueFactorizationMonoid (⊥ : Subalgebra k (A k)) :=
  (botE (k := k)).toMulEquiv.uniqueFactorizationMonoid inferInstance
theorem icl_bot : IsIntegrallyClosed (⊥ : Subalgebra k (A k)) :=
  @IsIntegrallyClosed.of_equiv k (⊥ : Subalgebra k (A k)) _ _ (botE (k := k)) _

/-! ### The starting ring `k[u, v, v²/u]`, a copy of `k[s², st, t²]` -/
variable (k)
def uu (N : ℕ) : Ix := (0, N + 1)
def vv (N : ℕ) : Ix := (1, N + 1)
theorem uv (N : ℕ) : uu N ≠ vv N := by simp [uu, vv]
def pp (N : ℕ) : A k := X (uu N) 1
def qq (N : ℕ) : A k := X (vv N) 1
/-- `v²/u` -/
def ww (N : ℕ) : A k := X (vv N) 2 * X (uu N) (-1)
def Rstart (N : ℕ) : Subalgebra k (A k) :=
  Split (Poly ⊥ (vv N)) (X (vv N) 2) (X_mem_Poly (by norm_num)) (uu N)
variable {k}

theorem pw_eq (N : ℕ) : pp k N * ww k N = qq k N * qq k N := by
  have h1 : X (uu N) 1 * X (uu N) (-1) = (1 : A k) := by rw [← X_add]; simp
  have h2 : X (vv N) 2 = (X (vv N) 1 * X (vv N) 1 : A k) := by rw [← X_add]; norm_num
  rw [pp, ww, qq, ← h2]; linear_combination (X (vv N) 2) * h1

theorem deg_pp (N : ℕ) : deg wt (pp k N) = N + 1 := by rw [pp, deg_X, wt_single]; simp [uu]
theorem deg_qq (N : ℕ) : deg wt (qq k N) = N + 1 := by rw [qq, deg_X, wt_single]; simp [vv]

theorem GD.mono {M M' : ℤ} (h : M' ≤ M) {R : Subalgebra k (A k)} (hG : GD M R) : GD M' R :=
  fun f hf h0 => (hG f hf h0).imp_right h.trans

/-- What is known about the ring at stage `m`. -/
structure Inv (N m : ℕ) (R : Subalgebra k (A k)) : Prop where
  gd : GD 1 R
  icl : IsIntegrallyClosed R
  atom : Atom R (pp k N)
  q_mem : qq k N ∈ R
  w_mem : ww k N ∈ R
  ndvd : ¬ ∃ s ∈ R, qq k N = pp k N * s
  fresh : ∀ i ≥ m, Fresh R (i, 1)
  like : ∃ (T : Subalgebra k (A k)) (G : A k → A k → Prop), Corr N R T G ∧ GD 1 T ∧
    UniqueFactorizationMonoid T ∧ ∀ i ≥ m, ∀ d, Fresh T (i, d)

theorem Inv_start (N : ℕ) (hN : 2 ≤ N) : Inv N 0 (Rstart k N) := by
  have hv2 : ((vv N).2 : ℤ) = N + 1 := by simp [vv]
  have hu2 : ((uu N).2 : ℤ) = N + 1 := by simp [uu]
  have hd : deg wt (X (vv N) 2 : A k) = 2 * (N + 1) := by rw [deg_X, wt_single, hv2]
  have g1 : GD (N + 1) (Poly (⊥ : Subalgebra k (A k)) (vv N)) :=
    GD_Poly (by omega) (GD_bot _) hv2.ge
  have g2 : GD (N + 1) (Rstart k N) :=
    GD_Split (by omega) g1 (X_ne _ _) hu2.ge (by rw [hd, hu2]; omega)
  have f1 : Fresh (Poly (⊥ : Subalgebra k (A k)) (vv N)) (uu N) := Fresh_Poly (uv N) (Fresh_bot _)
  have hp : pp k N ∈ Rstart k N := X_mem_Split (by norm_num)
  have := icl_bot (k := k)
  have := Poly_icl (k := k) (Fresh_bot (vv N))
  refine ⟨g2.mono (by omega), Split_icl _ f1 (X_ne _ _), ?_, ?_, y_mem_Split f1, ?_, ?_, ?_⟩
  · refine ⟨hp, X_ne _ _, by rw [deg_pp]; omega, fun f hf g hg e => ?_⟩
    have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at e; exact X_ne _ _ e
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact X_ne _ _ e
    have h1 := deg_mul wt hf0 hg0
    rw [← e, deg_pp] at h1
    rcases g2 f hf hf0 with ⟨c, rfl⟩ | h2
    · left; exact deg_al _ _
    · rcases g2 g hg hg0 with ⟨c, rfl⟩ | h3
      · right; exact deg_al _ _
      · omega
  · exact le_Split f1 (X_mem_Poly (by norm_num))
  · rintro ⟨s, hs, e⟩
    have h1 : X (uu N) 1 * X (uu N) (-1) = (1 : A k) := by rw [← X_add]; simp
    have h2 : s = X (vv N) 1 * X (uu N) (-1) := by
      rw [qq, pp] at e; rw [e]; linear_combination -s * h1
    obtain ⟨r, hr, h3⟩ := hs (-1)
    rw [h2, co_fr_X (Fr_X (uv N) 1), ite_eq_left rfl] at h3
    simp only [neg_neg, Int.toNat_one, pow_one] at h3
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at h3; exact X_ne _ _ h3
    have h4 := congrArg (deg wt) h3
    rw [deg_mul wt (X_ne _ _) hr0, hd, deg_X, wt_single, hv2] at h4
    have := g1.nonneg (by omega) hr
    omega
  · intro i _
    have a1 : ((i, 1) : Ix) ≠ uu N := fun h => by have := congrArg Prod.snd h; simp [uu] at this; omega
    have a2 : ((i, 1) : Ix) ≠ vv N := fun h => by have := congrArg Prod.snd h; simp [vv] at this; omega
    exact Fresh_Split a1 (Fresh_Poly a2 (Fresh_bot _))
  · refine ⟨⊥, fun r t => ∃ c : k, r = al c ∧ t = al c, ?_, GD_bot _, ufd_bot,
      fun _ _ _ => Fresh_bot _⟩
    have hle : ∀ c : k, Le wt (al c) (N : ℤ) := fun c => (Le_al c).mono (by omega)
    have hl : ∀ r ∈ Rstart k N, Le wt r N → ∃ c : k, r = al c := by
      intro r hr h
      by_cases h0 : r = 0
      · exact ⟨0, by rw [h0, al, map_zero]⟩
      · rcases g2 r hr h0 with h1 | h1
        · exact h1
        · have := deg_le h0 h; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, fun c => ⟨c, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨c, rfl, rfl⟩; exact Subalgebra.algebraMap_mem _ c
    · rintro _ _ ⟨c, rfl, rfl⟩; exact Subalgebra.algebraMap_mem _ c
    · rintro _ _ ⟨c, rfl, rfl⟩; exact hle c
    · rintro _ _ _ _ ⟨c, rfl, rfl⟩ ⟨c', rfl, rfl⟩
      exact ⟨c + c', by rw [al, al, al, map_add], by rw [al, al, al, map_add]⟩
    · rintro _ _ _ _ _ _ ⟨c, rfl, rfl⟩ ⟨c', rfl, rfl⟩ _ _ _
      exact ⟨c * c', by rw [al, al, al, map_mul], by rw [al, al, al, map_mul]⟩
    · rintro _ _ ⟨c, rfl, rfl⟩ M; rfl
    · intro r hr h
      obtain ⟨c, rfl⟩ := hl r hr h
      exact ⟨_, c, rfl, rfl⟩
    · intro t ht h
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp ht
      exact ⟨_, c, rfl, rfl⟩

theorem Inv.succ {N m : ℕ} {R : Subalgebra k (A k)} (h : Inv N m R) : Inv N (m + 1) R := by
  obtain ⟨T, G, h1, h2, h3, h4⟩ := h.like
  exact ⟨h.gd, h.icl, h.atom, h.q_mem, h.w_mem, h.ndvd, fun i hi => h.fresh i (by omega),
    T, G, h1, h2, h3, fun i hi => h4 i (by omega)⟩

/-- Lemma 2 -/
theorem like_step {N m : ℕ} {R T : Subalgebra k (A k)} {G : A k → A k → Prop} {a b : A k}
    (hC : Corr N R T G) (hR : GD 1 R) (hT : GD 1 T) (hU : UniqueFactorizationMonoid T)
    (hFR : Fresh R (m, 1)) (hFT : Fresh T (m, 1)) (hFT' : ∀ i ≥ m + 1, ∀ d, Fresh T (i, d))
    (ha : a ∈ R) (ha0 : a ≠ 0) (hd : 2 ≤ deg wt a) (hb : b ∈ T) (hp : Prime (⟨b, hb⟩ : T))
    (hbd : deg wt b = deg wt a) (hab : deg wt a ≤ N → G a b) :
    ∃ (T' : Subalgebra k (A k)) (G' : A k → A k → Prop), Corr N (Split R a ha (m, 1)) T' G' ∧
      GD 1 T' ∧ UniqueFactorizationMonoid T' ∧ ∀ i ≥ m + 1, ∀ d, Fresh T' (i, d) := by
  have hb0 : b ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  refine ⟨Split T b hb (m, 1), _, hC.split (by omega) ha hb (d := deg wt a) (by push_cast; omega)
    hR hFR hFT ha0 hb0 rfl hbd hab, GD_Split (by norm_num) hT hb0 (by norm_num)
    (by push_cast; omega), Split_ufd hb hp hFT hT (by norm_num) (by push_cast; omega),
    fun i hi d => Fresh_Split (fun h => ?_) (hFT' i hi d)⟩
  have := congrArg Prod.fst h
  simp at this; omega

theorem Inv.step {N m : ℕ} {R : Subalgebra k (A k)} (h : Inv N m R) {a : A k} (ha : Atom R a)
    (hd : 2 ≤ deg wt a) (hn : ¬ ∃ c : k, a = al c * pp k N) :
    Inv N (m + 1) (Split R a ha.1 (m, 1)) := by
  have hF := h.fresh m le_rfl
  have := h.icl
  have hn' : ¬ ∃ c : k, pp k N = al c * a := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; rw [al, map_zero, zero_mul] at hc; exact X_ne _ _ hc
    refine hn ⟨c⁻¹, ?_⟩
    rw [hc, ← mul_assoc, al, al, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  refine ⟨GD_Split (by norm_num) h.gd ha.2.1 (by norm_num) (by push_cast; omega),
    Split_icl _ hF ha.2.1, Atom_Split h.gd hF h.atom ha.2.2.1 hn', le_Split hF h.q_mem,
    le_Split hF h.w_mem, ndvd_Split hF h.atom.1 h.q_mem h.ndvd,
    fun i hi => Fresh_Split (fun e => ?_) (h.fresh i (by omega)), ?_⟩
  · have := congrArg Prod.fst e
    simp at this; omega
  obtain ⟨T, G, h1, h2, h3, h4⟩ := h.like
  by_cases hdN : deg wt a ≤ N
  · obtain ⟨b, hb⟩ := h1.left a ha.1 ((le_deg wt a).mono hdN)
    have hbd := h1.deg_eq hb ha.2.1
    have hbA := h1.atom h2 hb ha hbd
    exact like_step h1 h.gd h2 h3 hF (h4 m le_rfl 1) (fun i hi => h4 i (by omega)) ha.1 ha.2.1 hd
      hbA.1 ((irr_iff h2 ⟨b, hbA.1⟩).mpr hbA).prime hbd.symm (fun _ => hb)
  · let z : Ix := (m, (deg wt a).toNat)
    have hz : (z.2 : ℤ) = deg wt a := Int.toNat_of_nonneg (by omega)
    have hFz : Fresh T z := h4 m le_rfl _
    have hz1 : ((m, 1) : Ix) ≠ z := fun e => by
      have : 1 = (deg wt a).toNat := congrArg Prod.snd e
      omega
    refine like_step (T := Poly T z) (b := X z 1) (h1.poly h2 (by omega) hFz) h.gd
      (GD_Poly (by norm_num) h2 (by omega)) (Poly_ufd hFz) hF (Fresh_Poly hz1 (h4 m le_rfl 1))
      (fun i hi d => Fresh_Poly (fun e => ?_) (h4 i (by omega) d)) ha.1 ha.2.1 hd
      (X_mem_Poly (by norm_num)) (Poly_prime_X hFz) (by rw [deg_X, wt_single, hz, one_mul])
      (fun h => absurd h hdN)
    have : i = m := congrArg Prod.fst e
    omega

/-! ### Lemma 3 -/

theorem equiv_of_assoc {T : Type*} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (f : ι → T) (g : ι' → T)
    (hf : ∀ i, Irreducible (f i)) (hg : ∀ i, Irreducible (g i))
    (h : Associated (∏ i, f i) (∏ i, g i)) : ∃ e : ι ≃ ι', ∀ i, Associated (f i) (g (e i)) := by
  classical
  have h1 := UniqueFactorizationMonoid.factors_unique
    (f := Finset.univ.val.map f) (g := Finset.univ.val.map g)
    (by simpa using hf) (by simpa using hg) h
  rw [Associates.rel_associated_iff_map_eq_map, Multiset.map_map, Multiset.map_map] at h1
  have h2 : ∀ c : Associates T, Nonempty ({i // Associates.mk (f i) = c} ≃
      {i // Associates.mk (g i) = c}) := by
    intro c
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have := congrArg (Multiset.count c) h1
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, eq_comm] using this
  let e := Equiv.ofFiberEquiv (f := fun i => Associates.mk (f i))
    (g := fun i => Associates.mk (g i)) (fun c => (h2 c).some)
  exact ⟨e, fun i => (Associates.mk_eq_mk_iff_associated.mp
    (Equiv.ofFiberEquiv_map (f := fun i => Associates.mk (f i))
      (g := fun i => Associates.mk (g i)) (fun c => (h2 c).some) i)).symm⟩

theorem Corr.prod {N : ℤ} {R T : Subalgebra k (A k)} {G : A k → A k → Prop} (h : Corr N R T G)
    {ι : Type*} (s : Finset ι) {f g : ι → A k} (H : ∀ i, G (f i) (g i))
    (hd : ∀ i, Le wt (f i) 1) (hs : (s.card : ℤ) ≤ N) :
    G (∏ i ∈ s, f i) (∏ i ∈ s, g i) ∧ Le wt (∏ i ∈ s, f i) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := h.con 1
    have h1 := Le_al (1 : k)
    rw [al, map_one] at this h1
    simpa using ⟨this, h1⟩
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs ⊢
    push_cast at hs ⊢
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨h.mul (H a) h1 (hd a) h2 (by omega), ((hd a).mul h2).mono (by omega)⟩

theorem lemma3 {N m : ℕ} {R : Subalgebra k (A k)} (h : Inv N m R) {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (hι : Fintype.card ι ≤ N) (hι' : Fintype.card ι' ≤ N) (f : ι → A k)
    (g : ι' → A k) (hf : ∀ i, f i ∈ R) (hg : ∀ i, g i ∈ R) (hf1 : ∀ i, deg wt (f i) = 1)
    (hg1 : ∀ i, deg wt (g i) = 1) {c : k} (hc : c ≠ 0) (e : ∏ i, f i = al c * ∏ i, g i) :
    ∃ σ : ι ≃ ι', ∀ i, ∃ c : k, c ≠ 0 ∧ f i = al c * g (σ i) := by
  obtain ⟨T, G, h1, h2, h3, -⟩ := h.like
  have ne : ∀ {q : A k}, deg wt q = 1 → q ≠ 0 := by rintro q h rfl; simp [deg] at h
  have hN : (1 : ℤ) ≤ N ∨ IsEmpty ι ∧ IsEmpty ι' := by
    rcases Nat.eq_zero_or_pos N with h | h
    · right
      exact ⟨Fintype.card_eq_zero_iff.mp (by omega), Fintype.card_eq_zero_iff.mp (by omega)⟩
    · left; exact_mod_cast h
  rcases hN with hN | ⟨h5, h6⟩
  swap
  · exact ⟨Equiv.equivOfIsEmpty _ _, fun i => h5.elim i⟩
  have lf : ∀ i, Le wt (f i) 1 := fun i => hf1 i ▸ le_deg wt (f i)
  have lg : ∀ i, Le wt (g i) 1 := fun i => hg1 i ▸ le_deg wt (g i)
  choose t ht using fun i => h1.left (f i) (hf i) ((lf i).mono hN)
  choose s hs using fun i => h1.left (g i) (hg i) ((lg i).mono hN)
  have p1 := (h1.prod Finset.univ ht lf (by exact_mod_cast hι)).1
  have p2 := h1.smul (h1.prod Finset.univ hs lg (by exact_mod_cast hι')).1 c
  rw [e] at p1
  have p3 := h1.unique p1 p2
  let t' : ι → T := fun i => ⟨t i, h1.memT (ht i)⟩
  let s' : ι' → T := fun i => ⟨s i, h1.memT (hs i)⟩
  have irr : ∀ {q r : A k} (hq : G q r), deg wt q = 1 → Irreducible (⟨r, h1.memT hq⟩ : T) :=
    fun hq hd => (irr_iff h2 _).mpr (Atom.of_deg_one h2 (h1.memT hq)
      (by rw [← h1.deg_eq hq (ne hd)]; exact hd))
  obtain ⟨σ, hσ⟩ := equiv_of_assoc t' s' (fun i => irr (ht i) (hf1 i)) (fun i => irr (hs i) (hg1 i))
    (by
      have : ∏ i, t' i = algebraMap k T c * ∏ i, s' i := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, coe_fprod, coe_fprod]
        exact p3
      rw [this]
      exact assoc_mul ((IsUnit.mk0 c hc).map (algebraMap k T)) _)
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨v, hv⟩ := hσ i
  obtain ⟨d, hd, hd'⟩ := (isUnit_iff h2 (v : T)).mp v.isUnit
  have q1 : s (σ i) = t i * al d := by
    have := congrArg Subtype.val hv
    rw [← hd'] at this
    exact this.symm
  have q2 : t i = al d⁻¹ * s (σ i) := by
    have : (al d⁻¹ * al d : A k) = 1 := by
      rw [al, al, ← map_mul, inv_mul_cancel₀ hd, map_one]
    rw [q1]; linear_combination -(t i) * this
  have q3 := h1.smul (hs (σ i)) d⁻¹
  rw [← q2] at q3
  exact ⟨d⁻¹, inv_ne_zero hd, h1.symm.unique (ht i) q3⟩
end
end UFDN
