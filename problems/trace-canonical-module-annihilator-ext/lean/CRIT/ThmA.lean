import CRIT.Canonical

/-! Theorem A: `ann End(Y)` modulo free maps, for a syzygy `Y` of `ω`, is the common annihilator of
the modules `Ext^{c+j}(N, R)`. -/

open CategoryTheory Abelian IsLocalRing Pointwise

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section
variable {R : Type u} [CommRing R]
variable {N Y W : Type u} [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]
  [AddCommGroup W] [Module R W]

/-- `Ext(N, W^m)` is killed by what kills `Ext(N, W)` -/
lemma annExt_pi (m n : ℕ) : annExt R N W n ≤ annExt R N (Fin m → W) n := by
  classical
  intro a ha
  refine mem_annExt.2 fun e => ?_
  let φ : (ModuleCat.of R (Fin m → W) ⟶ ModuleCat.of R (Fin m → W)) →+ ExtM R N (Fin m → W) n :=
    { toFun := fun f => e.comp (Ext.mk₀ f) (add_zero n)
      map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun f g => by rw [Ext.mk₀_add, Ext.comp_add] }
  let p : Fin m → (ModuleCat.of R (Fin m → W) ⟶ ModuleCat.of R W) := fun i =>
    ModuleCat.ofHom (LinearMap.proj i)
  let s : Fin m → (ModuleCat.of R W ⟶ ModuleCat.of R (Fin m → W)) := fun i =>
    ModuleCat.ofHom (LinearMap.single R (fun _ => W) i)
  have h1 : 𝟙 (ModuleCat.of R (Fin m → W)) = ∑ i, p i ≫ s i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Finset.univ_sum_single w).symm
  have h2 : e = ∑ i, φ (p i ≫ s i) := by
    rw [← map_sum, ← h1]; exact (Ext.comp_mk₀_id e).symm
  rw [h2, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change a • e.comp (Ext.mk₀ (p i ≫ s i)) (add_zero n) = 0
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← Ext.smul_comp]
  erw [mem_annExt.1 ha]
  rw [Ext.zero_comp]

/-- `Hom(-, W)` -/
abbrev Du (R : Type u) [CommRing R] (W Y : Type u) [AddCommGroup Y] [Module R Y] [AddCommGroup W]
    [Module R W] : Type u := Y →ₗ[R] W

lemma annExt_du_free (m n : ℕ) : annExt R N W n ≤ annExt R N (Du R W (Fin m → R)) n := by
  let e : (Fin m → R →ₗ[R] W) ≃ₗ[R] ((Fin m → R) →ₗ[R] W) := LinearMap.lsum R (fun _ : Fin m => R) R
  rw [annExt_congr_right (e.symm ≪≫ₗ
    LinearEquiv.piCongrRight fun _ => LinearMap.ringLmapEquivSelf R R W)]
  exact annExt_pi m n

/-- finitely generated with no higher extensions by `W` -/
def Acy (R : Type u) [CommRing R] (W Y : Type u) [AddCommGroup Y] [Module R Y] [AddCommGroup W]
    [Module R W] : Prop := Module.Finite R Y ∧ ∀ n, Van0 R Y W (n + 1)

/-- dualising a free cover -/
lemma dual_seq {X F : Type u} [AddCommGroup X] [Module R X] [AddCommGroup F] [Module R F]
    [Module.Projective R F] {i : X →ₗ[R] F} {q : F →ₗ[R] Y} (hi : Function.Injective i)
    (hex : Function.Exact i q) (hq : Function.Surjective q) (h : Van0 R Y W 1) :
    Function.Injective (LinearMap.lcomp R W q) ∧
    Function.Exact (LinearMap.lcomp R W q) (LinearMap.lcomp R W i) ∧
    Function.Surjective (LinearMap.lcomp R W i) := by
  refine ⟨fun a b hab => LinearMap.ext fun y => ?_, fun f => ⟨fun hf => ?_, ?_⟩, fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := hq y
    exact LinearMap.congr_fun hab x
  · have hk : LinearMap.ker q ≤ LinearMap.ker f := fun x hx => by
      obtain ⟨z, rfl⟩ := (hex x).1 hx
      exact LinearMap.congr_fun hf z
    refine ⟨(LinearMap.ker q).liftQ f hk ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap,
      LinearMap.ext fun x => ?_⟩
    have h1 : (q.quotKerEquivOfSurjective hq).symm (q x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker q).liftQ f hk ((q.quotKerEquivOfSurjective hq).symm (q x)) = f x
    rw [h1, Submodule.liftQ_apply]
  · rintro ⟨g, rfl⟩
    ext x
    change g (q (i x)) = 0
    rw [hex.apply_apply_eq_zero, map_zero]
  · obtain ⟨H, hH⟩ := (cl_eq_zero hi hex hq g).1 (by
      have := van0_iff.1 h; exact Subsingleton.elim (α := ExtM R Y W 1) _ _)
    exact ⟨H, hH⟩

variable [IsNoetherianRing R]

/-- a finite free cover, with its kernel -/
lemma exists_cover (Y : Type u) [AddCommGroup Y] [Module R Y] [Module.Finite R Y] :
    ∃ (m : ℕ) (X : Type u) (_ : AddCommGroup X) (_ : Module R X) (i : X →ₗ[R] (Fin m → R))
      (q : (Fin m → R) →ₗ[R] Y), Module.Finite R X ∧ Function.Injective i ∧ Function.Exact i q ∧
        Function.Surjective q := by
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R Y
  exact ⟨m, LinearMap.ker q, _, _, (LinearMap.ker q).subtype, q, inferInstance,
    (LinearMap.ker q).injective_subtype, LinearMap.exact_subtype_ker_map q, hq⟩

lemma Acy.ker {X F : Type u} [AddCommGroup X] [Module R X] [AddCommGroup F] [Module R F]
    [Module.Projective R F] [Module.Finite R F] {i : X →ₗ[R] F} {q : F →ₗ[R] Y} (h : Acy R W Y)
    (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q) :
    Acy R W X := by
  refine ⟨Module.Finite.of_injective i hi, fun n => ?_⟩
  rw [Van0, ← shift_ann_proj hi hex hq n]
  exact h.2 (n + 1)

lemma IsSyzygy.acy (hself : Acy R W W) : ∀ (n : ℕ) {Y : Type u} [AddCommGroup Y] [Module R Y],
    IsSyzygy R n W Y → Acy R W Y
  | 0, Y, _, _, ⟨e⟩ => ⟨have := hself.1; Module.Finite.equiv e.symm, fun n => by
      rw [Van0, annExt_congr_left e]; exact hself.2 n⟩
  | n + 1, Y, _, _, ⟨Z, _, _, hZ, m, i, q, hi, hex, hq⟩ => (IsSyzygy.acy hself n hZ).ker hi hex hq

/-- maps to `W` separate the points of a syzygy of `W` -/
lemma IsSyzygy.sep (hE : EndIso R W) : ∀ (n : ℕ) {Y : Type u} [AddCommGroup Y] [Module R Y],
    IsSyzygy R n W Y → ∀ y : Y, (∀ l : Y →ₗ[R] W, l y = 0) → y = 0
  | 0, Y, _, _, ⟨e⟩, y, h => by simpa using h e.toLinearMap
  | n + 1, Y, _, _, ⟨Z, _, _, hZ, m, i, q, hi, hex, hq⟩, y, h => by
    refine hi ?_
    rw [map_zero]
    funext j
    refine hE.inj fun w => ?_
    have := h (LinearMap.toSpanSingleton R W w ∘ₗ LinearMap.proj j ∘ₗ i)
    simpa using this

variable [IsLocalRing R] {c : ℕ}

lemma SD.acy (h : SD R c W) : Acy R W W := ⟨h.fin, h.self⟩

/-- the dual of an acyclic module is as deep as `W` -/
lemma SD.deep_du (h : SD R c W) (j : ℕ) : j ≤ c → ∀ (Y : Type u) [AddCommGroup Y] [Module R Y],
    Acy R W Y → Deep (R := R) j (Du R W Y) := by
  induction j with
  | zero => intro _ Y _ _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    intro hj Y _ _ hY i hi
    have := hY.1
    obtain ⟨m, X, _, _, a, q, _, ha, hex, hq⟩ := exists_cover (R := R) Y
    obtain ⟨d1, d2, d3⟩ := dual_seq (W := W) ha hex hq (hY.2 0)
    have hF : ∀ i < c, Van0 R (kk R) (Du R W (Fin m → R)) i := fun i hi =>
      top_le_iff.1 ((h.deep i hi).ge.trans (annExt_du_free m i))
    cases i with
    | zero => exact top_le_iff.1 ((hF 0 (by omega)).ge.trans (co_left0 d1))
    | succ i =>
      have h1 := co_left (Y := kk R) d1 d2 d3 i
      rwa [show annExt R (kk R) (Du R W X) i = ⊤ from ih (by omega) X (hY.ker ha hex hq) i (by omega),
        show annExt R (kk R) (Du R W (Fin m → R)) (i + 1) = ⊤ from hF _ (by omega), Ideal.top_mul,
        top_le_iff] at h1

/-- shifting along the dual resolution -/
lemma SD.shift (h : SD R c W) : ∀ (n : ℕ) {Y : Type u} [AddCommGroup Y] [Module R Y],
    IsSyzygy R n W Y → ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] (m : ℕ),
      c < m → annExt R N (Du R W Y) m = annExt R N R (m + n)
  | 0, Y, _, _, ⟨e⟩, N, _, _, _, m, hm => by
    let E : R ≃ₗ[R] (W →ₗ[R] W) := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton R (W →ₗ[R] W) LinearMap.id) (by
        have : ⇑(LinearMap.toSpanSingleton R (W →ₗ[R] W) LinearMap.id) =
          (Module.toModuleEnd R W : R → Module.End R W) := by
          funext a; ext w; simp
        rw [this]; exact h.endo)
    exact annExt_congr_right ((LinearEquiv.congrLeft W R e) ≪≫ₗ E.symm) m
  | n + 1, Y, _, _, ⟨Z, _, _, hZ, k, i, q, hi, hex, hq⟩, N, _, _, _, m, hm => by
    obtain ⟨d1, d2, d3⟩ := dual_seq (W := W) hi hex hq ((hZ.acy h.acy).2 0)
    have hF : ∀ m, c < m → Van0 R N (Du R W (Fin k → R)) m := fun i hi =>
      top_le_iff.1 ((h.inj N i hi).ge.trans (annExt_du_free k i))
    rw [← co_shift_ann (Y := N) d1 d2 d3 (hF m hm) (hF _ (by omega)), h.shift n hZ N (m + 1) (by omega)]
    congr 1; omega

/-- Theorem A (i) -/
theorem SD.thmA_i (h : SD R c W) (n : ℕ) (hY : IsSyzygy R n W Y) (N : Type u) [AddCommGroup N]
    [Module R N] [Module.Finite R N] : stAnn R Y ≤ annExt R N R (c + (n + 1)) := by
  intro a ha
  obtain ⟨m, f, g, hfg⟩ := mem_stAnn.1 ha
  rw [show c + (n + 1) = (c + 1) + n by omega, ← h.shift n hY N (c + 1) (by omega)]
  have h1 : Van0 R N (Du R W (Fin m → R)) (c + 1) :=
    top_le_iff.1 ((h.inj N _ (Nat.lt_succ_self c)).ge.trans (annExt_du_free m _))
  have := factor_right (Y := N) (n := c + 1) (b := 1) (LinearMap.lcomp R W g) (LinearMap.lcomp R W f) a
    (by
      ext l y
      have := congrArg l (LinearMap.congr_fun hfg y)
      simpa using this) (by rw [show annExt R N (Du R W (Fin m → R)) (c + 1) = ⊤ from h1]; trivial)
  simpa using this

/-- descending along powers of regular elements, with Krull's intersection theorem -/
lemma kill_descent {B : Type u} [AddCommGroup B] [Module R B] [Module.Finite R B] (a : R) (t : ℕ) :
    ∀ (n : ℕ) (C : Type u) [AddCommGroup C] [Module R C] [Module.Finite R C],
      Module.supportDim R C ≤ (t : WithBot ℕ∞) → Deep (R := R) t C →
      (∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], SuppM (R := R) N →
        a ∈ annExt R N B (t + n)) → a ∈ annExt R C B n := by
  induction t with
  | zero => intro n C _ _ _ hdim _ h; simpa using h C (suppM_of_dim hdim)
  | succ t ih =>
    intro n C _ _ _ hdim hC h
    obtain ⟨x, hx, hr⟩ := hC.step
    refine mem_annExt.2 fun e => ?_
    have hfin : Module.Finite R (ExtM R C B n) := inferInstance
    have key : a • e ∈ (⨅ k : ℕ, maximalIdeal R ^ k • (⊤ : Submodule R (ExtM R C B n))) := by
      rw [Submodule.mem_iInf]
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hrk : IsSMulRegular C (x ^ k) := hr.pow k
      obtain ⟨h1, h2, h3⟩ := smul_seq hrk
      have hxk : x ^ k ∈ maximalIdeal R := Ideal.pow_mem_of_mem _ hx k hk
      have h4 := ih (n + 1) (C ⧸ x ^ k • (⊤ : Submodule R C)) (supportDim_step hrk hxk hdim)
        (hC.quot hrk) fun N _ _ _ hN => by
          rw [show t + (n + 1) = t + 1 + n by omega]; exact h N hN
      have h5 : (sc_exact h1 h2 h3).extClass.comp (a • e) (add_comm 1 n) = 0 := by
        rw [Ext.comp_smul]; exact mem_annExt.1 h4 _
      obtain ⟨e', he⟩ := Ext.contravariant_sequence_exact₁ (sc_exact h1 h2 h3) (ModuleCat.of R B) _ _ h5
      have h6 : a • e = x ^ k • e' := by
        rw [← he, show (sc _ _ h2).f = x ^ k • 𝟙 (ModuleCat.of R C) from rfl, Ext.mk₀_smul,
          Ext.smul_comp, Ext.mk₀_id_comp]
      rw [h6]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hx k) trivial
    rwa [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
      Submodule.mem_bot] at key

/-- `w ↦ (x ↦ x j • w)` -/
def coordMap {m : ℕ} (j : Fin m) : W →ₗ[R] ((Fin m → R) →ₗ[R] W) where
  toFun w := LinearMap.toSpanSingleton R W w ∘ₗ LinearMap.proj j
  map_add' v w := LinearMap.ext fun x => smul_add (x j) v w
  map_smul' r w := LinearMap.ext fun x => smul_comm (x j) r w

/-- Theorem A (ii) -/
theorem SD.thmA_ii (h : SD R c W) (hdim : ringKrullDim R ≤ c) (n : ℕ) (hY : IsSyzygy R n W Y) (a : R)
    (ha : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], SuppM (R := R) N →
      a ∈ annExt R N R (c + (n + 1))) : a ∈ stAnn R Y := by
  have hac := hY.acy h.acy
  have := hac.1
  have := h.fin
  obtain ⟨m, X, _, _, i, q, _, hi, hex, hq⟩ := exists_cover (R := R) Y
  obtain ⟨d1, d2, d3⟩ := dual_seq (W := W) hi hex hq (hac.2 0)
  have h1 : a ∈ annExt R (Du R W X) (Du R W Y) 1 := by
    refine kill_descent a c 1 _ ((Module.supportDim_le_ringKrullDim R _).trans hdim)
      (h.deep_du c le_rfl X (hac.ker hi hex hq)) fun N _ _ _ hN => ?_
    rw [h.shift n hY N (c + 1) (by omega), show c + 1 + n = c + (n + 1) by omega]
    exact ha N hN
  obtain ⟨H, hH⟩ := (cl_eq_zero d1 d2 d3 (a • LinearMap.id)).1 (by
    rw [map_smul]; exact mem_annExt.1 h1 _)
  -- every functional on `Hom(F, W)` is evaluation at a point
  have hev : ∀ L : Du R W (Fin m → R) →ₗ[R] W, ∃ x : Fin m → R, ∀ l, L l = l x := fun L => by
    classical
    choose x hx0 using fun j : Fin m => h.endo.surj (L ∘ₗ coordMap (R := R) (W := W) j)
    have hx : ∀ j w, L (LinearMap.toSpanSingleton R W w ∘ₗ LinearMap.proj j) = x j • w :=
      fun j w => hx0 j w
    refine ⟨x, fun l => ?_⟩
    have h2 : l = ∑ j, LinearMap.toSpanSingleton R W (l (Pi.single j 1)) ∘ₗ LinearMap.proj j := by
      refine LinearMap.ext fun z => ?_
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = z j • l (Pi.single j 1)
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [h2, map_sum]
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (hx j (l (Pi.single j 1))).trans ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hsep : ∀ x x' : Fin m → R, (∀ l : Du R W (Fin m → R), l x = l x') → x = x' := fun x x' hx => by
    funext j
    exact h.endo.inj fun w => by
      simpa using hx (LinearMap.toSpanSingleton R W w ∘ₗ LinearMap.proj j)
  choose f hf using fun y : Y => hev (LinearMap.applyₗ (R := R) (M₂ := W) y ∘ₗ H)
  have hf : ∀ y l, H l y = l (f y) := hf
  let f' : Y →ₗ[R] (Fin m → R) :=
    { toFun := f
      map_add' := fun x y => hsep _ _ fun l => by rw [← hf, map_add, map_add, hf, hf]
      map_smul' := fun r x => hsep _ _ fun l => by rw [← hf, map_smul, map_smul, hf]; rfl }
  refine mem_stAnn.2 ⟨m, f', q, LinearMap.ext fun y => ?_⟩
  rw [← sub_eq_zero]
  refine hY.sep h.endo n _ fun l => ?_
  rw [map_sub, sub_eq_zero]
  have h3 := LinearMap.congr_fun (LinearMap.congr_fun hH l) y
  have h4 := hf y (l ∘ₗ q)
  change l (q (f y)) = l (a • y)
  rw [map_smul]
  exact h4.symm.trans h3

end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- **Theorem A.** `R` Cohen-Macaulay local of dimension `d` with canonical module `W`, `Y` an `n`-th
syzygy of `W` (`n = j - 1`). (i) `ann End(Y)` modulo free maps kills `Ext^{d+j}(N, R)` for all finitely
generated `N`. (ii) If `a` is not in it, some `N` of finite length has `a Ext^{d+j}(N, R) ≠ 0`. -/
theorem theoremA {d : ℕ} (hd : ringKrullDim R = d) (hCM : IsCM R) {W : Type u} [AddCommGroup W]
    [Module R W] (hW : IsCanonical R d W) (n : ℕ) {Y : Type u} [AddCommGroup Y] [Module R Y]
    (hY : IsSyzygy R n W Y) :
    (∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      stAnn R Y ≤ annExt R N R (d + (n + 1))) ∧
    ∀ a ∉ stAnn R Y, ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N),
      IsFiniteLength R N ∧ a ∉ annExt R N R (d + (n + 1)) := by
  have h := sd_of_canonical hd hCM hW
  refine ⟨fun N _ _ _ => h.thmA_i n hY N, fun a ha => ?_⟩
  by_contra hne
  push Not at hne
  exact ha (h.thmA_ii hd.le n hY a fun N _ _ _ hN => hne N _ _ (finite_length_of_suppM hN))
end
end TRACE216
