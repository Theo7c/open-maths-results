import CRIT.Ser

/-! Tools for the examples: how to read off a negative answer, monomial decompositions, monomial primes. -/

open IsLocalRing Pointwise MvPowerSeries

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section general
variable {R : Type u} [CommRing R]

lemma syz_trans {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (h : IsSyzygy R 1 X Y) : ∀ (n : ℕ) {Z : Type u} [AddCommGroup Z] [Module R Z],
      IsSyzygy R n Y Z → IsSyzygy R (n + 1) X Z
  | 0, Z, _, _, ⟨e⟩ => by
    obtain ⟨X', _, _, hX, m, i, q, hi, hex, hq⟩ := h
    refine ⟨X', _, _, hX, m, i ∘ₗ e.toLinearMap, q, hi.comp e.injective, fun x => ?_, hq⟩
    rw [hex x]
    exact ⟨fun ⟨y, hy⟩ => ⟨e.symm y, by simpa using hy⟩, fun ⟨y, hy⟩ => ⟨e y, hy⟩⟩
  | n + 1, Z, _, _, ⟨V, _, _, hV, r⟩ => ⟨V, _, _, syz_trans h n hV, r⟩

variable [IsNoetherianRing R] [IsLocalRing R] {W : Type u} [AddCommGroup W] [Module R W] {d : ℕ}

/-- a negative answer to (1): an element killing `End(Ω ω)` modulo free maps, too small at `p ≠ m` -/
theorem no1_of (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    {Y : Type u} [AddCommGroup Y] [Module R Y] (hY : IsSyzygy R 1 W Y) (p : Ideal R) [hpp : p.IsPrime]
    (hpm : p ≠ maximalIdeal R) {a : R} (ha : a ∈ stAnn R Y)
    (H : ∀ s, s * a ∈ traceIdeal R W → s ∈ p) :
    ¬ ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1) := by
  intro hM
  have := hW.1
  obtain ⟨c, hc, hc', hcd⟩ := height_nat hd p
  have hcd' : c < d := by
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne (le_maximalIdeal hpp.ne_top) hpm)
    have h2 : (maximalIdeal R).height = d := by
      have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [hd] at this; exact_mod_cast this
    rw [hc, h2] at h1
    have h3 : c + 1 ≤ d := by exact_mod_cast h1
    omega
  let S := p.primeCompl
  let R' := Localization.AtPrime p
  let gW := LocalizedModule.mkLinearMap S W
  have hYf : Module.Finite R Y := hY.finite
  -- localise the syzygy
  have hY' : IsSyzygy R' 1 (LocalizedModule S W) (LocalizedModule S Y) := by
    obtain ⟨X, _, _, ⟨e⟩, m, i, q, hi, hex, hq⟩ := hY
    let l := LocalizedModule.mkLinearMap S (Fin m → R)
    let y := LocalizedModule.mkLinearMap S Y
    let x := LocalizedModule.mkLinearMap S X
    obtain ⟨_, _⟩ := loc_free S (R' := R') l
    let B := Module.finBasis R' (LocalizedModule S (Fin m → R))
    refine ⟨LocalizedModule S X, _, _, ⟨?_⟩, _, B.equivFun.toLinearMap ∘ₗ lmap S (R' := R') y l i,
      lmap S (R' := R') l x q ∘ₗ B.equivFun.symm.toLinearMap,
      B.equivFun.injective.comp (lmap_inj S (R' := R') y l hi), fun v => ?_,
      (lmap_surj S (R' := R') l x hq).comp B.equivFun.symm.surjective⟩
    · exact LinearEquiv.ofBijective (lmap S (R' := R') x gW e.toLinearMap)
        ⟨lmap_inj S (R' := R') x gW e.injective, lmap_surj S (R' := R') x gW e.surjective⟩
    · change lmap S (R' := R') l x q (B.equivFun.symm v) = 0 ↔ _
      rw [lmap_exact S (R' := R') y l x hex (B.equivFun.symm v)]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u, by change B.equivFun _ = v; rw [hu, LinearEquiv.apply_symm_apply]⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, by rw [← hu]; exact (B.equivFun.symm_apply_apply _).symm⟩
  have ha' : algebraMap R R' a ∈ stAnn R' (LocalizedModule S Y) := by
    obtain ⟨m, f, g, hfg⟩ := mem_stAnn.1 ha
    let l := LocalizedModule.mkLinearMap S (Fin m → R)
    let y := LocalizedModule.mkLinearMap S Y
    obtain ⟨_, _⟩ := loc_free S (R' := R') l
    refine mem_stAnn_of_proj (lmap S (R' := R') y l f) (lmap S (R' := R') l y g) _
      (hom_ext_loc S y y fun v => ?_)
    rw [LinearMap.comp_apply, lmap_apply, lmap_apply]
    have := LinearMap.congr_fun hfg v
    change y (g (f v)) = algebraMap R R' a • y v
    rw [show g (f v) = a • v from this, map_smul, algebraMap_smul]
  have : Module.Finite R' (LocalizedModule S Y) := Module.Finite.of_isLocalizedModule S (Rₚ := R')
    (LocalizedModule.mkLinearMap S Y)
  obtain ⟨Z, _, _, hZ⟩ := exists_syzygy (R := R') (d - c - 1) (LocalizedModule S Y)
  have hZ' := syz_trans hY' _ hZ
  have h1 := theoremB_all hd hCM hW hM ⟨p, hpp⟩ Z (by
    change IsSyzygy _ (d - p.height.toNat) _ _
    rw [hc', show d - c = d - c - 1 + 1 by omega]; exact hZ')
  have h2 : algebraMap R R' a ∈ traceIdeal R' (LocalizedModule S W) := by
    rw [h1]; exact stAnn_syzygy _ _ _ hZ ha'
  rw [trace_loc S gW, mem_map_loc S] at h2
  obtain ⟨s, hs⟩ := h2
  exact s.2 (H s hs)

/-- a negative answer to (2): two associated primes of different heights -/
theorem no2_of (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) {p q : Ideal R}
    (hp : p ∈ associatedPrimes R (R ⧸ traceIdeal R W)) (hq : q ∈ associatedPrimes R (R ⧸ traceIdeal R W))
    (hne : p.height ≠ q.height) :
    ∃ h : ℕ, codimNG R = h ∧ ∀ (T : Type u) [AddCommGroup T] [Module R T], IsTranspose R W T →
      traceIdeal R W ≠ annExt R T R (h + 1) := by
  have hpp : p.IsPrime := hp.1
  have hle : codimNG R ≤ p.height := (sd_of_canonical hd hCM hW).height_ge hd (deep_of_isCM hd hCM) (by
    have := ann_le_of_ass hp
    rwa [Ideal.annihilator_quotient] at this)
  obtain ⟨c, hc, -, -⟩ := height_nat hd p
  rw [hc] at hle
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top c) hle)
  refine ⟨h, hh.symm, fun T _ _ hT hE => ?_⟩
  have := (theoremC hd hCM hW hT hh.symm).2.2.1 hE
  exact hne ((this p hp).trans (this q hq).symm)

/-- the non-Gorenstein primes contain the trace ideal -/
lemma le_codimNG (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) {h : ℕ∞}
    (H : ∀ p : Ideal R, p.IsPrime → traceIdeal R W ≤ p → h ≤ p.height) : h ≤ codimNG R := by
  have hs := sd_of_canonical hd hCM hW
  have := hs.fin
  refine le_iInf₂ fun ⟨p, hp⟩ hG => H p hp ?_
  by_contra hne
  obtain ⟨s, hs1, hs2⟩ := Set.not_subset.1 hne
  obtain ⟨c, hc, -, -⟩ := height_nat hd p
  have hW' : SD (Localization.AtPrime p) c (LocalizedModule p.primeCompl W) :=
    hs.loc p (LocalizedModule.mkLinearMap p.primeCompl W) hd (deep_of_isCM hd hCM) hc
  refine hG (hW'.gor_of_one (n := 0) ⟨LinearEquiv.refl _ _⟩ ?_)
  rw [← trace_eq_stAnn hW'.endo, trace_loc p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl W),
    Ideal.eq_top_iff_one, ← map_one (algebraMap R _), mem_map_loc p.primeCompl]
  exact ⟨⟨s, hs2⟩, by rw [mul_one]; exact hs1⟩

lemma ass_of_elem {I p : Ideal R} [hp : p.IsPrime] (b : R) (h : ∀ r, r ∈ p ↔ r * b ∈ I) :
    p ∈ associatedPrimes R (R ⧸ I) := by
  refine isAssociatedPrime_iff.2 ⟨hp, I.mkQ b, ?_⟩
  ext r
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, h r]
  exact (Submodule.Quotient.mk_eq_zero I).symm
end general

section mono
variable {k : Type u} [Field k] {N : ℕ} {S : AddSubmonoid (Ex N)} {A : Set (Ex N)}

/-- splitting a series along finitely many translates -/
lemma decomp {ι : Type} [Fintype ι] (v : ι → Ex N) {C : Set (Ex N)} {f : PS k N}
    (h : ∀ e, coeff e f ≠ 0 → ∃ i, v i ≤ e ∧ e - v i ∈ C) :
    ∃ r : ι → PS k N, (∀ i e, coeff e (r i) ≠ 0 → e ∈ C) ∧ f = ∑ i, monomial (v i) 1 * r i := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨fun i => 0, fun i => hι.elim i, ?_⟩
    ext e
    by_contra hne
    obtain ⟨i, -⟩ := h e (by simpa using hne)
    exact hι.elim i
  rw [not_isEmpty_iff] at hι
  have hs : ∀ e, ∃ i, coeff e f ≠ 0 → v i ≤ e ∧ e - v i ∈ C := fun e => by
    by_cases he : coeff e f ≠ 0
    · obtain ⟨i, hi⟩ := h e he; exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary ι, fun h => absurd h he⟩
  choose sel hsel using hs
  refine ⟨fun i => shiftDown (v i) (cut {e | sel e = i} f), fun i e he => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_of_cut he
    have h3 := hsel _ h2
    rw [show sel (v i + e) = i from h1, add_tsub_cancel_left] at h3
    exact h3.2
  · have : ∀ i, monomial (v i) 1 * shiftDown (v i) (cut {e | sel e = i} f) = cut {e | sel e = i} f :=
      fun i => mul_shiftDown fun e he => by
        obtain ⟨h1, h2⟩ := mem_of_cut he
        have h3 := (hsel _ h2).1
        rwa [show sel e = i from h1] at h3
    rw [Finset.sum_congr rfl fun i _ => this i]
    ext e
    rw [map_sum, Finset.sum_eq_single (sel e)]
    · exact (coeff_cut_mem (A := {e' | sel e' = sel e}) rfl).symm
    · intro i _ hi
      exact coeff_cut_notMem fun h => hi (Eq.symm h)
    · exact fun h => absurd (Finset.mem_univ _) h

/-- linear maps between monomial modules of rank one are multiplications -/
lemma lin_comm {hA : Stab S A} (v : Ex N) (hv : ∀ a ∈ A, v + a ∈ S) (f : VA k hA →ₗ[RS k S] RS k S)
    (w w' : VA k hA) : (w : PS k N) * (f w' : PS k N) = (w' : PS k N) * (f w : PS k N) := by
  classical
  let c : VA k hA → RS k S := fun w => ⟨monomial v (1 : k) * (w : PS k N), fun e he => by
    rw [coeff_monomial_mul] at he
    split_ifs at he with h
    · have := hv _ (w.2 _ (by simpa using he))
      rwa [add_tsub_cancel_of_le h] at this
    · exact absurd rfl he⟩
  have h1 : c w • w' = c w' • w := Subtype.ext (by
    change (monomial v 1 * (w : PS k N)) * (w' : PS k N) = (monomial v 1 * (w' : PS k N)) * (w : PS k N)
    ring)
  have h2 := congrArg f h1
  rw [map_smul, map_smul] at h2
  have h3 : (monomial v 1 * (w : PS k N)) * (f w' : PS k N) = (monomial v 1 * (w' : PS k N)) * (f w : PS k N) :=
    congrArg Subtype.val h2
  have h4 : (monomial v (1 : k) : PS k N) ≠ 0 := fun h => by
    have := congrArg (coeff v) h
    rw [coeff_monomial_same, map_zero] at this
    exact one_ne_zero this
  rw [mul_assoc, mul_assoc] at h3
  exact mul_left_cancel₀ h4 h3

/-- multiplication by a series, as a map from a monomial module to the ring -/
noncomputable def mulMap (hA : Stab S A) (g : PS k N)
    (hg : ∀ e, coeff e g ≠ 0 → ∀ a ∈ A, e + a ∈ S) : VA k hA →ₗ[RS k S] RS k S where
  toFun w := ⟨g * w, fun e he => by
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul he
    exact hg a ha b (w.2 b hb)⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (by
    change g * ((r : PS k N) * (x : PS k N)) = (r : PS k N) * (g * (x : PS k N)); ring)

lemma mul_mem_trace (hA : Stab S A) (g : PS k N) (hg : ∀ e, coeff e g ≠ 0 → ∀ a ∈ A, e + a ∈ S)
    (w : PS k N) (hw : ∀ e, coeff e w ≠ 0 → e ∈ A) (r : RS k S) (hr : (r : PS k N) = g * w) :
    r ∈ traceIdeal (RS k S) (VA k hA) :=
  (le_iSup (fun f : VA k hA →ₗ[RS k S] RS k S => LinearMap.range f) (mulMap hA g hg))
    ⟨⟨w, hw⟩, Subtype.ext hr.symm⟩

/-- the ideal of series with no exponent in `F` -/
def faceI (F : Set (Ex N)) (hF : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ F → a ∈ F ∧ b ∈ F) : Ideal (RS k S) where
  carrier := {f | ∀ e ∈ F, coeff e (f : PS k N) = 0}
  zero_mem' e _ := map_zero (coeff e)
  add_mem' {f g} hf hg e he := by
    change coeff e ((f : PS k N) + (g : PS k N)) = 0
    rw [map_add, hf e he, hg e he, add_zero]
  smul_mem' r f hf e he := by
    by_contra hne
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul (f := (r : PS k N)) (g := (f : PS k N)) hne
    exact hb (hf b (hF a (r.2 a ha) b (f.2 b hb) he).2)

lemma faceI_prime (F : Set (Ex N)) (hF : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ F → a ∈ F ∧ b ∈ F)
    (hF' : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) (h0 : 0 ∈ F) : (faceI (k := k) F hF).IsPrime := by
  classical
  constructor
  · rw [Ideal.ne_top_iff_one]
    intro h
    have : coeff (0 : Ex N) (1 : PS k N) = 0 := h 0 h0
    rw [coeff_zero_one] at this
    exact one_ne_zero this
  · intro f g hfg
    have h1 : ∀ f : RS k S, f ∈ faceI (k := k) F hF ↔ cut F (f : PS k N) = 0 := fun f => by
      constructor
      · intro h
        ext e
        by_contra hne
        obtain ⟨h1, h2⟩ := mem_of_cut hne
        exact h2 (h e h1)
      · intro h e he
        rw [← coeff_cut_mem he, h, map_zero]
    have h2 : cut F ((f : PS k N) * (g : PS k N)) = cut F (f : PS k N) * cut F (g : PS k N) := by
      ext e
      by_cases he : e ∈ F
      · rw [coeff_cut_mem he, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
        have hab : a + b = e := by simpa using hab
        change coeff a (f : PS k N) * coeff b (g : PS k N) =
          coeff a (cut F (f : PS k N)) * coeff b (cut F (g : PS k N))
        by_cases hz : coeff a (f : PS k N) = 0 ∨ coeff b (g : PS k N) = 0
        · have : coeff a (cut F (f : PS k N)) = 0 ∨ coeff b (cut F (g : PS k N)) = 0 :=
            hz.imp (fun h => by by_contra hn; exact (mem_of_cut hn).2 h)
              (fun h => by by_contra hn; exact (mem_of_cut hn).2 h)
          rw [mul_eq_zero.2 hz, mul_eq_zero.2 this]
        · push Not at hz
          obtain ⟨h3, h4⟩ := hF a (f.2 a hz.1) b (g.2 b hz.2) (hab ▸ he)
          rw [coeff_cut_mem h3, coeff_cut_mem h4]
      · rw [coeff_cut_notMem he]
        by_contra hne
        obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul (Ne.symm hne)
        exact he (hF' a (mem_of_cut ha).1 b (mem_of_cut hb).1)
    have h3 : cut F ((f : PS k N) * (g : PS k N)) = 0 := (h1 (f * g)).1 hfg
    rw [h2, mul_eq_zero] at h3
    exact h3.imp (h1 f).2 (h1 g).2
end mono
end TRACE216
