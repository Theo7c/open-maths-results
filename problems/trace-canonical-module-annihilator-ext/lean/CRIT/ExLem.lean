import CRIT.ExTools

/-! Generic arguments shared by the examples. -/

open IsLocalRing Pointwise MvPowerSeries

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section general
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {W : Type u} [AddCommGroup W] [Module R W] {d : ℕ}

lemma elem_of_ass {I p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ I)) :
    ∃ b, ∀ r, r ∈ p ↔ r * b ∈ I := by
  obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.1 hp
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨b, fun r => ?_⟩
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
  exact Submodule.Quotient.mk_eq_zero _

/-- a positive answer to (1) -/
theorem yes1_of (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (H : ∀ p ∈ associatedPrimes R (R ⧸ traceIdeal R W), p ≠ maximalIdeal R →
      ∃ s, s ∉ p ∧ ∀ r ∈ p, s * r ∈ traceIdeal R W) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1) := by
  have := hW.1
  refine corollaryB1 hd hCM hW fun p hp hpm => ?_
  obtain ⟨s, hs, hs'⟩ := H _ hp hpm
  rw [trace_loc p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W),
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, mem_map_loc p.asIdeal.primeCompl]
  exact ⟨⟨s, hs⟩, hs' r hr⟩

/-- a positive answer to (2) -/
theorem yes2_of (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) (p : Ideal R)
    [hpp : p.IsPrime] (h1 : ∀ q : Ideal R, q.IsPrime → traceIdeal R W ≤ q → p ≤ q)
    (h2 : ∀ q ∈ associatedPrimes R (R ⧸ traceIdeal R W), q = p) (h3 : traceIdeal R W ≠ ⊤) :
    ∃ h : ℕ, codimNG R = h ∧ ∀ (T : Type u) [AddCommGroup T] [Module R T], IsTranspose R W T →
      traceIdeal R W = annExt R T R (h + 1) := by
  have : Nontrivial (R ⧸ traceIdeal R W) := Ideal.Quotient.nontrivial_iff.2 h3
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R (R ⧸ traceIdeal R W)
  have hqp := h2 q hq
  subst hqp
  obtain ⟨c, hc, -, -⟩ := height_nat hd q
  have hle : codimNG R ≤ q.height := (sd_of_canonical hd hCM hW).height_ge hd (deep_of_isCM hd hCM) (by
    have := ann_le_of_ass hq
    rwa [Ideal.annihilator_quotient] at this)
  have hge : q.height ≤ codimNG R := le_codimNG hd hCM hW fun p hp hp' => Ideal.height_mono (h1 p hp hp')
  have hcn : codimNG R = c := by rw [← hc]; exact le_antisymm hle hge
  exact ⟨c, hcn, fun T _ _ hT => (theoremC hd hCM hW hT hcn).2.2.2 fun p hp => by rw [h2 p hp, hc]⟩

lemma height_max (hd : ringKrullDim R = d) : (maximalIdeal R).height = d := by
  have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
  rw [hd] at this; exact_mod_cast this

lemma height_ne (hd : ringKrullDim R = d) {p q : Ideal R} [p.IsPrime] [q.IsPrime] (h : p < q) :
    p.height ≠ q.height := by
  intro he
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime h
  obtain ⟨c, hc, -, -⟩ := height_nat hd p
  rw [← he, hc] at h1
  have : c + 1 ≤ c := by exact_mod_cast h1
  omega

/-- primes above a nonzero prime in a domain of dimension 2 -/
lemma dim_two [IsDomain R] (hd : ringKrullDim R = (2 : ℕ)) {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (hp : p ≠ ⊥) (hpq : p ≤ q) : q = p ∨ q = maximalIdeal R := by
  by_contra hne
  push Not at hne
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 hp)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hpq hne.1.symm)
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime
    (lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹q.IsPrime›)) hne.2)
  rw [height_max hd] at h3
  obtain ⟨a, ha, -, -⟩ := height_nat hd (⊥ : Ideal R)
  obtain ⟨b, hb, -, -⟩ := height_nat hd p
  obtain ⟨c, hc, -, -⟩ := height_nat hd q
  rw [ha, hb] at h1; rw [hb, hc] at h2; rw [hc] at h3
  have h1 : a + 1 ≤ b := by exact_mod_cast h1
  have h2 : b + 1 ≤ c := by exact_mod_cast h2
  have h3 : c + 1 ≤ 2 := by exact_mod_cast h3
  omega
end general

section mono
variable {k : Type u} [Field k] {N : ℕ} {S : AddSubmonoid (Ex N)} {A : Set (Ex N)}

/-- the exponents outside `F` form an ideal of `S` -/
def Face (S : AddSubmonoid (Ex N)) (F : Set (Ex N)) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∈ F → a ∈ F ∧ b ∈ F

variable (k) in
/-- the monomial ideal of the exponents outside `F` -/
def mI {F : Set (Ex N)} (hF : Face S F) : Ideal (RS k S) := faceI F hF

lemma mem_mI {F : Set (Ex N)} {hF : Face S F} {f : RS k S} :
    f ∈ mI k hF ↔ ∀ e, coeff e (f : PS k N) ≠ 0 → e ∉ F :=
  ⟨fun h e he hF => he (h e hF), fun h e he => by by_contra hne; exact h e hne he⟩

lemma mon_mem_mI {F : Set (Ex N)} {hF : Face S F} {m : Ex N} (hm : m ∈ S) :
    mon k S m ∈ mI k hF ↔ m ∉ F := by
  classical
  rw [mem_mI]
  constructor
  · intro h
    exact h m (by rw [mon_coe hm, coeff_monomial_same]; exact one_ne_zero)
  · intro h e he
    rw [mon_coe hm, coeff_monomial] at he
    by_cases hem : e = m
    · rwa [hem]
    · rw [ite_eq_right hem] at he; exact absurd rfl he

lemma mI_prime {F : Set (Ex N)} {hF : Face S F} (h : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) (h0 : 0 ∈ F) :
    (mI k hF).IsPrime := faceI_prime F hF h h0

lemma mI_mono {F G : Set (Ex N)} {hF : Face S F} {hG : Face S G} (h : ∀ e ∈ S, e ∈ F → e ∈ G) :
    mI k hG ≤ mI k hF := fun f hf => mem_mI.2 fun e he heF => mem_mI.1 hf e he (h e (f.2 e he) heF)

lemma mI_lt {F G : Set (Ex N)} {hF : Face S F} {hG : Face S G} (h : ∀ e ∈ S, e ∈ F → e ∈ G)
    {m : Ex N} (hm : m ∈ S) (h1 : m ∈ G) (h2 : m ∉ F) : mI k hG < mI k hF :=
  lt_of_le_of_ne (mI_mono h) fun he => ((mon_mem_mI (k := k) (hF := hG) hm).1 (by
    rw [he]; exact (mon_mem_mI hm).2 h2)) h1

/-- the annihilator of a monomial modulo a monomial ideal -/
lemma mI_colon {F G : Set (Ex N)} {hF : Face S F} {hG : Face S G} {m : Ex N} (hm : m ∈ S)
    (h : ∀ e ∈ S, e ∈ G ↔ e + m ∈ F) (r : RS k S) : r ∈ mI k hG ↔ r * mon k S m ∈ mI k hF := by
  classical
  have hc : ((r * mon k S m : RS k S) : PS k N) = (r : PS k N) * monomial m 1 := by
    rw [← mon_coe hm]; rfl
  rw [mem_mI, mem_mI, hc]
  constructor
  · intro H e he
    rw [coeff_mul_monomial, mul_one] at he
    split_ifs at he with hme
    · have := mt (h _ (r.2 _ he)).2 (H _ he)
      rwa [tsub_add_cancel_of_le hme] at this
    · exact absurd rfl he
  · intro H e he hG
    refine H (e + m) ?_ ((h e (r.2 e he)).1 hG)
    rw [coeff_add_mul_monomial, mul_one]; exact he

/-- a square lies deep -/
lemma sq_mem {F G : Set (Ex N)} {hF : Face S F} {hG : Face S G}
    (h : ∀ a ∈ S, ∀ b ∈ S, a ∉ G → b ∉ G → a + b ∉ F) {f : RS k S} (hf : f ∈ mI k hG) :
    f * f ∈ mI k hF := mem_mI.2 fun e he => by
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul (f := (f : PS k N)) (g := (f : PS k N)) he
  exact h a (f.2 a ha) b (f.2 b hb) (mem_mI.1 hf a ha) (mem_mI.1 hf b hb)

lemma mI_le_span {F : Set (Ex N)} (hF : Face S F) {ι : Type} [Fintype ι] (v : ι → Ex N)
    (hv : ∀ i, v i ∈ S) (h : ∀ e ∈ S, e ∉ F → ∃ i, v i ≤ e ∧ e - v i ∈ S) :
    mI k hF ≤ Ideal.span (Set.range fun i => mon k S (v i)) := by
  intro f hf
  obtain ⟨r, hr, hfr⟩ := decomp v (C := (S : Set (Ex N))) (f := (f : PS k N))
    fun e he => h e (f.2 e he) (mem_mI.1 hf e he)
  have : f = ∑ i, (⟨r i, hr i⟩ : RS k S) * mon k S (v i) := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hfr]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = r i * (mon k S (v i) : PS k N)
    rw [mon_coe (hv i), mul_comm])
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- monomial lower bound for the trace -/
lemma mI_le_trace (hA : Stab S A) {F : Set (Ex N)} (hF : Face S F) {ι : Type} [Fintype ι]
    (g w : ι → Ex N) (hg : ∀ i, ∀ a ∈ A, g i + a ∈ S) (hw : ∀ i, w i ∈ A)
    (h : ∀ e ∈ S, e ∉ F → ∃ i, g i + w i ≤ e ∧ e - (g i + w i) ∈ S) :
    mI k hF ≤ traceIdeal (RS k S) (VA k hA) := by
  classical
  refine (mI_le_span hF (fun i => g i + w i) (fun i => hg i _ (hw i)) h).trans (Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  refine mul_mem_trace hA (monomial (g i) 1) (fun e he a ha => ?_) (monomial (w i) 1) (fun e he => ?_) _ ?_
  · rw [coeff_monomial] at he
    split_ifs at he with h1
    · rw [h1]; exact hg i a ha
    · exact absurd rfl he
  · rw [coeff_monomial] at he
    split_ifs at he with h1
    · rw [h1]; exact hw i
    · exact absurd rfl he
  · change (mon k S (g i + w i) : PS k N) = _
    rw [mon_coe (hg i _ (hw i)), monomial_mul_monomial, one_mul]

/-- monomial upper bound for the trace: the values of maps are supported outside `F` -/
lemma trace_le_mI (hA : Stab S A) {F : Set (Ex N)} (hF : Face S F) (v : Ex N) (hv : ∀ a ∈ A, v + a ∈ S)
    {n : ℕ} (w : Fin (n + 1) → Ex N) (hw : ∀ i, w i ∈ A)
    (h : ∀ u ∈ A, ∀ c ∈ S, (∀ i, w 0 ≤ c + w i ∧ c + w i - w 0 ∈ S) → ∀ e, u + c = e + w 0 → e ∉ F) :
    traceIdeal (RS k S) (VA k hA) ≤ mI k hF := by
  classical
  refine iSup_le fun f => ?_
  rintro _ ⟨x, rfl⟩
  refine mem_mI.2 fun e he => ?_
  have h1 := lin_comm v hv f (monA hA (w 0)) x
  rw [monA_coe (hw 0)] at h1
  have h2 : coeff (w 0 + e) ((x : PS k N) * (f (monA hA (w 0)) : PS k N)) ≠ 0 := by
    rw [← h1, coeff_add_monomial_mul, one_mul]; exact he
  obtain ⟨u, c, huc, hu, hc⟩ := exists_of_mul h2
  refine h u (x.2 u hu) c ((f _).2 c hc) (fun i => ?_) e (by rw [huc, add_comm])
  have h3 := lin_comm v hv f (monA hA (w 0)) (monA hA (w i))
  rw [monA_coe (hw 0), monA_coe (hw i)] at h3
  have h4 : coeff (w i + c) (monomial (w 0) 1 * (f (monA hA (w i)) : PS k N)) ≠ 0 := by
    rw [h3, coeff_add_monomial_mul, one_mul]; exact hc
  rw [coeff_monomial_mul, one_mul] at h4
  split_ifs at h4 with h5
  · rw [add_comm c]; exact ⟨h5, (f _).2 _ h4⟩
  · exact absurd rfl h4

/-- powers of different variables form a regular sequence when `S` is cut out by congruences -/
lemma monReg_of (hA : ∀ s ∈ S, ∀ e, e + s ∈ A → e ∈ A) (ms : List (Ex N)) (hms : ∀ m ∈ ms, m ∈ S)
    (hd : ms.Pairwise fun m m' => ∀ i, m i = 0 ∨ m' i = 0) : MonReg A ms := by
  rintro i hi a ha ⟨m, hm, h1, h2⟩
  have hle : m ≤ a := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    rw [List.length_take] at hj
    rw [List.getElem_take] at h1 ⊢
    have := List.pairwise_iff_getElem.1 hd j i (by omega) hi (by omega)
    intro x
    have h3 := h1 x
    rw [Finsupp.add_apply] at h3
    rcases this x with h | h <;> omega
  exact ⟨m, hm, hle, hA m (hms m (List.mem_of_mem_take hm)) _ (by rwa [tsub_add_cancel_of_le hle])⟩

/-- lower bound for the trace, with arbitrary multipliers -/
lemma mI_le_trace' (hA : Stab S A) {F : Set (Ex N)} (hF : Face S F) {ι : Type} [Fintype ι]
    (w : ι → Ex N) (hw : ∀ i, w i ∈ A)
    (h : ∀ e ∈ S, e ∉ F → ∃ i, w i ≤ e ∧ ∀ a ∈ A, e - w i + a ∈ S) :
    mI k hF ≤ traceIdeal (RS k S) (VA k hA) := by
  classical
  intro f hf
  obtain ⟨r, hr, hfr⟩ := decomp w (C := {g | ∀ a ∈ A, g + a ∈ S}) (f := (f : PS k N))
    fun e he => h e (f.2 e he) (mem_mI.1 hf e he)
  have hwm : ∀ i, ∀ e, coeff e (monomial (w i) (1 : k)) ≠ 0 → e ∈ A := fun i e he => by
    rw [coeff_monomial] at he
    split_ifs at he with h1
    · rw [h1]; exact hw i
    · exact absurd rfl he
  let t : ι → RS k S := fun i => ⟨r i * monomial (w i) 1, fun e he => by
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul he
    exact hr i a ha b (hwm i b hb)⟩
  have : f = ∑ i, t i := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hfr]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [this]
  exact Ideal.sum_mem _ fun i _ => mul_mem_trace hA (r i) (hr i) _ (hwm i) _ rfl

lemma max_eq_mI {F : Set (Ex N)} (hF : Face S F) (h : ∀ e, e ∈ F ↔ e = 0) :
    maximalIdeal (RS k S) = mI k hF := by
  ext f
  rw [mem_max]
  exact ⟨fun hf e he => by rw [(h e).1 he]; exact hf, fun hf => hf 0 ((h 0).2 rfl)⟩
end mono
end TRACE216
