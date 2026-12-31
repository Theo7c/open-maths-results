import CRIT.Criterion

/-! Rings of power series with exponents in a given monoid, and their monomial modules. -/

open IsLocalRing Pointwise RingTheory.Sequence MvPowerSeries

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

/-- exponent vectors -/
abbrev Ex (N : ℕ) : Type := Fin N →₀ ℕ
/-- power series in `N` variables -/
abbrev PS (k : Type u) [Field k] (N : ℕ) : Type u := MvPowerSeries (Fin N) k

section
variable {k : Type u} [Field k] {N : ℕ}

lemma exists_of_mul {f g : PS k N} {e : Ex N} (h : coeff e (f * g) ≠ 0) :
    ∃ a b, a + b = e ∧ coeff a f ≠ 0 ∧ coeff b g ≠ 0 := by
  classical
  rw [coeff_mul] at h
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, b, by simpa using hab, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

variable (k) in
/-- the ring of power series with exponents in `S` -/
def RS (S : AddSubmonoid (Ex N)) : Subalgebra k (PS k N) where
  carrier := {f | ∀ e, coeff e f ≠ 0 → e ∈ S}
  mul_mem' {f g} hf hg e he := by
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul he
    exact S.add_mem (hf a ha) (hg b hb)
  add_mem' {f g} hf hg e he := by
    by_contra hS
    exact he (by rw [map_add, not_not.1 (mt (hf e) hS), not_not.1 (mt (hg e) hS), add_zero])
  algebraMap_mem' c e he := by
    classical
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C] at he
    by_cases h : e = 0
    · rw [h]; exact S.zero_mem
    · simp [h] at he

variable {S : AddSubmonoid (Ex N)} {A : Set (Ex N)}

/-- `S + A ⊆ A` -/
def Stab (S : AddSubmonoid (Ex N)) (A : Set (Ex N)) : Prop := ∀ s ∈ S, ∀ a ∈ A, s + a ∈ A

variable (k) in
/-- the module of power series with exponents in `A` -/
def VA (hA : Stab S A) : Submodule (RS k S) (PS k N) where
  carrier := {f | ∀ e, coeff e f ≠ 0 → e ∈ A}
  zero_mem' e he := absurd (map_zero _) he
  add_mem' {f g} hf hg e he := by
    by_contra hS
    exact he (by rw [map_add, not_not.1 (mt (hf e) hS), not_not.1 (mt (hg e) hS), add_zero])
  smul_mem' r f hf e he := by
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul (f := (r : PS k N)) (g := f) he
    exact hA a (r.2 a ha) b (hf b hb)

open Classical in
/-- keep the exponents in `A` -/
noncomputable def cut (A : Set (Ex N)) : PS k N →ₗ[k] PS k N where
  toFun f := fun e => if e ∈ A then coeff e f else 0
  map_add' f g := by
    ext e
    change (if e ∈ A then coeff e (f + g) else 0) =
      (if e ∈ A then coeff e f else 0) + (if e ∈ A then coeff e g else 0)
    split_ifs <;> simp
  map_smul' c f := by
    ext e
    change (if e ∈ A then coeff e (c • f) else 0) = c * (if e ∈ A then coeff e f else 0)
    split_ifs <;> simp

lemma coeff_cut_mem {f : PS k N} {e : Ex N} (h : e ∈ A) : coeff e (cut A f) = coeff e f := by
  classical exact ite_eq_left h
lemma coeff_cut_notMem {f : PS k N} {e : Ex N} (h : e ∉ A) : coeff e (cut A f) = 0 := by
  classical exact ite_eq_right h
lemma mem_of_cut {f : PS k N} {e : Ex N} (h : coeff e (cut A f) ≠ 0) : e ∈ A ∧ coeff e f ≠ 0 := by
  by_cases he : e ∈ A
  · exact ⟨he, by rwa [coeff_cut_mem he] at h⟩
  · exact absurd (coeff_cut_notMem he) h

lemma cut_eq_self {f : PS k N} (h : ∀ e, coeff e f ≠ 0 → e ∈ A) : cut A f = f := by
  ext e
  by_cases he : e ∈ A
  · exact coeff_cut_mem he
  · rw [coeff_cut_notMem he, not_not.1 (mt (h e) he)]

/-- cutting is linear over homogeneous multiplication -/
lemma cut_mul {B C : Set (Ex N)} (h : ∀ a ∈ A, ∀ e, e + a ∈ B ↔ e ∈ C) {w : PS k N}
    (hw : ∀ e, coeff e w ≠ 0 → e ∈ A) (p : PS k N) : cut B (p * w) = cut C p * w := by
  classical
  ext e
  by_cases he : e ∈ B
  · rw [coeff_cut_mem he, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    have hab : a + b = e := by simpa using hab
    by_cases hb : coeff b w = 0
    · change _ * coeff b w = _ * coeff b w; rw [hb, mul_zero, mul_zero]
    · change coeff a p * _ = coeff a (cut C p) * _
      rw [coeff_cut_mem ((h b (hw b hb) a).1 (hab ▸ he))]
  · rw [coeff_cut_notMem he]
    by_contra hne
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul (Ne.symm hne)
    exact he ((h b (hw b hb) a).2 (mem_of_cut ha).1)

/-- graded pieces are noetherian -/
lemma noeth_graded (hA : Stab S A) (h : ∀ a ∈ A, ∀ e, e + a ∈ A ↔ e ∈ S) :
    IsNoetherian (RS k S) (VA k hA) := by
  classical
  rw [isNoetherian_submodule]
  intro M hM
  obtain ⟨t, ht, hts⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (M : Set (PS k N))).1
    (IsNoetherian.noetherian (Ideal.span (M : Set (PS k N))))
  refine ⟨t, le_antisymm (Submodule.span_le.2 ht) fun f hf => ?_⟩
  have h1 : f ∈ Submodule.span (PS k N) (t : Set (PS k N)) := hts ▸ Submodule.subset_span hf
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 h1
  have h2 : f = ∑ a ∈ t, cut (S : Set (Ex N)) (c a) * a := by
    conv_lhs => rw [← cut_eq_self (hM hf), ← hc, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact cut_mul (B := A) (C := (S : Set (Ex N))) h (hM (ht ha)) (c a)
  rw [h2]
  refine Submodule.sum_mem _ fun a ha => ?_
  exact Submodule.smul_mem _ (⟨cut (S : Set (Ex N)) (c a), fun e he => (mem_of_cut he).1⟩ : RS k S)
    (Submodule.subset_span ha)

lemma stab_self (S : AddSubmonoid (Ex N)) : Stab S (S : Set (Ex N)) := fun _ hs _ ha => S.add_mem hs ha

lemma noeth_ring_of [IsNoetherian (RS k S) (VA k (stab_self S))] : IsNoetherianRing (RS k S) := by
  let f : RS k S →ₗ[RS k S] VA k (stab_self S) :=
    { toFun := fun r => ⟨r, r.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact isNoetherian_of_injective f fun a b h => Subtype.ext (congrArg Subtype.val h)

/-- all exponents divisible by `n` -/
def divM (N n : ℕ) : AddSubmonoid (Ex N) where
  carrier := {e | ∀ i, n ∣ e i}
  zero_mem' i := dvd_zero n
  add_mem' ha hb i := (ha i).add (hb i)

/-- if `S` contains all exponents divisible by `n`, everything is noetherian -/
lemma noeth_of_div (n : ℕ) (hn : 0 < n) (h : divM N n ≤ S) : IsNoetherian (RS k S) (PS k N) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let A : (Fin N → Fin n) → Set (Ex N) := fun c => {e | ∀ i, e i % n = c i}
  have hmod : ∀ c, ∀ a ∈ A c, ∀ e : Ex N, e + a ∈ A c ↔ e ∈ divM N n := by
    intro c a ha e
    refine forall_congr' fun i => ?_
    have h1 : a i % n = c i := ha i
    rw [Finsupp.add_apply, ← h1, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h2
      have : e i + a i ≡ 0 + a i [MOD n] := by rw [zero_add]; exact h2
      exact Nat.ModEq.add_right_cancel' _ this
    · intro h2
      have : e i + a i ≡ 0 + a i [MOD n] := Nat.ModEq.add_right _ h2
      rwa [zero_add] at this
  have hst : ∀ c, Stab (divM N n) (A c) := fun c s hs a ha => (hmod c a ha s).2 hs
  have : ∀ c, IsNoetherian (RS k (divM N n)) (VA k (hst c)) := fun c => noeth_graded _ (hmod c)
  have htop : (⨆ c, VA k (hst c)) = ⊤ := by
    refine top_le_iff.1 fun f _ => ?_
    have hf : f = ∑ c, cut (A c) f := by
      ext e
      rw [map_sum, Finset.sum_eq_single fun i => ⟨e i % n, Nat.mod_lt _ hn⟩]
      · exact (coeff_cut_mem (A := A fun i => ⟨e i % n, Nat.mod_lt _ hn⟩) fun i => rfl).symm
      · intro c _ hc
        refine coeff_cut_notMem fun he => hc (funext fun i => Fin.ext ?_)
        exact (he i).symm
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hf]
    exact Submodule.sum_mem _ fun c _ => (le_iSup (fun c => VA k (hst c)) c) fun e he => (mem_of_cut he).1
  have h0 : IsNoetherian (RS k (divM N n)) (⨆ c, VA k (hst c) : Submodule _ (PS k N)) := inferInstance
  rw [isNoetherian_submodule] at h0
  refine ⟨fun M => ?_⟩
  let M₀ : Submodule (RS k (divM N n)) (PS k N) :=
    { carrier := M, zero_mem' := M.zero_mem, add_mem' := M.add_mem
      smul_mem' := fun r f hf => M.smul_mem (⟨r, fun e he => h (r.2 e he)⟩ : RS k S) hf }
  obtain ⟨t, ht⟩ := h0 M₀ (by rw [htop]; exact le_top)
  refine ⟨t, le_antisymm (Submodule.span_le.2 fun x hx => ?_) fun f hfM => ?_⟩
  · have : x ∈ M₀ := ht ▸ Submodule.subset_span hx
    exact this
  · have hf : f ∈ Submodule.span (RS k (divM N n)) (t : Set (PS k N)) := ht.symm ▸ (show f ∈ M₀ from hfM)
    clear hfM
    induction hf using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, fun e he => h (r.2 e he)⟩ : RS k S) hx

instance : IsDomain (PS k N) := NoZeroDivisors.to_isDomain _

instance : IsDomain (RS k S) :=
  Function.Injective.isDomain (RS k S).val.toRingHom Subtype.val_injective

/-- the constant term -/
noncomputable def cc : RS k S →+* k := (constantCoeff (σ := Fin N) (R := k)).comp (RS k S).val.toRingHom

lemma cc_apply (f : RS k S) : cc f = coeff 0 (f : PS k N) := rfl

instance : IsLocalHom (cc (k := k) (S := S)) := ⟨fun f hf => by
  classical
  have h0 : constantCoeff (f : PS k N) ≠ 0 := IsUnit.ne_zero hf
  have h1 := MvPowerSeries.mul_inv_cancel (f : PS k N) h0
  have hS : ∀ n (e : Ex N), e.degree = n → coeff e (f : PS k N)⁻¹ ≠ 0 → e ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hen he
      by_contra heS
      have he0 : e ≠ 0 := fun h => heS (h ▸ S.zero_mem)
      have h2 : coeff e ((f : PS k N) * (f : PS k N)⁻¹) = 0 := by
        rw [h1, coeff_one, ite_eq_right he0]
      rw [coeff_mul, Finset.sum_eq_single (0, e)] at h2
      · exact (mul_ne_zero h0 he) h2
      · rintro ⟨a, b⟩ hab hne
        have hab : a + b = e := by simpa using hab
        by_contra h3
        have ha := f.2 a (left_ne_zero_of_mul h3)
        have ha0 : a ≠ 0 := by
          rintro rfl
          rw [zero_add] at hab
          exact hne (by rw [hab])
        have hdeg : a.degree + b.degree = n := by rw [← hen, ← hab, map_add]
        have hapos : a.degree ≠ 0 := fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
        exact heS (hab ▸ S.add_mem ha (ih b.degree (by omega) b rfl (right_ne_zero_of_mul h3)))
      · intro h; exact absurd (by simp) h
  exact IsUnit.of_mul_eq_one ⟨_, fun e he => hS _ e rfl he⟩ (Subtype.ext h1)⟩

instance : IsLocalRing (RS k S) := RingHom.domain_isLocalRing (cc (k := k) (S := S))

lemma mem_max {f : RS k S} : f ∈ maximalIdeal (RS k S) ↔ coeff 0 (f : PS k N) = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← cc_apply, ← not_iff_not, not_not]
  exact ⟨fun h => (h.map cc).ne_zero, fun h => isUnit_of_map_unit cc f (IsUnit.mk0 _ h)⟩

lemma coef_max (r : RS k S) : ∃ c : k, r - algebraMap k (RS k S) c ∈ maximalIdeal (RS k S) := by
  refine ⟨coeff 0 (r : PS k N), mem_max.2 ?_⟩
  change coeff 0 ((r : PS k N) - algebraMap k (PS k N) _) = 0
  rw [map_sub, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_zero_C, sub_self]

/-! ### monomials -/

open Classical in
variable (k S) in
/-- the monomial with exponent `m`, as an element of the ring -/
noncomputable def mon (m : Ex N) : RS k S :=
  if h : m ∈ S then ⟨monomial m 1, fun e he => by
    rw [coeff_monomial] at he
    by_contra hne
    exact he (ite_eq_right fun h' : e = m => hne (by rw [h']; exact h))⟩ else 0

lemma mon_coe {m : Ex N} (h : m ∈ S) : (mon k S m : PS k N) = monomial m 1 := by
  rw [mon, dite_eq_left h]

open Classical in
/-- the monomial as an element of the module -/
noncomputable def monA (hA : Stab S A) (m : Ex N) : VA k hA :=
  if h : m ∈ A then ⟨monomial m 1, fun e he => by
    rw [coeff_monomial] at he
    by_contra hne
    exact he (ite_eq_right fun h' : e = m => hne (by rw [h']; exact h))⟩ else 0

lemma monA_coe {hA : Stab S A} {m : Ex N} (h : m ∈ A) : (monA (k := k) hA m : PS k N) = monomial m 1 := by
  rw [monA, dite_eq_left h]

/-- divide by a monomial -/
noncomputable def shiftDown (m : Ex N) (f : PS k N) : PS k N := fun e => coeff (m + e) f

lemma coeff_shiftDown (m e : Ex N) (f : PS k N) : coeff e (shiftDown m f) = coeff (m + e) f := rfl

lemma mul_shiftDown {m : Ex N} {f : PS k N} (h : ∀ e, coeff e f ≠ 0 → m ≤ e) :
    monomial m 1 * shiftDown m f = f := by
  classical
  ext e
  rw [coeff_monomial_mul]
  split_ifs with hme
  · rw [one_mul, coeff_shiftDown, add_tsub_cancel_of_le hme]
  · exact (not_not.1 (mt (h e) hme)).symm

/-- membership in a module generated by monomial multiples -/
lemma mem_mono (hA : Stab S A) (ms : List (Ex N)) (hms : ∀ m ∈ ms, m ∈ S) (f : VA k hA) :
    f ∈ (Ideal.ofList (ms.map (mon k S)) • ⊤ : Submodule (RS k S) (VA k hA)) ↔
      ∀ e, coeff e (f : PS k N) ≠ 0 → ∃ m ∈ ms, m ≤ e ∧ e - m ∈ A := by
  classical
  constructor
  · intro hf
    let U : Submodule (RS k S) (VA k hA) :=
      { carrier := {f | ∀ e, coeff e (f : PS k N) ≠ 0 → ∃ m ∈ ms, m ≤ e ∧ e - m ∈ A}
        zero_mem' := fun e he => absurd (map_zero (coeff e)) he
        add_mem' := fun {f g} hf hg e he => by
          by_contra hS
          refine he ?_
          change coeff e ((f : PS k N) + (g : PS k N)) = 0
          rw [map_add, not_not.1 (mt (hf e) hS), not_not.1 (mt (hg e) hS), add_zero]
        smul_mem' := fun r f hf e he => by
          obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul (f := (r : PS k N)) (g := (f : PS k N)) he
          obtain ⟨m, hm, hmb, hb'⟩ := hf b hb
          exact ⟨m, hm, hmb.trans (le_add_left le_rfl), by
            rw [add_tsub_assoc_of_le hmb]; exact hA a (r.2 a ha) _ hb'⟩ }
    refine (Submodule.smul_le.2 fun r hr x _ => ?_ : _ ≤ U) hf
    have : Ideal.ofList (ms.map (mon k S)) ≤ U.colon {x} := by
      refine Ideal.span_le.2 fun t ht => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
      refine Submodule.mem_colon_singleton.2 fun e he => ?_
      have he' : coeff e (monomial m 1 * (x : PS k N)) ≠ 0 := by rw [← mon_coe (hms m hm)]; exact he
      rw [coeff_monomial_mul] at he'
      split_ifs at he' with hme
      · exact ⟨m, hm, hme, x.2 _ (by simpa using he')⟩
      · exact absurd rfl he'
    exact Submodule.mem_colon_singleton.1 (this hr)
  · induction ms generalizing f with
    | nil =>
      intro h
      have : f = 0 := Subtype.ext (by
        ext e
        by_contra hne
        obtain ⟨m, hm, -⟩ := h e hne
        exact absurd hm List.not_mem_nil)
      rw [this]; exact Submodule.zero_mem _
    | cons m ms ih =>
      intro h
      let B : Set (Ex N) := {e | m ≤ e ∧ e - m ∈ A}
      have hmS : m ∈ S := hms m (by simp)
      let g : PS k N := shiftDown m (cut B (f : PS k N))
      have hg : ∀ e, coeff e g ≠ 0 → e ∈ A := fun e he => by
        have h1 := (mem_of_cut he).1.2
        rwa [add_tsub_cancel_left] at h1
      have hcut : monomial m 1 * g = cut B (f : PS k N) :=
        mul_shiftDown fun e he => (mem_of_cut he).1.1
      have hB : ∀ e, coeff e (cut B (f : PS k N)) ≠ 0 → e ∈ A := fun e he => f.2 e (mem_of_cut he).2
      have h1 : f = mon k S m • (⟨g, hg⟩ : VA k hA) + (f - ⟨cut B (f : PS k N), hB⟩) := by
        refine Subtype.ext ?_
        change (f : PS k N) = (mon k S m : PS k N) * g + ((f : PS k N) - cut B (f : PS k N))
        rw [mon_coe hmS, hcut]; ring
      rw [h1]
      rw [List.map_cons, Ideal.ofList_cons_smul]
      refine Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
        (ih (fun m hm => hms m (by simp [hm])) _ fun e he => ?_)
      have he' : coeff e (f : PS k N) - coeff e (cut B (f : PS k N)) ≠ 0 := by rw [← map_sub]; exact he
      by_cases heB : e ∈ B
      · rw [coeff_cut_mem heB, sub_self] at he'; exact absurd rfl he'
      · rw [coeff_cut_notMem heB, sub_zero] at he'
        obtain ⟨m', hm', h2⟩ := h e he'
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact absurd h2 heB
        · exact ⟨m', hm', h2⟩

/-- the combinatorial condition for a monomial regular sequence -/
def MonReg (A : Set (Ex N)) (ms : List (Ex N)) : Prop :=
  ∀ i (hi : i < ms.length), ∀ a ∈ A, (∃ m ∈ ms.take i, m ≤ ms[i] + a ∧ ms[i] + a - m ∈ A) →
    ∃ m ∈ ms.take i, m ≤ a ∧ a - m ∈ A

lemma weakReg_mono (hA : Stab S A) (ms : List (Ex N)) (hms : ∀ m ∈ ms, m ∈ S) (h : MonReg A ms) :
    IsWeaklyRegular (VA k hA) (ms.map (mon k S)) := by
  classical
  refine ⟨fun i hi => ?_⟩
  have hi' : i < ms.length := by simpa using hi
  have hmi : ms[i] ∈ S := hms _ (List.getElem_mem hi')
  have hms' : ∀ m ∈ ms.take i, m ∈ S := fun m hm => hms m (List.mem_of_mem_take hm)
  rw [← List.map_take, List.getElem_map]
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 ?_
  intro f hf
  rw [mem_mono hA _ hms'] at hf ⊢
  intro e he
  refine h i hi' e (f.2 e he) (hf (ms[i] + e) ?_)
  change coeff (ms[i] + e) ((mon k S ms[i] : PS k N) * (f : PS k N)) ≠ 0
  rw [mon_coe hmi, coeff_add_monomial_mul, one_mul]
  exact he

/-- **the monomial criterion** -/
theorem mono_canonical (hA : Stab S A) [IsNoetherianRing (RS k S)] [Module.Finite (RS k S) (VA k hA)]
    (ms : List (Ex N)) (hms : ∀ m ∈ ms, m ∈ S) (h0 : ∀ m ∈ ms, m ≠ 0) (hRS : MonReg (S : Set (Ex N)) ms)
    (hRA : MonReg A ms) {n : ℕ} (hn : 0 < n) (β ω : Fin n → Ex N) (hβ : ∀ i, β i ∈ S) (hω : ∀ i, ω i ∈ A)
    (hβi : Function.Injective β) (τ : Ex N) (hτ : ∀ i, β i + ω i = τ)
    (hSβ : ∀ s ∈ S, (∃ i, s = β i) ∨ ∃ m ∈ ms, m ≤ s ∧ s - m ∈ S)
    (hAω : ∀ a ∈ A, (∃ i, a = ω i) ∨ ∃ m ∈ ms, m ≤ a ∧ a - m ∈ A)
    (htop : ∀ m ∈ ms, m ≤ τ → τ - m ∉ A) :
    ringKrullDim (RS k S) = ms.length ∧ IsCM (RS k S) ∧
      IsCanonical (RS k S) ms.length (VA k hA) := by
  classical
  have hωi : Function.Injective ω := fun i j hij => hβi (by
    have := (hτ i).trans (hτ j).symm
    rw [hij] at this; exact add_right_cancel this)
  let ι : RS k S ≃ₗ[RS k S] VA k (stab_self S) :=
    { toFun := fun r => ⟨r, r.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      invFun := fun r => ⟨r, r.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let lam : VA k hA →ₗ[k] k :=
    { toFun := fun f => coeff τ (f : PS k N), map_add' := fun f g => map_add (coeff τ) _ _
      map_smul' := fun c f => map_smul (coeff τ) c (f : PS k N) }
  have hsum : ∀ (v : Fin n → Ex N) (hv : Function.Injective v) (f : PS k N) (e : Ex N),
      coeff e (f - ∑ i, coeff (v i) f • (monomial (v i) 1 : PS k N)) ≠ 0 →
        coeff e f ≠ 0 ∧ ∀ i, e ≠ v i := by
    intro v hv f e he
    rw [map_sub, map_sum] at he
    by_cases h : ∃ i, e = v i
    · obtain ⟨i, rfl⟩ := h
      refine absurd ?_ he
      rw [sub_eq_zero, Finset.sum_eq_single i]
      · rw [map_smul, coeff_monomial_same, smul_eq_mul, mul_one]
      · intro j _ hj
        rw [map_smul, coeff_monomial_ne fun h => hj (hv h).symm, smul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    · push Not at h
      rw [Finset.sum_eq_zero, sub_zero] at he
      · exact ⟨he, h⟩
      · intro i _
        rw [map_smul, coeff_monomial_ne (h i), smul_zero]
  have D : DualData k (RS k S) (VA k hA) (ms.map (mon k S)) n :=
    { mem := by
        intro t ht
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
        rw [mem_max, mon_coe (hms m hm), coeff_monomial_ne (h0 m hm).symm]
      regR := (LinearEquiv.isWeaklyRegular_congr ι _).2 (weakReg_mono _ ms hms hRS)
      regW := weakReg_mono hA ms hms hRA
      coef := coef_max
      b := fun i => mon k S (β i)
      w := fun i => monA hA (ω i)
      spanR := by
        intro r
        refine ⟨fun i => coeff (β i) (r : PS k N), ?_⟩
        have h1 := (mem_mono (stab_self S) ms hms (ι (r - ∑ i, coeff (β i) (r : PS k N) • mon k S (β i)))).2
          (fun e he => by
            have h2 : ((r - ∑ i, coeff (β i) (r : PS k N) • mon k S (β i) : RS k S) : PS k N) =
                (r : PS k N) - ∑ i, coeff (β i) (r : PS k N) • (monomial (β i) 1 : PS k N) := by
              push_cast
              congr 1
              exact Finset.sum_congr rfl fun i _ => by rw [← mon_coe (hβ i)]
            change coeff e ((r - ∑ i, coeff (β i) (r : PS k N) • mon k S (β i) : RS k S) : PS k N) ≠ 0 at he
            rw [h2] at he
            obtain ⟨h3, h4⟩ := hsum β hβi _ e he
            exact (hSβ e (r.2 e h3)).resolve_left fun ⟨i, hi⟩ => h4 i hi)
        have h5 : ∀ x : RS k S, ι x ∈ (Ideal.ofList (ms.map (mon k S)) • ⊤ :
            Submodule (RS k S) (VA k (stab_self S))) → x ∈ Ideal.ofList (ms.map (mon k S)) := by
          intro x hx
          have h6 : x ∈ (Ideal.ofList (ms.map (mon k S)) • ⊤ : Submodule (RS k S) (RS k S)) := by
            have := Submodule.mem_map_of_mem (f := ι.symm.toLinearMap) hx
            rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at this
            exact this
          rwa [smul_eq_mul, Ideal.mul_top] at h6
        exact h5 _ h1
      spanW := by
        intro x
        refine ⟨fun i => coeff (ω i) (x : PS k N), (mem_mono hA ms hms _).2 fun e he => ?_⟩
        have h2 : ((x - ∑ i, coeff (ω i) (x : PS k N) • monA hA (ω i) : VA k hA) : PS k N) =
            (x : PS k N) - ∑ i, coeff (ω i) (x : PS k N) • (monomial (ω i) 1 : PS k N) := by
          rw [Submodule.coe_sub, Submodule.coe_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [← monA_coe (hA := hA) (hω i)]; rfl
        rw [h2] at he
        obtain ⟨h3, h4⟩ := hsum ω hωi _ e he
        exact (hAω e (x.2 e h3)).resolve_left fun ⟨i, hi⟩ => h4 i hi
      lam := lam
      lam_zero := by
        intro x hx
        by_contra hne
        obtain ⟨m, hm, h1, h2⟩ := (mem_mono hA ms hms x).1 hx τ hne
        exact htop m hm h1 h2
      dual := by
        intro i j
        change coeff τ ((mon k S (β i) : PS k N) * ((monA hA (ω j) : VA k hA) : PS k N)) = _
        rw [mon_coe (hβ i), monA_coe (hω j), monomial_mul_monomial, one_mul, coeff_monomial]
        refine if_congr ?_ rfl rfl
        rw [← hτ j]
        exact ⟨fun h => (hβi (add_right_cancel h)).symm, fun h => by rw [h]⟩
      pos := hn }
  have := D.main
  rwa [List.length_map] at this
end
end TRACE216
