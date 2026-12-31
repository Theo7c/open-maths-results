import CRIT.Normal

/-! Regular sequences that are monomial on the layers of a filtration by exponent sets. -/

open IsLocalRing Pointwise RingTheory.Sequence MvPowerSeries

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section
variable {k : Type u} [Field k] {N : ℕ}

variable (k) in
/-- all series with exponents in `A`, as a vector space -/
noncomputable def V (A : Set (Ex N)) : Submodule k (PS k N) where
  carrier := {f | ∀ e, coeff e f ≠ 0 → e ∈ A}
  zero_mem' e he := absurd (map_zero _) he
  add_mem' {f g} hf hg e he := by
    by_contra hS
    exact he (by rw [map_add, not_not.1 (mt (hf e) hS), not_not.1 (mt (hg e) hS), add_zero])
  smul_mem' c f hf e he := hf e fun h => he (by rw [map_smul, h, smul_zero])

lemma mem_V {A : Set (Ex N)} {f : PS k N} : f ∈ V k A ↔ ∀ e, coeff e f ≠ 0 → e ∈ A := Iff.rfl

lemma V_mono {A B : Set (Ex N)} (h : A ⊆ B) : V k A ≤ V k B := fun f hf e he => h (hf e he)

lemma V_cut {A : Set (Ex N)} (f : PS k N) : cut A f ∈ V k A := fun e he => (mem_of_cut he).1

/-- multiples of `r` -/
noncomputable def mulS (r : PS k N) (M : Submodule k (PS k N)) : Submodule k (PS k N) := M.map (LinearMap.mulLeft k r)

lemma mem_mulS {r x : PS k N} {M : Submodule k (PS k N)} : x ∈ mulS r M ↔ ∃ m ∈ M, r * m = x := Iff.rfl

lemma mulS_mono (r : PS k N) {M M' : Submodule k (PS k N)} (h : M ≤ M') : mulS r M ≤ mulS r M' :=
  Submodule.map_mono h

/-- the list is weakly regular on `M` modulo `U` -/
def WR (M : Submodule k (PS k N)) : Submodule k (PS k N) → List (PS k N) → Prop
  | _, [] => True
  | U, r :: rs => (∀ x ∈ M, r * x ∈ U → x ∈ U) ∧ WR M (U ⊔ mulS r M) rs

/-- `U` plus all multiples of the list -/
noncomputable def acc (M : Submodule k (PS k N)) : Submodule k (PS k N) → List (PS k N) → Submodule k (PS k N)
  | U, [] => U
  | U, r :: rs => acc M (U ⊔ mulS r M) rs

lemma le_acc (M : Submodule k (PS k N)) : ∀ (rs : List (PS k N)) (U : Submodule k (PS k N)), U ≤ acc M U rs
  | [], U => le_rfl
  | r :: rs, U => le_sup_left.trans (le_acc M rs _)

lemma acc_mono {M M' : Submodule k (PS k N)} (hM : M ≤ M') : ∀ (rs : List (PS k N))
    {U U' : Submodule k (PS k N)}, U ≤ U' → acc M U rs ≤ acc M' U' rs
  | [], _, _, h => h
  | r :: rs, _, _, h => acc_mono hM rs (sup_le_sup h (mulS_mono r hM))

lemma acc_sup (M C : Submodule k (PS k N)) : ∀ (rs : List (PS k N)) (U : Submodule k (PS k N)),
    acc M (U ⊔ C) rs ≤ acc M U rs ⊔ C
  | [], U => le_rfl
  | r :: rs, U => by
    change acc M (U ⊔ C ⊔ mulS r M) rs ≤ acc M (U ⊔ mulS r M) rs ⊔ C
    rw [sup_right_comm]; exact acc_sup M C rs _

/-- extensions -/
lemma WR.ext {M C : Submodule k (PS k N)} (hC : C ≤ M) : ∀ (rs : List (PS k N))
    (U₁ U₂ U₃ : Submodule k (PS k N)), U₁ ≤ U₃ ⊔ C → U₃ ⊔ C ≤ U₁ → U₃ ⊓ C ≤ U₂ → U₂ ≤ U₃ → U₃ ≤ M →
    (∀ r ∈ rs, ∀ x ∈ U₃, r * x ∈ U₃) → (∀ r ∈ rs, ∀ x ∈ C, r * x ∈ C) → (∀ r ∈ rs, ∀ x ∈ M, r * x ∈ M) →
    WR M U₁ rs → WR C U₂ rs → WR M U₃ rs
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | r :: rs, U₁, U₂, U₃, h1, h1', h2, h3, h4, hU, hrC, hrM, ⟨hM, hM'⟩, ⟨hC1, hC2⟩ => by
    refine ⟨fun x hx hrx => ?_, WR.ext hC rs _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
      (fun r hr => hrC r (List.mem_cons_of_mem _ hr)) (fun r hr => hrM r (List.mem_cons_of_mem _ hr)) hM' hC2⟩
    · obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (h1 (hM x hx (h1' (Submodule.mem_sup_left hrx))))
      have h5 : r * c ∈ U₃ := by
        have := U₃.sub_mem hrx (hU r (by simp) a ha)
        rwa [mul_add, add_sub_cancel_left] at this
      exact U₃.add_mem ha (h3 (hC1 c hc (h2 ⟨h5, hrC r (by simp) c hc⟩)))
    · rw [sup_right_comm]; exact sup_le_sup_right h1 _
    · rw [sup_right_comm]; exact sup_le_sup_right h1' _
    · rintro y ⟨hy, hyC⟩
      obtain ⟨a, ha, _, ⟨m, hm, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      change a + r * m ∈ C at hyC
      have h5 : r * m ∈ U₁ := h1' (by
        have := Submodule.sub_mem (U₃ ⊔ C) (Submodule.mem_sup_right hyC) (Submodule.mem_sup_left ha)
        rwa [add_sub_cancel_left] at this)
      obtain ⟨a', ha', c', hc', rfl⟩ := Submodule.mem_sup.1 (h1 (hM m hm h5))
      have h6 : a + r * a' ∈ U₂ := h2 ⟨U₃.add_mem ha (hU r (by simp) a' ha'), by
        have := C.sub_mem hyC (hrC r (by simp) c' hc')
        rwa [mul_add, ← add_assoc, add_sub_cancel_right] at this⟩
      refine Submodule.mem_sup.2 ⟨_, h6, _, ⟨c', hc', rfl⟩, ?_⟩
      change a + r * a' + r * c' = a + r * (a' + c')
      ring
    · exact sup_le_sup h3 (mulS_mono r hC)
    · refine sup_le h4 ?_
      rintro _ ⟨m, hm, rfl⟩
      exact hrM r (by simp) m hm
    · intro r' hr' x hx
      obtain ⟨a, ha, _, ⟨m, hm, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      change r' * (a + r * m) ∈ _
      rw [mul_add, mul_left_comm]
      exact Submodule.add_mem_sup (hU r' (List.mem_cons_of_mem _ hr') a ha)
        ⟨_, hrM r' (List.mem_cons_of_mem _ hr') m hm, rfl⟩

/-- regular on `A` modulo `B`, with quotient spanned by the exponents in `F` -/
def Good (A B : Set (Ex N)) (rs : List (PS k N)) (F : Set (Ex N)) : Prop :=
  WR (V k A) (V k B) rs ∧ V k A ≤ acc (V k A) (V k B) rs ⊔ V k F

lemma V_union {A B C : Set (Ex N)} (h : A ⊆ B ∪ C) : V k A ≤ V k B ⊔ V k C := by
  classical
  intro f hf
  refine Submodule.mem_sup.2 ⟨cut B f, V_cut f, f - cut B f, fun e he => ?_, add_sub_cancel _ _⟩
  by_cases hB : e ∈ B
  · rw [map_sub, coeff_cut_mem hB, sub_self] at he; exact absurd rfl he
  · rw [map_sub, coeff_cut_notMem hB, sub_zero] at he
    exact (h (hf e he)).resolve_left hB

lemma Good.nil {A B F : Set (Ex N)} (h : ∀ e ∈ A, e ∈ B ∨ e ∈ F) : Good (k := k) A B [] F :=
  ⟨trivial, V_union h⟩

/-- `B` together with the multiples of a monomial -/
def adj (A B : Set (Ex N)) (v : Ex N) : Set (Ex N) := {e | e ∈ B ∨ (v ≤ e ∧ e - v ∈ A)}

lemma mem_adj {A B : Set (Ex N)} {v e : Ex N} : e ∈ adj A B v ↔ e ∈ B ∨ (v ≤ e ∧ e - v ∈ A) := Iff.rfl

lemma Good.cons {A B F : Set (Ex N)} {rs : List (PS k N)} (v : Ex N) (r' : PS k N)
    (hr' : ∀ e, coeff e r' ≠ 0 → ∀ a ∈ A, e + a ∈ B) (hv : ∀ a ∈ A, v + a ∈ B → a ∈ B)
    (h : Good A (adj A B v) rs F) : Good A B ((monomial v 1 + r') :: rs) F := by
  classical
  have hr : ∀ x ∈ V k A, r' * x ∈ V k B := fun x hx e he => by
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul he
    exact hr' a ha b (hx b hb)
  have hU : V k B ⊔ mulS (monomial v 1 + r') (V k A) = V k (adj A B v) := by
    refine le_antisymm (sup_le (V_mono fun e he => Or.inl he) ?_) ?_
    · rintro _ ⟨m, hm, rfl⟩
      change (monomial v 1 + r') * m ∈ _
      rw [add_mul]
      refine Submodule.add_mem _ (fun e he => ?_) (V_mono (fun e he => Or.inl he) (hr m hm))
      rw [coeff_monomial_mul, one_mul] at he
      split_ifs at he with h1
      · exact Or.inr ⟨h1, hm _ he⟩
      · exact absurd rfl he
    · intro f hf
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1
        (V_union (k := k) (B := B) (C := {e | v ≤ e ∧ e - v ∈ A}) (fun e he => he) hf)
      have h1 := mul_shiftDown (m := v) (f := c) fun e he => (hc e he).1
      have h2 : shiftDown v c ∈ V k A := fun e he => by
        have := (hc _ he).2
        rwa [add_tsub_cancel_left] at this
      refine Submodule.mem_sup.2 ⟨b - r' * shiftDown v c, Submodule.sub_mem _ hb (hr _ h2),
        _, ⟨_, h2, rfl⟩, ?_⟩
      change b - r' * shiftDown v c + (monomial v 1 + r') * shiftDown v c = b + c
      rw [add_mul, h1]; ring
  refine ⟨⟨fun x hx hrx => ?_, ?_⟩, ?_⟩
  · have h1 : monomial v 1 * x ∈ V k B := by
      have := Submodule.sub_mem _ hrx (hr x hx)
      rwa [add_mul, add_sub_cancel_right] at this
    intro e he
    exact hv e (hx e he) (h1 (v + e) (by rw [coeff_add_monomial_mul, one_mul]; exact he))
  · rw [hU]; exact h.1
  · change _ ≤ acc _ (V k B ⊔ mulS (monomial v 1 + r') (V k A)) rs ⊔ _
    rw [hU]; exact h.2

lemma Good.split {S : AddSubmonoid (Ex N)} {A B F F₁ F₂ : Set (Ex N)} {rs : List (PS k N)}
    (C : Set (Ex N)) (hrs : ∀ r ∈ rs, ∀ e, coeff e r ≠ 0 → e ∈ S)
    (hA : Stab S A) (hC : Stab S C) (hB : Stab S B) (hBC : B ⊆ C) (hCA : C ⊆ A)
    (h1 : Good A C rs F₁) (h2 : Good C B rs F₂) (hF : ∀ e, e ∈ F₁ ∨ e ∈ F₂ → e ∈ F) : Good A B rs F := by
  have hst : ∀ {X : Set (Ex N)}, Stab S X → ∀ r ∈ rs, ∀ x ∈ V k X, r * x ∈ V k X := fun hX r hr x hx e he => by
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_of_mul he
    exact hX a (hrs r hr a ha) b (hx b hb)
  have hsup : V k C ≤ V k B ⊔ V k C := le_sup_right
  refine ⟨WR.ext (V_mono hCA) rs (V k C) (V k B) (V k B) hsup (sup_le (V_mono hBC) le_rfl) inf_le_left le_rfl
    (V_mono (hBC.trans hCA)) (hst hB) (hst hC) (hst hA) h1.1 h2.1, h1.2.trans (sup_le ?_ ?_)⟩
  · refine (acc_mono le_rfl rs hsup).trans ((acc_sup _ _ rs _).trans (sup_le le_sup_left ?_))
    exact h2.2.trans (sup_le ((acc_mono (V_mono hCA) rs le_rfl).trans le_sup_left)
      ((V_mono fun e he => hF e (Or.inr he)).trans le_sup_right))
  · exact (V_mono fun e he => hF e (Or.inl he)).trans le_sup_right

/-! ### back to modules -/
variable {S : AddSubmonoid (Ex N)} {A : Set (Ex N)}

/-- `r` is regular modulo `I` -/
def QReg {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (I : Submodule R M) (r : R) : Prop :=
  IsSMulRegular (M ⧸ I) r

/-- `U` is the submodule `I` -/
def Rel (hA : Stab S A) (U : Submodule k (PS k N)) (I : Submodule (RS k S) (VA k hA)) : Prop :=
  ∀ x : VA k hA, (x : PS k N) ∈ U ↔ x ∈ I

lemma Rel.cons {hA : Stab S A} {U : Submodule k (PS k N)} {prev : List (RS k S)}
    (h : Rel hA U (Ideal.ofList prev • ⊤)) (hU : U ≤ V k A) (r : RS k S) :
    Rel hA (U ⊔ mulS (r : PS k N) (V k A)) (Ideal.ofList (prev ++ [r]) • ⊤) := by
  intro x
  rw [Ideal.ofList_append, Submodule.sup_smul, Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
  constructor
  · intro hx
    obtain ⟨a, ha, _, ⟨m, hm, rfl⟩, hx⟩ := Submodule.mem_sup.1 hx
    have : x = (⟨a, hU ha⟩ : VA k hA) + r • (⟨m, hm⟩ : VA k hA) := Subtype.ext hx.symm
    rw [this]
    exact Submodule.add_mem_sup ((h ⟨a, hU ha⟩).1 ha) (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hb
    exact Submodule.add_mem_sup ((h a).2 ha) ⟨_, m.2, rfl⟩

lemma WR.regular {hA : Stab S A} : ∀ (rs prev : List (RS k S)) (U : Submodule k (PS k N)), U ≤ V k A →
    Rel hA U (Ideal.ofList prev • ⊤) → WR (V k A) U (rs.map Subtype.val) →
    (∀ i (hi : i < rs.length), QReg (R := RS k S) (M := VA k hA)
      (Ideal.ofList (prev ++ rs.take i) • ⊤) rs[i]) ∧
    ∃ U' ≤ V k A, acc (V k A) U (rs.map Subtype.val) = U' ∧ Rel hA U' (Ideal.ofList (prev ++ rs) • ⊤)
  | [], prev, U, hU, hr, _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero _), U, hU, rfl, by rwa [List.append_nil]⟩
  | r :: rs, prev, U, hU, hr, ⟨h1, h2⟩ => by
    have hU' : U ⊔ mulS (r : PS k N) (V k A) ≤ V k A := sup_le hU (by
      rintro _ ⟨m, hm, rfl⟩
      exact (r • (⟨m, hm⟩ : VA k hA)).2)
    obtain ⟨h3, U', h4, h5, h6⟩ := WR.regular rs (prev ++ [r]) _ hU' (hr.cons hU r) h2
    refine ⟨fun i hi => ?_, U', h4, h5, by simpa using h6⟩
    cases i with
    | zero =>
      refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun x hx => ?_
      simp only [List.take_zero, List.append_nil] at hx ⊢
      exact (hr x).1 (h1 x x.2 ((hr (r • x)).2 hx))
    | succ i =>
      have := h3 i (by simpa using hi)
      rw [List.append_assoc] at this
      exact this

/-- the conclusion for a module of the form `VA` -/
theorem Good.module {hA : Stab S A} {rs : List (RS k S)} {F : Set (Ex N)}
    (h : Good A ∅ (rs.map Subtype.val) F) : IsWeaklyRegular (VA k hA) rs ∧
      ∀ x : VA k hA, ∃ f : VA k hA, (∀ e, coeff e (f : PS k N) ≠ 0 → e ∈ F) ∧
        x - f ∈ (Ideal.ofList rs • ⊤ : Submodule (RS k S) (VA k hA)) := by
  have h0 : ∀ x ∈ V k (∅ : Set (Ex N)), x = 0 := fun x hx => by
    ext e; by_contra hne; exact hx e hne
  have hrel : Rel (k := k) hA (V k ∅) (Ideal.ofList ([] : List (RS k S)) • ⊤) := fun x => by
    rw [Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot]
    exact ⟨fun hx => Subtype.ext (h0 _ hx), fun hx => by rw [hx]; exact Submodule.zero_mem _⟩
  obtain ⟨h1, U', h2, h3, h4⟩ := WR.regular rs [] _ (V_mono (Set.empty_subset _)) hrel h.1
  refine ⟨⟨fun i hi => ?_⟩, fun x => ?_⟩
  · have := h1 i hi
    rw [List.nil_append] at this
    exact this
  obtain ⟨a, ha, f, hf, hx⟩ := Submodule.mem_sup.1 (h.2 x.2)
  rw [h3] at ha
  have hfA : f ∈ V k A := by
    rw [show f = (x : PS k N) - a by rw [← hx]; ring]
    exact Submodule.sub_mem _ x.2 (h2 ha)
  refine ⟨⟨f, hfA⟩, hf, ?_⟩
  have := (h4 (x - ⟨f, hfA⟩)).1 (by
    change (x : PS k N) - f ∈ U'
    rw [← hx, add_sub_cancel_right]; exact ha)
  simpa using this
end
end TRACE216
