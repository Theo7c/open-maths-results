import UNION2F.Example

/-! # Free pieces, syntactic congruences, mirror and swap -/

namespace UNION2F

universe u
variable {S : Type u} [Semigroup S]

/-- What the proof uses about a free piece `P` of rank 2 with word length `ℓ`. -/
structure FreeLike (P : Set S) (ℓ : S → ℕ) : Prop where
  mul : ∀ {x y}, x ∈ P → y ∈ P → x * y ∈ P
  len : ∀ {x y}, x ∈ P → y ∈ P → ℓ (x * y) = ℓ x + ℓ y
  pos : ∀ {x}, x ∈ P → 0 < ℓ x
  split : ∀ {x i}, x ∈ P → 0 < i → i < ℓ x → ∃ y ∈ P, ∃ z ∈ P, y * z = x ∧ ℓ y = i
  levi : ∀ {x y z w}, x ∈ P → y ∈ P → z ∈ P → w ∈ P → x * y = z * w → ℓ x = ℓ z → x = z ∧ y = w
  fin : ∀ n, {x | x ∈ P ∧ ℓ x ≤ n}.Finite
  two : ∃ c ∈ P, ∃ d ∈ P, c ≠ d ∧ ℓ c = 1 ∧ ℓ d = 1 ∧ ∀ x ∈ P, ℓ x = 1 → x = c ∨ x = d

/-- `S` is the disjoint union of the free pieces `P` and `Q`. -/
structure Dec (P Q : Set S) (ℓ : S → ℕ) : Prop where
  F : FreeLike P ℓ
  G : FreeLike Q ℓ
  cover : ∀ x, x ∈ P ∨ x ∈ Q
  disj : ∀ {x}, x ∈ P → x ∈ Q → False

open MulOpposite in
lemma FreeLike.op {P : Set S} {ℓ : S → ℕ} (h : FreeLike P ℓ) :
    FreeLike (unop ⁻¹' P : Set Sᵐᵒᵖ) (fun x => ℓ (unop x)) where
  mul hx hy := h.mul hy hx
  len hx hy := by
    change ℓ (unop _ * unop _) = _
    rw [h.len hy hx, add_comm]
  pos hx := h.pos hx
  split {x i} hx h0 h1 := by
    obtain ⟨y, hy, z, hz, e, hl⟩ := h.split (i := ℓ (unop x) - i) hx (by omega) (by omega)
    refine ⟨MulOpposite.op z, hz, MulOpposite.op y, hy, by rw [← op_mul, e, op_unop], ?_⟩
    have := h.len hy hz
    rw [e] at this
    change ℓ z = i
    omega
  levi {x y z w} hx hy hz hw e hl := by
    have e' : unop y * unop x = unop w * unop z := by rw [← unop_mul, ← unop_mul, e]
    have h1 := h.len hy hx
    have h2 := h.len hw hz
    rw [e'] at h1
    have hl' : ℓ (unop x) = ℓ (unop z) := hl
    have := h.levi hy hx hw hz e' (by omega)
    exact ⟨unop_injective this.2, unop_injective this.1⟩
  fin n := (h.fin n).preimage unop_injective.injOn
  two := by
    obtain ⟨c, hc, d, hd, hne, h1, h2, h3⟩ := h.two
    refine ⟨MulOpposite.op c, hc, MulOpposite.op d, hd, fun e => hne (op_injective e), h1, h2, ?_⟩
    intro x hx hl
    rcases h3 _ hx hl with e | e
    · left; rw [← e, op_unop]
    · right; rw [← e, op_unop]

lemma Dec.swap {F G : Set S} {ℓ : S → ℕ} (h : Dec F G ℓ) : Dec G F ℓ :=
  ⟨h.G, h.F, fun x => (h.cover x).symm, fun a b => h.disj b a⟩

lemma Dec.op {F G : Set S} {ℓ : S → ℕ} (h : Dec F G ℓ) :
    Dec (MulOpposite.unop ⁻¹' F : Set Sᵐᵒᵖ) (MulOpposite.unop ⁻¹' G)
      (fun x => ℓ (MulOpposite.unop x)) :=
  ⟨h.F.op, h.G.op, fun _ => h.cover _, fun a b => h.disj a b⟩

lemma ResiduallyFinite.of_op (h : ResiduallyFinite Sᵐᵒᵖ) : ResiduallyFinite S := by
  intro r s hrs
  obtain ⟨T, _, _, φ, hφ⟩ := h (MulOpposite.op r) (MulOpposite.op s)
    (fun e => hrs (MulOpposite.op_injective e))
  have : Finite Tᵐᵒᵖ := Finite.of_equiv T MulOpposite.opEquiv
  refine ⟨Tᵐᵒᵖ, inferInstance, inferInstance,
    ⟨fun x => MulOpposite.op (φ (MulOpposite.op x)), fun x y => ?_⟩,
    fun e => hφ (MulOpposite.op_injective e)⟩
  rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]

/-- Induction on words from the left. -/
lemma FreeLike.ind {P : Set S} {ℓ : S → ℕ} (h : FreeLike P ℓ) {Q : S → Prop}
    (h1 : ∀ a ∈ P, ℓ a = 1 → Q a) (h2 : ∀ a ∈ P, ℓ a = 1 → ∀ x ∈ P, Q x → Q (a * x)) :
    ∀ x ∈ P, Q x := by
  have : ∀ n, ∀ x ∈ P, ℓ x = n → Q x := by
    intro n
    induction n with
    | zero => intro x hx h0; have := h.pos hx; omega
    | succ n ih =>
      intro x hx hl
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact h1 x hx (by omega)
      · obtain ⟨a, ha, y, hy, rfl, hla⟩ := h.split (i := 1) hx (by omega) (by omega)
        have := h.len ha hy
        exact h2 a ha hla y hy (ih y hy (by omega))
  exact fun x hx => this _ x hx rfl

/-! ### The decomposition coming from two isomorphisms -/

lemma exists_toL {α : Type*} {l : List α} (h : l ≠ []) : ∃ w : FreeSemigroup α, toL w = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨⟨a, t⟩, rfl⟩

lemma freeLike_of_equiv (P : Subsemigroup S) (e : Free2 ≃* P) (ℓ : S → ℕ)
    (hℓ : ∀ w, ℓ (e w) = (toL w).length) : FreeLike (P : Set S) ℓ := by
  have hs : ∀ x ∈ (P : Set S), ∃ w, (e w : S) = x := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hi : ∀ {u v}, (e u : S) = e v → u = v := fun h => e.injective (Subtype.ext h)
  have hm : ∀ u v, (e (u * v) : S) = e u * e v := fun u v => by rw [map_mul]; rfl
  refine ⟨fun hx hy => P.mul_mem hx hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨u, rfl⟩ := hs x hx; obtain ⟨v, rfl⟩ := hs y hy
    rw [← hm, hℓ, hℓ, hℓ, toL_mul, List.length_append]
  · intro x hx
    obtain ⟨u, rfl⟩ := hs x hx
    rw [hℓ]; exact List.length_pos_of_ne_nil (toL_ne u)
  · intro x i hx h0 h1
    obtain ⟨u, rfl⟩ := hs x hx
    rw [hℓ] at h1
    obtain ⟨y, hy⟩ := exists_toL (l := (toL u).take i)
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
    obtain ⟨z, hz⟩ := exists_toL (l := (toL u).drop i)
      (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega))
    refine ⟨e y, (e y).2, e z, (e z).2, ?_, ?_⟩
    · rw [← hm]; congr 2; apply toL_inj; rw [toL_mul, hy, hz, List.take_append_drop]
    · rw [hℓ, hy, List.length_take]; omega
  · intro x y z w hx hy hz hw h hl
    obtain ⟨x, rfl⟩ := hs x hx; obtain ⟨y, rfl⟩ := hs y hy
    obtain ⟨z, rfl⟩ := hs z hz; obtain ⟨w, rfl⟩ := hs w hw
    rw [← hm, ← hm] at h
    have h' := congrArg toL (hi h)
    rw [toL_mul, toL_mul] at h'
    rw [hℓ, hℓ] at hl
    obtain ⟨a, b⟩ := List.append_inj h' hl
    rw [toL_inj a, toL_inj b]; exact ⟨rfl, rfl⟩
  · intro n
    have hf : {l : List (Fin 2) | l.length ≤ n}.Finite := List.finite_length_le _ n
    have hf' : {w : Free2 | (toL w).length ≤ n}.Finite :=
      hf.preimage (f := toL) (fun _ _ _ _ h => toL_inj h)
    refine (hf'.image fun w => (e w : S)).subset ?_
    rintro x ⟨hx, hl⟩
    obtain ⟨u, rfl⟩ := hs x hx
    exact ⟨u, by rwa [hℓ] at hl, rfl⟩
  · refine ⟨e (.of 0), (e _).2, e (.of 1), (e _).2, ?_, by rw [hℓ]; rfl, by rw [hℓ]; rfl, ?_⟩
    · intro h
      have := congrArg toL (hi h)
      simp at this
    · intro x hx hl
      obtain ⟨u, rfl⟩ := hs x hx
      rw [hℓ] at hl
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
      have hu : u = .of a := toL_inj (by rw [ha, toL_of])
      have : a = 0 ∨ a = 1 := by clear ha hu; revert a; decide
      rcases this with rfl | rfl
      · left; rw [hu]
      · right; rw [hu]

theorem IsUnionOfTwoFree.dec (h : IsUnionOfTwoFree S) :
    ∃ (F G : Set S) (ℓ : S → ℕ), Dec F G ℓ := by
  classical
  obtain ⟨F, G, ⟨e⟩, ⟨f⟩, hd, hc⟩ := h
  have hd' : ∀ {x}, x ∈ F → x ∈ G → False := fun h1 h2 => Set.disjoint_left.1 hd h1 h2
  let ℓ : S → ℕ := fun s => if h : s ∈ F then (toL (e.symm ⟨s, h⟩)).length else
    if h : s ∈ G then (toL (f.symm ⟨s, h⟩)).length else 0
  refine ⟨F, G, ℓ, freeLike_of_equiv F e ℓ fun w => ?_, freeLike_of_equiv G f ℓ fun w => ?_,
    fun x => ?_, fun h1 h2 => hd' h1 h2⟩
  · simp [ℓ]
  · have : (f w : S) ∉ F := fun h => hd' h (f w).2
    simp [ℓ, this]
  · have : x ∈ (F : Set S) ∪ G := hc ▸ Set.mem_univ x
    exact this

/-! ### Syntactic congruences -/

omit [Semigroup S] in
lemma w1_cases {P : WithOne S → Prop} (one : P 1) (coe : ∀ p : S, P ↑p) (x : WithOne S) : P x := by
  induction x using WithOne.cases_on
  · exact one
  · exact coe

/-- Equal, or both in `B`. -/
def E (B : Set S) (x y : WithOne S) : Prop := x = y ∨ ∃ a ∈ B, ∃ b ∈ B, x = ↑a ∧ y = ↑b

omit [Semigroup S] in
lemma E.symm {B : Set S} {x y : WithOne S} : E B x y → E B y x
  | .inl h => .inl h.symm
  | .inr ⟨a, ha, b, hb, h1, h2⟩ => .inr ⟨b, hb, a, ha, h2, h1⟩

omit [Semigroup S] in
lemma E.trans {B : Set S} {x y z : WithOne S} : E B x y → E B y z → E B x z
  | .inl h, h' => h ▸ h'
  | h, .inl h' => h' ▸ h
  | .inr ⟨a, ha, _, _, h1, _⟩, .inr ⟨_, _, d, hd, _, h4⟩ => .inr ⟨a, ha, d, hd, h1, h4⟩

/-- The largest congruence inside "equal, or both in `B`". -/
def syn (B : Set S) : Con S where
  r x y := ∀ p q : WithOne S, E B (p * ↑x * q) (p * ↑y * q)
  iseqv := ⟨fun _ _ _ => .inl rfl, fun h p q => (h p q).symm,
    fun h1 h2 p q => (h1 p q).trans (h2 p q)⟩
  mul' := by
    intro w x y z h1 h2 p q
    have a := h1 p (↑y * q)
    have b := h2 (p * ↑x) q
    simp only [WithOne.coe_mul, mul_assoc] at a b ⊢
    exact a.trans b

lemma syn_iff {B : Set S} {x y : S} :
    syn B x y ↔ ∀ p q : WithOne S, E B (p * ↑x * q) (p * ↑y * q) := Iff.rfl

lemma separated_of_con (K : Con S) [Finite K.Quotient] {r s : S} (h : ¬ K r s) :
    Separated r s := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K.Quotient
  let inst : Semigroup (Fin n) :=
    { mul := fun a b => e (e.symm a * e.symm b)
      mul_assoc := fun a b c => by
        change e (e.symm (e _) * _) = e (_ * e.symm (e _))
        simp only [Equiv.symm_apply_apply, mul_assoc] }
  refine ⟨Fin n, inst, inferInstance,
    @MulHom.mk _ _ _ inst.toMul (fun x => e (x : K.Quotient)) (fun x y => ?_), fun he => h ?_⟩
  · change _ = e (e.symm (e _) * e.symm (e _))
    simp only [Equiv.symm_apply_apply, Con.coe_mul]
  · exact (Con.eq K).1 (e.injective he)

lemma separated_of_syn (B : Set S) (hB : Finite (syn B).Quotient) {r s : S} (hr : r ∉ B)
    (hrs : r ≠ s) : Separated r s := by
  refine separated_of_con (syn B) fun h => ?_
  have := h 1 1
  simp only [one_mul, mul_one] at this
  rcases this with h | ⟨a, ha, b, hb, h1, h2⟩
  · exact hrs (WithOne.coe_injective h)
  · exact hr (WithOne.coe_injective h1 ▸ ha)

lemma finite_quot (K : Con S) (T : Set K.Quotient) (hT : T.Finite)
    (h : ∀ x : S, (x : K.Quotient) ∈ T) : Finite K.Quotient := by
  refine Set.finite_univ_iff.1 (hT.subset fun q _ => ?_)
  induction q using Con.induction_on with
  | H x => exact h x

lemma one_class (K : Con S) (A : Set S) (h : ∀ x ∈ A, ∀ y ∈ A, K x y) :
    ((fun x : S => (x : K.Quotient)) '' A).Finite := by
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (Con.eq K).2 (h x hx y hy)

def IsIdeal (I : Set S) : Prop := ∀ x ∈ I, ∀ s, s * x ∈ I ∧ x * s ∈ I

lemma IsIdeal.ctx {I : Set S} (h : IsIdeal I) {x : S} (hx : x ∈ I) (p q : WithOne S) :
    ∃ b ∈ I, p * ↑x * q = ↑b := by
  have h1 : ∃ b ∈ I, p * ↑x = ↑b := by
    induction p using w1_cases with
    | one => exact ⟨x, hx, one_mul _⟩
    | coe p => exact ⟨p * x, (h x hx p).1, rfl⟩
  obtain ⟨b, hb, e⟩ := h1
  rw [e]
  induction q using w1_cases with
  | one => exact ⟨b, hb, mul_one _⟩
  | coe q => exact ⟨b * q, (h b hb q).2, rfl⟩

lemma syn_ideal {B I : Set S} (h : IsIdeal I) (hI : I ⊆ B) :
    ∀ x ∈ I, ∀ y ∈ I, syn B x y := by
  intro x hx y hy p q
  obtain ⟨a, ha, e1⟩ := h.ctx hx p q
  obtain ⟨b, hb, e2⟩ := h.ctx hy p q
  exact .inr ⟨a, hI ha, b, hI hb, e1, e2⟩

/-- Rees quotient by an ideal with finite complement. -/
lemma separated_of_ideal (I : Set S) (h : IsIdeal I) (hf : Iᶜ.Finite) {r s : S} (hr : r ∉ I)
    (hrs : r ≠ s) : Separated r s := by
  refine separated_of_syn I (finite_quot _ _
    ((one_class (syn I) I (syn_ideal h subset_rfl)).union (hf.image fun x : S => (x : (syn I).Quotient))) fun x => ?_) hr hrs
  by_cases hx : x ∈ I
  · exact .inl ⟨x, hx, rfl⟩
  · exact .inr ⟨x, hx, rfl⟩

end UNION2F
