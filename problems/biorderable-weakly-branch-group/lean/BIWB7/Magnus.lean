import BIWB7.Interfaces

/-! # Lemma 4: the Magnus order on a coloured product of free groups -/
namespace BIWB7
open Classical

/-- Power series in non-commuting variables, as coefficient functions on words. -/
def Ser (Ω : Type) : Type := List Ω → ℤ

namespace Ser
variable {Ω : Type}

/-- Product of series (sum over all splittings of the word, by recursion on the word). -/
def conv : (List Ω → ℤ) → (List Ω → ℤ) → List Ω → ℤ
  | φ, ψ, [] => φ [] * ψ []
  | φ, ψ, a :: t => φ [] * ψ (a :: t) + conv (fun l => φ (a :: l)) ψ t

/-- The series `1`. -/
def e : List Ω → ℤ
  | [] => 1
  | _ :: _ => 0

theorem conv_zero (ψ : List Ω → ℤ) (l) : conv (fun _ => 0) ψ l = 0 := by
  induction l with
  | nil => simp [conv]
  | cons a t ih => simp [conv, ih]

theorem conv_add (φ φ' ψ : List Ω → ℤ) (l) :
    conv (fun x => φ x + φ' x) ψ l = conv φ ψ l + conv φ' ψ l := by
  induction l generalizing φ φ' with
  | nil => simp [conv, add_mul]
  | cons a t ih => simp only [conv, ih]; ring

theorem conv_smul (k : ℤ) (φ ψ : List Ω → ℤ) (l) :
    conv (fun x => k * φ x) ψ l = k * conv φ ψ l := by
  induction l generalizing φ with
  | nil => simp [conv, mul_assoc]
  | cons a t ih => simp only [conv, ih]; ring

theorem conv_assoc (φ ψ χ : List Ω → ℤ) (l) : conv (conv φ ψ) χ l = conv φ (conv ψ χ) l := by
  induction l generalizing φ with
  | nil => simp [conv, mul_assoc]
  | cons a t ih =>
    have h : (fun l => conv φ ψ (a :: l)) =
        fun x => φ [] * ψ (a :: x) + conv (fun l => φ (a :: l)) ψ x := rfl
    rw [conv, h, conv_add, conv_smul, ih]
    simp only [conv]; ring

theorem e_conv (φ : List Ω → ℤ) (l) : conv e φ l = φ l := by
  cases l with
  | nil => simp [conv, e]
  | cons a t =>
    have h : (fun l => e (a :: l)) = fun _ : List Ω => (0 : ℤ) := rfl
    simp [conv, conv_zero, e]

theorem conv_e (φ : List Ω → ℤ) (l) : conv φ e l = φ l := by
  induction l generalizing φ with
  | nil => simp [conv, e]
  | cons a t ih => simp [conv, ih, e]

instance : Monoid (Ser Ω) where
  mul := conv
  one := e
  mul_assoc a b c := funext (conv_assoc a b c)
  one_mul a := funext (e_conv a)
  mul_one a := funext (conv_e a)

theorem mul_nil (φ ψ : Ser Ω) : (φ * ψ) [] = φ [] * ψ [] := rfl
theorem mul_cons (φ ψ : Ser Ω) (a t) :
    (φ * ψ) (a :: t) = φ [] * ψ (a :: t) + conv (fun l => φ (a :: l)) ψ t := rfl
theorem one_nil : (1 : Ser Ω) [] = 1 := rfl
theorem one_cons (a : Ω) (t) : (1 : Ser Ω) (a :: t) = 0 := rfl

/-- `1 + X_ω`. -/
noncomputable def x (ω : Ω) : List Ω → ℤ
  | [] => 1
  | a :: t => if a = ω then e t else 0

/-- `(1 + X_ω)⁻¹`. -/
noncomputable def y (ω : Ω) : List Ω → ℤ
  | [] => 1
  | a :: t => if a = ω then - y ω t else 0

theorem x_mul_cons (ω a : Ω) (φ : List Ω → ℤ) (t) :
    conv (x ω) φ (a :: t) = φ (a :: t) + if a = ω then φ t else 0 := by
  rw [conv]
  by_cases h : a = ω
  · have : (fun l => x ω (a :: l)) = e := by funext l; simp [x, h]
    rw [this, e_conv]; simp [x, h]
  · have : (fun l => x ω (a :: l)) = fun _ => 0 := by funext l; simp [x, h]
    rw [this, conv_zero]; simp [x, h]

theorem x_mul_y (ω : Ω) (l) : conv (x ω) (y ω) l = e l := by
  cases l with
  | nil => simp [conv, x, y, e]
  | cons a t => rw [x_mul_cons]; by_cases h : a = ω <;> simp [y, e, h]

theorem y_mul_x (ω : Ω) (l) : conv (y ω) (x ω) l = e l := by
  induction l with
  | nil => simp [conv, x, y, e]
  | cons a t ih =>
    rw [conv]
    by_cases h : a = ω
    · have h1 : (fun l => y ω (a :: l)) = fun l => (-1) * y ω l := by funext l; simp [y, h]
      rw [h1, conv_smul, ih]; simp [x, y, h, e]
    · have h1 : (fun l => y ω (a :: l)) = fun _ => 0 := by funext l; simp [y, h]
      rw [h1, conv_zero]; simp [x, h, e]

/-- The Magnus map. -/
noncomputable def mu : FreeGroup Ω →* Ser Ω :=
  (Units.coeHom (Ser Ω)).comp (FreeGroup.lift fun ω => ⟨x ω, y ω, funext (x_mul_y ω), funext (y_mul_x ω)⟩)

theorem mu_of (ω : Ω) : mu (FreeGroup.of ω) = x ω := by simp [mu]; rfl

theorem mu_of_mul (ω a : Ω) (g : FreeGroup Ω) (t) :
    mu (FreeGroup.of ω * g) (a :: t) = mu g (a :: t) + if a = ω then mu g t else 0 := by
  rw [map_mul, mu_of]; exact x_mul_cons ω a (mu g) t

theorem mu_nil (f : FreeGroup Ω) : mu f [] = 1 := by
  let ev : Ser Ω →* ℤ := ⟨⟨fun φ => φ [], rfl⟩, fun _ _ => rfl⟩
  have : ev.comp mu = 1 := by
    ext ω
    change mu (FreeGroup.of ω) [] = 1
    rw [mu_of]; rfl
  exact DFunLike.congr_fun this f

/-! ### Restriction of the alphabet -/

theorem conv_res (S : Set Ω) (φ ψ : List Ω → ℤ) (l) :
    (if ∀ a ∈ l, a ∈ S then conv φ ψ l else 0) =
      conv (fun l => if ∀ a ∈ l, a ∈ S then φ l else 0)
        (fun l => if ∀ a ∈ l, a ∈ S then ψ l else 0) l := by
  induction l generalizing φ with
  | nil => simp [conv]
  | cons a t ih =>
    by_cases ha : a ∈ S
    · have := ih (fun l => φ (a :: l))
      simp only [conv, List.mem_cons, forall_eq_or_imp, ha, true_and]
      rw [← this]
      by_cases ht : ∀ b ∈ t, b ∈ S
      · simp only [ite_eq_left ht]; simp
      · simp only [ite_eq_right ht]; simp
    · simp [conv, ha, conv_zero]

/-- Forget all words with a letter outside `S`. -/
noncomputable def res (S : Set Ω) : Ser Ω →* Ser Ω where
  toFun φ := fun l => if ∀ a ∈ l, a ∈ S then φ l else 0
  map_one' := by
    funext l; cases l with
    | nil => simp
    | cons a t => simp [one_cons]
  map_mul' φ ψ := funext (conv_res S φ ψ)

theorem supp_of_mem {S : Set Ω} {f : FreeGroup Ω}
    (hf : f ∈ Subgroup.closure (FreeGroup.of '' S)) {l : List Ω} (hl : mu f l ≠ 0) :
    ∀ a ∈ l, a ∈ S := by
  have key : Subgroup.closure (FreeGroup.of '' S) ≤ ((res S).comp mu).eqLocus mu := by
    rw [Subgroup.closure_le]
    rintro _ ⟨ω, hω, rfl⟩
    change res S (mu (FreeGroup.of ω)) = mu (FreeGroup.of ω)
    rw [mu_of]
    funext l
    change (if ∀ a ∈ l, a ∈ S then x ω l else 0) = x ω l
    split_ifs with h
    · rfl
    · match l with
      | [] => simp at h
      | [a] =>
        have : a ≠ ω := by rintro rfl; simp [hω] at h
        simp [x, this]
      | a :: b :: t => simp [x, e]
  have h : res S (mu f) = mu f := key hf
  by_contra hn
  apply hl
  rw [← h]
  exact ite_eq_right hn

theorem exists_finite (f : FreeGroup Ω) :
    ∃ S : Set Ω, S.Finite ∧ f ∈ Subgroup.closure (FreeGroup.of '' S) := by
  induction f using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, Subgroup.one_mem _⟩
  | of ω => exact ⟨{ω}, Set.finite_singleton _, Subgroup.subset_closure ⟨ω, rfl, rfl⟩⟩
  | inv_of ω h => obtain ⟨S, h1, h2⟩ := h; exact ⟨S, h1, Subgroup.inv_mem _ h2⟩
  | mul a b ha hb =>
    obtain ⟨S, h1, h2⟩ := ha
    obtain ⟨T, h3, h4⟩ := hb
    exact ⟨S ∪ T, h1.union h3, Subgroup.mul_mem _
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_left) h2)
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_right) h4)⟩

theorem finite_words {S : Set Ω} (hS : S.Finite) (n : ℕ) :
    {l : List Ω | l.length = n ∧ ∀ a ∈ l, a ∈ S}.Finite := by
  have : Finite S := hS
  refine ((List.finite_length_eq S n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨h1, h2⟩
  exact ⟨l.attach.map fun a => ⟨a.1, h2 a.1 a.2⟩, by simpa using h1, by simp [Function.comp_def]⟩

/-! ### Relabelling -/

theorem conv_map (s : Ω → Ω) (φ ψ : List Ω → ℤ) (l : List Ω) :
    conv φ ψ (l.map s) = conv (fun l => φ (l.map s)) (fun l => ψ (l.map s)) l := by
  induction l generalizing φ with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, conv, List.map_nil]; rw [ih]

theorem mu_map (s : Ω → Ω) (hs : Function.Injective s) (f : FreeGroup Ω) (l : List Ω) :
    mu (FreeGroup.map s f) (l.map s) = mu f l := by
  let E : Ser Ω →* Ser Ω :=
    { toFun := fun φ l => φ (l.map s)
      map_one' := by funext l; cases l <;> rfl
      map_mul' := fun φ ψ => funext (conv_map s φ ψ) }
  have : (E.comp mu).comp (FreeGroup.map s) = mu := by
    ext ω
    change (fun l => mu (FreeGroup.map s (FreeGroup.of ω)) (l.map s)) = mu (FreeGroup.of ω)
    rw [FreeGroup.map.of, mu_of, mu_of]
    funext l
    match l with
    | [] => rfl
    | [a] => simp [x, hs.eq_iff]
    | a :: b :: t => simp [x, e]
  exact congrFun (DFunLike.congr_fun this f) l

/-! ### Leading terms -/

theorem conv_lead (φ ψ : List Ω → ℤ) (l) (h : ∀ m : List Ω, m.length < l.length → φ m = 0) :
    conv φ ψ l = φ l * ψ [] := by
  induction l generalizing φ with
  | nil => rfl
  | cons a t ih =>
    rw [conv, ih _ fun m hm => h _ (by simpa using hm), h [] (by simp)]; simp

theorem conv_tail (φ ψ : List Ω → ℤ) (l) (h0 : ψ [] = 1)
    (h : ∀ m : List Ω, m ≠ [] → m.length ≤ l.length → ψ m = 0) : conv φ ψ l = φ l := by
  induction l generalizing φ with
  | nil => simp [conv, h0]
  | cons a t ih =>
    rw [conv, ih _ fun m h1 h2 => h m h1 (by simp; omega), h _ (by simp) le_rfl]; simp

theorem conv_add_left (φ ψ : List Ω → ℤ) (a : Ω) (t) (h1 : φ [] = 1) (h2 : ψ [] = 1)
    (h : ∀ m : List Ω, m ≠ [] → m.length < (a :: t).length → φ m = 0) :
    conv φ ψ (a :: t) = φ (a :: t) + ψ (a :: t) := by
  rw [conv, conv_lead _ _ _ fun m hm => h (a :: m) (by simp) (by simpa using hm), h1, h2]; ring

theorem conv_add_right (φ ψ : List Ω → ℤ) (a : Ω) (t) (h1 : φ [] = 1) (h2 : ψ [] = 1)
    (h : ∀ m : List Ω, m ≠ [] → m.length < (a :: t).length → ψ m = 0) :
    conv φ ψ (a :: t) = φ (a :: t) + ψ (a :: t) := by
  rw [conv, conv_tail _ _ _ h2 fun m h1 h2 => h m h1 (by simp; omega), h1]; ring

theorem mu_mul_left (f g : FreeGroup Ω) (l) (hl : l ≠ [])
    (h : ∀ m : List Ω, m ≠ [] → m.length < l.length → mu f m = 0) :
    mu (f * g) l = mu f l + mu g l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [map_mul]; exact conv_add_left _ _ a t (mu_nil f) (mu_nil g) h

theorem mu_mul_right (f g : FreeGroup Ω) (l) (hl : l ≠ [])
    (h : ∀ m : List Ω, m ≠ [] → m.length < l.length → mu g m = 0) :
    mu (f * g) l = mu f l + mu g l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [map_mul]; exact conv_add_right _ _ a t (mu_nil f) (mu_nil g) h

theorem mu_conj (h g : FreeGroup Ω) (n : ℕ)
    (hg : ∀ m : List Ω, m ≠ [] → m.length < n → mu g m = 0) :
    ∀ (k : ℕ) (l : List Ω), l.length = k → l ≠ [] → k ≤ n → mu (h * g * h⁻¹) l = mu g l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hk hl hn
    have h1 := mu_mul_right h g l hl fun m h1 h2 => hg m h1 (by omega)
    have h2 := mu_mul_left (h * g * h⁻¹) h l hl fun m h1 h2 => by
      rw [ih m.length (by omega) m rfl h1 (by omega), hg m h1 (by omega)]
    rw [inv_mul_cancel_right] at h2
    linarith

theorem mu_inv (f : FreeGroup Ω) (l) (hl : l ≠ [])
    (h : ∀ m : List Ω, m ≠ [] → m.length < l.length → mu f m = 0) : mu f⁻¹ l = - mu f l := by
  have := mu_mul_left f f⁻¹ l hl h
  rw [mul_inv_cancel, map_one] at this
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rw [one_cons] at this; linarith

/-! ### Injectivity -/

/-- Sign of a letter. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

theorem letter_ne (ω : Ω) (b : Bool) (φ : FreeGroup Ω) (l : List Ω) (h : l.head? ≠ some ω) :
    mu (FreeGroup.mk [(ω, b)] * φ) l = mu φ l := by
  have hx : ∀ g : FreeGroup Ω, mu (FreeGroup.of ω * g) l = mu g l := fun g => by
    cases l with
    | nil => rw [mu_nil, mu_nil]
    | cons a t =>
      have : a ≠ ω := by simpa using h
      rw [mu_of_mul]; simp [this]
  cases b with
  | true => exact hx φ
  | false =>
    have h2 : FreeGroup.mk [(ω, false)] = (FreeGroup.of ω)⁻¹ := rfl
    rw [h2, ← hx, mul_inv_cancel_left]

theorem letter_eq (ω : Ω) (b : Bool) (φ : FreeGroup Ω) (l : List Ω) (h : l.head? ≠ some ω) :
    mu (FreeGroup.mk [(ω, b)] * φ) (ω :: l) = mu φ (ω :: l) + sg b * mu φ l := by
  have hx : ∀ g : FreeGroup Ω, mu (FreeGroup.of ω * g) (ω :: l) = mu g (ω :: l) + mu g l :=
    fun g => by rw [mu_of_mul]; simp
  cases b with
  | true => simp only [sg, ite_true, one_mul]; exact hx φ
  | false =>
    have h2 : FreeGroup.mk [(ω, false)] = (FreeGroup.of ω)⁻¹ := rfl
    have h3 := letter_ne ω false φ l h
    have h4 := hx ((FreeGroup.of ω)⁻¹ * φ)
    rw [mul_inv_cancel_left] at h4
    rw [h2] at h3 ⊢
    have h5 : sg false = -1 := rfl
    rw [h5]; linarith

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl

/-- The coefficient of the word of syllables of a reduced word is non-zero. -/
theorem reduced_coef (L : List (Ω × Bool)) : ∀ (ω : Ω) (b : Bool),
    FreeGroup.IsReduced ((ω, b) :: L) → ∃ l : List Ω, l.head? ≠ some ω ∧
      (ω :: l).IsChain (· ≠ ·) ∧
      0 < sg b * mu (FreeGroup.mk ((ω, b) :: L)) l * mu (FreeGroup.mk ((ω, b) :: L)) (ω :: l) ∧
      ∀ m : List Ω, m.IsChain (· ≠ ·) →
        (l.length + 1 < m.length ∨ m.length = l.length + 1 ∧ m.head? ≠ some ω) →
        mu (FreeGroup.mk ((ω, b) :: L)) m = 0 := by
  induction L with
  | nil =>
    intro ω b _
    have e1 : FreeGroup.mk [(ω, b)] = FreeGroup.mk [(ω, b)] * 1 := (mul_one _).symm
    refine ⟨[], by simp, by simp, ?_, ?_⟩
    · rw [e1, letter_eq _ _ _ _ (by simp), mu_nil, mu_nil, map_one, one_cons]
      have := sg_sq b
      nlinarith
    · intro m hm h
      rw [e1]
      match m with
      | [] => simp at h
      | a :: t =>
        by_cases ha : a = ω
        · subst ha
          have ht : t.head? ≠ some a := by
            cases t with
            | nil => simp
            | cons c t => simp at hm ⊢; exact fun h => hm.1 h.symm
          rw [letter_eq _ _ _ _ ht, map_one, one_cons]
          match t with
          | [] => simp at h
          | c :: t => simp [one_cons]
        · rw [letter_ne _ _ _ _ (by simpa using ha), map_one, one_cons]
  | cons p L ih =>
    obtain ⟨ω', b'⟩ := p
    intro ω b hr
    have hr' : (ω = ω' → b = b') ∧ FreeGroup.IsReduced ((ω', b') :: L) := by
      simpa [FreeGroup.IsReduced] using hr
    obtain ⟨l, h1, h2, h3, h4⟩ := ih ω' b' hr'.2
    have e1 : FreeGroup.mk ((ω, b) :: (ω', b') :: L) =
        FreeGroup.mk [(ω, b)] * FreeGroup.mk ((ω', b') :: L) := by simp [FreeGroup.mul_mk]
    rw [e1]
    set g := FreeGroup.mk ((ω', b') :: L) with hg
    have hchain : ∀ (t : List Ω), (ω :: t).IsChain (· ≠ ·) →
        t.head? ≠ some ω ∧ t.IsChain (· ≠ ·) := by
      intro t ht
      cases t with
      | nil => simp
      | cons c t => simp at ht ⊢; exact ⟨fun h => ht.1 h.symm, ht.2⟩
    by_cases hω : ω = ω'
    · have hb := hr'.1 hω
      subst hω; subst hb
      refine ⟨l, h1, h2, ?_, ?_⟩
      · rw [letter_eq _ _ _ _ h1, letter_ne _ _ _ _ h1]
        have := sg_sq b
        have h5 : sg b * mu g l * (mu g (ω :: l) + sg b * mu g l) =
          sg b * mu g l * mu g (ω :: l) + (sg b * sg b) * (mu g l)^2 := by ring
        rw [h5, this]; positivity
      · intro m hm h
        by_cases hh : m.head? = some ω
        · obtain ⟨t, rfl⟩ : ∃ t, m = ω :: t := by
            cases m with
            | nil => simp at hh
            | cons c t => simp at hh; exact ⟨t, by rw [hh]⟩
          obtain ⟨h6, h7⟩ := hchain t hm
          have h8 : l.length + 1 < (ω :: t).length := by
            rcases h with h | h
            · exact h
            · exact absurd hh h.2
          rw [letter_eq _ _ _ _ h6, h4 _ hm (Or.inl h8), h4 t h7 ?_]
          · simp
          · simp at h8
            by_cases h9 : l.length + 1 < t.length
            · exact Or.inl h9
            · exact Or.inr ⟨by omega, h6⟩
        · rw [letter_ne _ _ _ _ hh]; exact h4 m hm h
    · have h0 : (ω' :: l).head? ≠ some ω := by simpa using fun h : ω' = ω => hω h.symm
      have hc : (ω :: ω' :: l).IsChain (· ≠ ·) := by
        rw [List.isChain_cons_cons]; exact ⟨hω, h2⟩
      refine ⟨ω' :: l, h0, hc, ?_, ?_⟩
      · rw [letter_eq _ _ _ _ h0, letter_ne _ _ _ _ h0, h4 _ hc (Or.inl (by simp))]
        have h5 : mu g (ω' :: l) ≠ 0 := by intro h; rw [h] at h3; simp at h3
        have h6 : sg b * mu g (ω' :: l) * (0 + sg b * mu g (ω' :: l)) =
          (sg b * sg b) * (mu g (ω' :: l))^2 := by ring
        rw [h6, sg_sq]; positivity
      · intro m hm h
        simp only [List.length_cons] at h
        by_cases hh : m.head? = some ω
        · obtain ⟨t, rfl⟩ : ∃ t, m = ω :: t := by
            cases m with
            | nil => simp at hh
            | cons c t => simp at hh; exact ⟨t, by rw [hh]⟩
          obtain ⟨h6, h7⟩ := hchain t hm
          have h8 : l.length + 1 + 1 < (ω :: t).length := by
            rcases h with h | h
            · exact h
            · exact absurd hh h.2
          simp at h8
          rw [letter_eq _ _ _ _ h6, h4 _ hm (Or.inl (by simp; omega)), h4 t h7 (Or.inl (by omega))]
          simp
        · rw [letter_ne _ _ _ _ hh]; exact h4 m hm (Or.inl (by omega))

theorem exists_coef (f : FreeGroup Ω) (hf : f ≠ 1) : ∃ l : List Ω, l ≠ [] ∧ mu f l ≠ 0 := by
  have h1 : FreeGroup.mk f.toWord = f := FreeGroup.mk_toWord
  have h2 : FreeGroup.IsReduced f.toWord := FreeGroup.isReduced_toWord
  match hw : f.toWord with
  | [] => exact absurd (FreeGroup.toWord_eq_nil_iff.1 hw) hf
  | (ω, b) :: L =>
    rw [hw] at h1 h2
    obtain ⟨l, -, -, h, -⟩ := reduced_coef L ω b h2
    rw [h1] at h
    exact ⟨ω :: l, by simp, fun h0 => by rw [h0] at h; simp at h⟩

end Ser

/-! ### The cone -/
open Ser
variable {Ω V : Type}

/-- Coefficient of a word in the component given by the colour of its first letter. -/
noncomputable def cf (c : Ω → V) (f : V → FreeGroup Ω) : List Ω → ℤ
  | [] => 0
  | a :: t => mu (f (c a)) (a :: t)

/-- `l` comes before `m`: shorter, or of equal length and lexicographically larger. -/
def Bef [LinearOrder Ω] (l m : List Ω) : Prop :=
  l.length < m.length ∨ l.length = m.length ∧ m < l

/-- The first non-zero coefficient of `f` is at `l`. -/
def Van [LinearOrder Ω] (c : Ω → V) (f : V → FreeGroup Ω) (l : List Ω) : Prop :=
  ∀ m, Bef m l → cf c f m = 0

/-- The positive cone. -/
def cone [LinearOrder Ω] (c : Ω → V) : Set (V → FreeGroup Ω) :=
  {f | f ∈ Col c ∧ ∃ l, 0 < cf c f l ∧ Van c f l}

theorem cf_col {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) {n : ℕ}
    (h : ∀ m : List Ω, m.length < n → cf c f m = 0) (v : V) (m : List Ω) (hm : m ≠ [])
    (hn : m.length < n) : mu (f v) m = 0 := by
  by_contra h0
  cases m with
  | nil => exact hm rfl
  | cons a t =>
    have : c a = v := supp_of_mem (hf v) h0 a (by simp)
    have h1 := h _ hn
    rw [cf, this] at h1
    exact h0 h1

theorem cf_mul {c : Ω → V} {f g : V → FreeGroup Ω} (hf : f ∈ Col c) (l : List Ω)
    (h : ∀ m : List Ω, m.length < l.length → cf c f m = 0) :
    cf c (f * g) l = cf c f l + cf c g l := by
  cases l with
  | nil => simp [cf]
  | cons a t => exact mu_mul_left _ _ _ (by simp) fun m h1 h2 => cf_col hf h _ m h1 h2

theorem cf_inv {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) (l : List Ω)
    (h : ∀ m : List Ω, m.length < l.length → cf c f m = 0) : cf c f⁻¹ l = - cf c f l := by
  cases l with
  | nil => simp [cf]
  | cons a t => exact mu_inv _ _ (by simp) fun m h1 h2 => cf_col hf h _ m h1 h2

theorem cf_conj {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) (u : V → FreeGroup Ω)
    {n : ℕ} (h : ∀ m : List Ω, m.length < n → cf c f m = 0) (l : List Ω) (hl : l.length ≤ n) :
    cf c (u * f * u⁻¹) l = cf c f l := by
  cases l with
  | nil => simp [cf]
  | cons a t => exact mu_conj _ _ n (fun m h1 h2 => cf_col hf h _ m h1 h2) _ _ rfl (by simp) hl

section
variable [LinearOrder Ω]

theorem Bef.trans {l m k : List Ω} (h : Bef l m) (h' : Bef m k) : Bef l k := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, h2.trans h1⟩

theorem Bef.le {l m : List Ω} (h : Bef l m) : l.length ≤ m.length := by
  rcases h with h | h <;> omega

theorem bef_tri (l m : List Ω) : Bef l m ∨ l = m ∨ Bef m l := by
  unfold Bef
  rcases lt_trichotomy l.length m.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy l m with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact Or.inr (Or.inr (Or.inl h))

theorem mul_aux {c : Ω → V} {f g : V → FreeGroup Ω} (hf : f ∈ Col c) (hg : g ∈ Col c)
    {l : List Ω} (h1 : Van c f l) (h2 : Van c g l) (h : 0 < cf c f l + cf c g l) :
    f * g ∈ cone c := by
  refine ⟨Subgroup.mul_mem _ hf hg, l, ?_, fun m hm => ?_⟩
  · rwa [cf_mul hf l fun m hm => h1 m (Or.inl hm)]
  · rw [cf_mul hf m fun k hk => h1 k (Or.inl (lt_of_lt_of_le hk hm.le)), h1 m hm, h2 m hm,
      add_zero]

theorem exists_first [Finite V] {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) (h : f ≠ 1) :
    ∃ l, cf c f l ≠ 0 ∧ Van c f l := by
  have h1 : ∃ n, ∃ l : List Ω, l.length = n ∧ cf c f l ≠ 0 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    obtain ⟨l, hl, h0⟩ := exists_coef (f v) hv
    by_contra hn
    push Not at hn
    exact h0 (cf_col hf (n := l.length + 1) (fun m _ => hn _ m rfl) v l hl (by omega))
  obtain ⟨l0, hl0, hc0⟩ := Nat.find_spec h1
  have hmin : ∀ m : List Ω, m.length < Nat.find h1 → cf c f m = 0 := fun m hm => by
    by_contra h0
    exact Nat.find_min h1 hm ⟨m, rfl, h0⟩
  choose S hS hS' using fun v => exists_finite (f v)
  have hfin : {l : List Ω | l.length = Nat.find h1 ∧ cf c f l ≠ 0}.Finite := by
    refine (finite_words (Set.finite_iUnion hS) (Nat.find h1)).subset ?_
    rintro l ⟨h2, h3⟩
    refine ⟨h2, fun a ha => ?_⟩
    cases l with
    | nil => simp at ha
    | cons b t => exact Set.mem_iUnion.2 ⟨c b, supp_of_mem (hS' (c b)) h3 a ha⟩
  obtain ⟨l, ⟨h2, h3⟩, h4⟩ := Set.exists_max_image _ id hfin ⟨l0, hl0, hc0⟩
  refine ⟨l, h3, fun m hm => ?_⟩
  rcases hm with hm | ⟨hm, hlt⟩
  · exact hmin m (by omega)
  · by_contra h0
    exact absurd (h4 m ⟨by omega, h0⟩) (not_le.2 hlt)

theorem isCone_cone [Finite V] (c : Ω → V) : IsCone (Col c) (cone c) where
  sub := fun _ h => h.1
  mul := by
    rintro f ⟨hf, l, h1, h2⟩ g ⟨hg, m, h3, h4⟩
    rcases bef_tri l m with h | h | h
    · exact mul_aux hf hg h2 (fun k hk => h4 k (hk.trans h)) (by rw [h4 l h]; simpa using h1)
    · subst h; exact mul_aux hf hg h2 h4 (add_pos h1 h3)
    · exact mul_aux hf hg (fun k hk => h2 k (hk.trans h)) h4 (by rw [h2 m h]; simpa using h3)
  conj := by
    rintro u hu f ⟨hf, l, h1, h2⟩
    have h3 := fun m hm => cf_conj hf u (n := l.length) (fun m hm => h2 m (Or.inl hm)) m hm
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hf) (Subgroup.inv_mem _ hu), l, ?_, ?_⟩
    · rwa [h3 l le_rfl]
    · intro m hm; rw [h3 m hm.le]; exact h2 m hm
  one := by
    rintro ⟨-, l, h, -⟩
    cases l with
    | nil => simp [cf] at h
    | cons a t => simp [cf, one_cons] at h
  tri := by
    intro f hf
    by_cases h : f = 1
    · exact Or.inr (Or.inl h)
    obtain ⟨l, h1, h2⟩ := exists_first hf h
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · refine Or.inr (Or.inr ⟨Subgroup.inv_mem _ hf, l, ?_, fun m hm => ?_⟩)
      · rw [cf_inv hf l fun m hm => h2 m (Or.inl hm)]; linarith
      · rw [cf_inv hf m fun k hk => h2 k (Or.inl (lt_of_lt_of_le hk hm.le)), h2 m hm, neg_zero]
    · exact Or.inl ⟨hf, l, h3, h2⟩

end

/-- Lemma 4 (Magnus order). -/
theorem lemma4 : Lemma4 := by
  intro Ω V _ _ c
  refine ⟨cone c, isCone_cone c, ?_⟩
  rintro s t hst f ⟨hf, l, h1, h2⟩
  have key : ∀ m : List Ω, cf c (fun v => FreeGroup.map s (f (t.symm v))) (m.map s) = cf c f m := by
    intro m
    cases m with
    | nil => rfl
    | cons a m =>
      change mu (FreeGroup.map s (f (t.symm (c (s a))))) ((a :: m).map s) = _
      rw [mu_map _ s.injective, hst, Equiv.symm_apply_apply]; rfl
  refine ⟨fun v => ?_, l.map s, by rwa [key], fun m hm => ?_⟩
  · have h3 := Subgroup.mem_map_of_mem (FreeGroup.map s) (hf (t.symm v))
    rw [MonoidHom.map_closure] at h3
    refine Subgroup.closure_mono ?_ h3
    rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    refine ⟨s ω, ?_, by simp⟩
    have : c ω = t.symm v := hω
    simp [hst, this]
  · have h4 : m = (m.map s.symm).map s := by simp [Function.comp_def]
    rw [h4, key]
    apply h2
    rcases hm with hm | ⟨hm, h5⟩
    · exact Or.inl (by simpa using hm)
    · refine Or.inr ⟨by simpa using hm, ?_⟩
      have := List.map_lt (f := s.symm) (fun _ _ h => s.symm.strictMono h) h5
      simpa [Function.comp_def] using this

#print axioms lemma4

end BIWB7
