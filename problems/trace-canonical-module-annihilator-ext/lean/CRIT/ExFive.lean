import CRIT.Normal

/-! Example E5: a five-dimensional normal domain where part (2) fails and part (1) holds. -/

open IsLocalRing Pointwise MvPowerSeries

universe u

set_option linter.unusedVariables false

namespace TRACE216

/-- exponent vector in five variables -/
noncomputable def x5 (a b c d e : ℕ) : Ex 5 := Finsupp.equivFunOnFinite.symm ![a, b, c, d, e]
@[simp] lemma x5_0 (a b c d e : ℕ) : x5 a b c d e 0 = a := rfl
@[simp] lemma x5_1 (a b c d e : ℕ) : x5 a b c d e 1 = b := rfl
@[simp] lemma x5_2 (a b c d e : ℕ) : x5 a b c d e 2 = c := rfl
@[simp] lemma x5_3 (a b c d e : ℕ) : x5 a b c d e 3 = d := rfl
@[simp] lemma x5_4 (a b c d e : ℕ) : x5 a b c d e 4 = e := rfl
lemma fa5 {P : Fin 5 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _⟩, fun ⟨h0, h1, h2, h3, h4⟩ i => by fin_cases i <;> assumption⟩
lemma ext5 {e f : Ex 5} : e = f ↔ e 0 = f 0 ∧ e 1 = f 1 ∧ e 2 = f 2 ∧ e 3 = f 3 ∧ e 4 = f 4 := by
  rw [DFunLike.ext_iff, fa5]
lemma le5 {e f : Ex 5} : e ≤ f ↔ e 0 ≤ f 0 ∧ e 1 ≤ f 1 ∧ e 2 ≤ f 2 ∧ e 3 ≤ f 3 ∧ e 4 ≤ f 4 := by
  rw [Finsupp.le_def, fa5]

namespace E5

/-- monomials in `x₁, x₂` of degree divisible by 3 times monomials in `y₁, y₂, y₃` of even degree -/
def S : AddSubmonoid (Ex 5) where
  carrier := {e | (e 0 + e 1) % 3 = 0 ∧ (e 2 + e 3 + e 4) % 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega

/-- the exponents of the canonical module -/
def A : Set (Ex 5) := {e | (e 0 + e 1) % 3 = 1 ∧ (e 2 + e 3 + e 4) % 2 = 1}

lemma mS {e : Ex 5} : e ∈ S ↔ (e 0 + e 1) % 3 = 0 ∧ (e 2 + e 3 + e 4) % 2 = 0 := Iff.rfl
lemma mA {e : Ex 5} : e ∈ A ↔ (e 0 + e 1) % 3 = 1 ∧ (e 2 + e 3 + e 4) % 2 = 1 := Iff.rfl

lemma hA : Stab S A := by
  intro s hs a ha
  simp only [mS, mA, Finsupp.add_apply] at *; omega

lemma gS : ∀ s ∈ S, ∀ e, e + s ∈ S → e ∈ S := by
  intro s hs e he
  simp only [mS, Finsupp.add_apply] at *; omega
lemma gA : ∀ s ∈ S, ∀ e, e + s ∈ A → e ∈ A := by
  intro s hs e he
  simp only [mS, mA, Finsupp.add_apply] at *; omega

variable (k : Type u) [Field k]

/-- completion of `k[x₁,x₂]^{(3)} ⊗ k[y₁,y₂,y₃]^{(2)}` -/
abbrev R : Type u := RS k S
/-- its canonical module -/
abbrev W : Type u := VA k hA

instance noeth_all : IsNoetherian (R k) (PS k 5) := noeth_of_div 6 (by norm_num) fun e he => by
  have h0 : 6 ∣ e 0 := he 0
  have h1 : 6 ∣ e 1 := he 1
  have h2 : 6 ∣ e 2 := he 2
  have h3 : 6 ∣ e 3 := he 3
  have h4 : 6 ∣ e 4 := he 4
  rw [mS]; omega
instance : IsNoetherianRing (R k) := noeth_ring_of
instance : Module.Finite (R k) (W k) := inferInstance
instance normal : IsIntegrallyClosed (R k) := normal_RS gS

noncomputable def β : Fin 12 → Ex 5 :=
  ![x5 0 0 0 0 0, x5 0 0 1 1 0, x5 0 0 1 0 1, x5 0 0 0 1 1,
    x5 1 2 0 0 0, x5 1 2 1 1 0, x5 1 2 1 0 1, x5 1 2 0 1 1,
    x5 2 1 0 0 0, x5 2 1 1 1 0, x5 2 1 1 0 1, x5 2 1 0 1 1]
noncomputable def ω : Fin 12 → Ex 5 :=
  ![x5 2 2 1 1 1, x5 2 2 0 0 1, x5 2 2 0 1 0, x5 2 2 1 0 0,
    x5 1 0 1 1 1, x5 1 0 0 0 1, x5 1 0 0 1 0, x5 1 0 1 0 0,
    x5 0 1 1 1 1, x5 0 1 0 0 1, x5 0 1 0 1 0, x5 0 1 1 0 0]

/-- the parameters `x₁³, x₂³, y₁², y₂², y₃²` -/
noncomputable def θ : List (Ex 5) := [x5 3 0 0 0 0, x5 0 3 0 0 0, x5 0 0 2 0 0, x5 0 0 0 2 0, x5 0 0 0 0 2]

lemma θS : ∀ m ∈ θ, m ∈ S := by simp [θ, mS]

lemma θd : θ.Pairwise fun m m' => ∀ i, m i = 0 ∨ m' i = 0 := by
  simp [θ, fa5]

/-- a vector not divisible by a parameter is small -/
lemma small (s : Ex 5) (h : ¬ ∃ m ∈ θ, m ≤ s) : s 0 ≤ 2 ∧ s 1 ≤ 2 ∧ s 2 ≤ 1 ∧ s 3 ≤ 1 ∧ s 4 ≤ 1 := by
  simp [θ, le5] at h; omega

theorem canonical : ringKrullDim (R k) = (5 : ℕ) ∧ IsCM (R k) ∧ IsCanonical (R k) 5 (W k) := by
  refine mono_canonical (k := k) hA θ θS ?_ (monReg_of gS θ θS θd) (monReg_of gA θ θS θd) (n := 12)
    (by norm_num) β ω ?_ ?_ ?_ (x5 2 2 1 1 1) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [θ, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [ext5]
  · intro i; fin_cases i <;> simp [β, mS]
  · intro i; fin_cases i <;> simp [ω, mA]
  · intro i j h
    rw [ext5] at h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [β] at h)
  · intro i; fin_cases i <;> simp [β, ω, ext5]
  · intro s hs
    by_cases h : ∃ m ∈ θ, m ≤ s
    · obtain ⟨m, hm, hms⟩ := h
      exact Or.inr ⟨m, hm, hms, gS m (θS m hm) _ (by rw [tsub_add_cancel_of_le hms]; exact hs)⟩
    left
    obtain ⟨b0, b1, b2, b3, b4⟩ := small s h
    rw [mS] at hs
    have hx : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 2) ∨ (s 0 = 2 ∧ s 1 = 1) := by omega
    have hy : (s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0) ∨ (s 2 = 1 ∧ s 3 = 1 ∧ s 4 = 0) ∨
      (s 2 = 1 ∧ s 3 = 0 ∧ s 4 = 1) ∨ (s 2 = 0 ∧ s 3 = 1 ∧ s 4 = 1) := by omega
    rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rcases hy with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
    · exact ⟨0, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨1, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨2, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨3, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨4, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨5, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨6, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨7, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨8, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨9, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨10, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨11, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
  · intro s hs
    by_cases h : ∃ m ∈ θ, m ≤ s
    · obtain ⟨m, hm, hms⟩ := h
      exact Or.inr ⟨m, hm, hms, gA m (θS m hm) _ (by rw [tsub_add_cancel_of_le hms]; exact hs)⟩
    left
    obtain ⟨b0, b1, b2, b3, b4⟩ := small s h
    rw [mA] at hs
    have hx : (s 0 = 2 ∧ s 1 = 2) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
    have hy : (s 2 = 1 ∧ s 3 = 1 ∧ s 4 = 1) ∨ (s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 1) ∨
      (s 2 = 0 ∧ s 3 = 1 ∧ s 4 = 0) ∨ (s 2 = 1 ∧ s 3 = 0 ∧ s 4 = 0) := by omega
    rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rcases hy with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
    · exact ⟨0, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨1, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨2, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨3, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨4, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨5, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨6, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨7, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨8, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨9, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨10, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
    · exact ⟨11, ext5.2 ⟨h0, h1, h2, h3, h4⟩⟩
  · intro m hm hle
    simp only [θ, List.mem_cons, List.not_mem_nil, or_false] at hm
    rw [le5] at hle
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at hle

lemma hF : Face S {e | e 0 + e 1 = 0 ∨ e 2 + e 3 + e 4 = 0} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega
lemma hP : Face S {e | e 0 + e 1 = 0} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega
lemma hQ : Face S {e | e 2 + e 3 + e 4 = 0} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega
lemma hQ2 : Face S {e | e 2 + e 3 = 0} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega
lemma hQ1 : Face S {e | e 2 = 0} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega
lemma hQ0 : Face S {e | True} := by
  intro a ha b hb h; trivial

theorem trace_eq : traceIdeal (R k) (W k) = mI k hF := by
  refine le_antisymm (trace_le_mI hA hF (x5 2 0 1 0 0) ?_ (n := 2)
    ![x5 1 0 1 0 0, x5 0 1 1 0 0, x5 1 0 0 1 0] ?_ ?_)
    (mI_le_trace' hA hF (ι := Fin 6) ![x5 1 0 1 0 0, x5 1 0 0 1 0, x5 1 0 0 0 1, x5 0 1 1 0 0,
      x5 0 1 0 1 0, x5 0 1 0 0 1] ?_ ?_)
  · intro a ha; simp [mS, mA] at *; omega
  · intro i; fin_cases i <;> simp [mA]
  · intro u hu c hc h e he
    have h1 := (h 1).1
    have h2 := (h 2).1
    simp [le5] at h1 h2
    simp [mS, mA, ext5] at hu hc he ⊢
    omega
  · intro i; fin_cases i <;> simp [mA]
  · intro e he h
    simp only [Set.mem_ofPred_eq, not_or] at h
    have hx : 1 ≤ e 0 ∨ 1 ≤ e 1 := by omega
    have hy : 1 ≤ e 2 ∨ 1 ≤ e 3 ∨ 1 ≤ e 4 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy | hy
    · exact ⟨0, by simp [le5]; omega, fun a ha => by simp [mS, mA] at *; omega⟩
    · exact ⟨1, by simp [le5]; omega, fun a ha => by simp [mS, mA] at *; omega⟩
    · exact ⟨2, by simp [le5]; omega, fun a ha => by simp [mS, mA] at *; omega⟩
    · exact ⟨3, by simp [le5]; omega, fun a ha => by simp [mS, mA] at *; omega⟩
    · exact ⟨4, by simp [le5]; omega, fun a ha => by simp [mS, mA] at *; omega⟩
    · exact ⟨5, by simp [le5]; omega, fun a ha => by simp [mS, mA] at *; omega⟩

instance pP : (mI k hP).IsPrime := mI_prime (fun a ha b hb => by simp at *; omega) rfl
instance pQ : (mI k hQ).IsPrime := mI_prime (fun a ha b hb => by simp at *; omega) rfl
instance pQ2 : (mI k hQ2).IsPrime := mI_prime (fun a ha b hb => by simp at *; omega) rfl
instance pQ1 : (mI k hQ1).IsPrime := mI_prime (fun a ha b hb => by simp at *; omega) rfl
instance pQ0 : (mI k hQ0).IsPrime := mI_prime (fun a ha b hb => trivial) trivial

lemma ass_P : mI k hP ∈ associatedPrimes (R k) (R k ⧸ traceIdeal (R k) (W k)) := by
  rw [trace_eq]
  exact ass_of_elem (mon k S (x5 0 0 2 0 0)) (mI_colon (by simp [mS]) fun e he => by simp)

lemma ass_Q : mI k hQ ∈ associatedPrimes (R k) (R k ⧸ traceIdeal (R k) (W k)) := by
  rw [trace_eq]
  exact ass_of_elem (mon k S (x5 3 0 0 0 0)) (mI_colon (by simp [mS]) fun e he => by simp)

lemma height_P : (mI k hP).height ≤ 2 := by
  classical
  let s : Finset (R k) := {mon k S (x5 3 0 0 0 0), mon k S (x5 0 3 0 0 0)}
  have hmin : mI k hP ∈ (Ideal.span (s : Set (R k))).minimalPrimes := by
    refine ⟨⟨pP k, Ideal.span_le.2 fun f hf => ?_⟩, fun q ⟨hq, hsq⟩ hqp f hf => ?_⟩
    · have : f = mon k S (x5 3 0 0 0 0) ∨ f = mon k S (x5 0 3 0 0 0) := by simpa [s] using hf
      rcases this with rfl | rfl <;> exact (mon_mem_mI (by simp [mS])).2 (by simp)
    · have h1 : f * f ∈ mI k (F := {e | e 0 < 3 ∧ e 1 < 3}) (by
          intro a ha b hb h; simp at *; omega) := sq_mem (fun a ha b hb h1 h2 => by simp [mS] at *; omega) hf
      have h2 := mI_le_span (k := k) _ (ι := Fin 2) ![x5 3 0 0 0 0, x5 0 3 0 0 0]
        (fun i => by fin_cases i <;> simp [mS]) (fun e he h => by
          have : 3 ≤ e 0 ∨ 3 ≤ e 1 := by simp at h; omega
          rcases this with h | h
          · exact ⟨0, by simp [le5]; omega, by simp [mS] at *; omega⟩
          · exact ⟨1, by simp [le5]; omega, by simp [mS] at *; omega⟩) h1
      have h3 : f * f ∈ q := (Ideal.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine hsq (Ideal.subset_span ?_)
        fin_cases i <;> simp [s]) : _ ≤ q) h2
      exact (hq.mem_or_mem h3).elim id id
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans ?_
  exact_mod_cast Finset.card_le_two

lemma height_Q : 3 ≤ (mI k hQ).height := by
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (mI_lt (k := k) (hF := hQ1) (hG := hQ0)
    (m := x5 0 0 2 0 0) (fun e _ _ => trivial) (by simp [mS]) trivial (by simp))
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (mI_lt (k := k) (hF := hQ2) (hG := hQ1)
    (m := x5 0 0 0 2 0) (fun e _ _ => by simp at *; omega) (by simp [mS]) (by simp) (by simp))
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime (mI_lt (k := k) (hF := hQ) (hG := hQ2)
    (m := x5 0 0 0 0 2) (fun e _ _ => by simp at *; omega) (by simp [mS]) (by simp) (by simp))
  have hd := (canonical k).1
  obtain ⟨a, ha, -, -⟩ := height_nat hd (mI k hQ0)
  obtain ⟨b, hb, -, -⟩ := height_nat hd (mI k hQ1)
  obtain ⟨c, hc, -, -⟩ := height_nat hd (mI k hQ2)
  obtain ⟨e, he, -, -⟩ := height_nat hd (mI k hQ)
  rw [ha, hb] at h1; rw [hb, hc] at h2; rw [hc, he] at h3
  rw [he]
  have h1 : a + 1 ≤ b := by exact_mod_cast h1
  have h2 : b + 1 ≤ c := by exact_mod_cast h2
  have h3 : c + 1 ≤ e := by exact_mod_cast h3
  exact_mod_cast (by omega : 3 ≤ e)

/-- **Example E5.** A five-dimensional normal Cohen-Macaulay local domain where part (2) of the question
has the answer no and part (1) has the answer yes. -/
theorem main : IsDomain (R k) ∧ IsIntegrallyClosed (R k) ∧ ringKrullDim (R k) = (5 : ℕ) ∧ IsCM (R k) ∧
    IsCanonical (R k) 5 (W k) ∧
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (R k) M),
      Module.Finite (R k) M ∧ traceIdeal (R k) (W k) = annExt (R k) M (R k) (5 + 1)) ∧
    ∃ h : ℕ, codimNG (R k) = h ∧ ∀ (T : Type u) [AddCommGroup T] [Module (R k) T],
      IsTranspose (R k) (W k) T → traceIdeal (R k) (W k) ≠ annExt (R k) T (R k) (h + 1) := by
  obtain ⟨hd, hCM, hW⟩ := canonical k
  refine ⟨inferInstance, inferInstance, hd, hCM, hW, corollaryB1_radical hd hCM hW ?_,
    no2_of hd hCM hW (ass_P k) (ass_Q k) fun h => ?_⟩
  · have : traceIdeal (R k) (W k) = mI k hP ⊓ mI k hQ := by
      rw [trace_eq]
      ext f
      rw [Submodule.mem_inf, mem_mI, mem_mI, mem_mI]
      exact ⟨fun h => ⟨fun e he h' => h e he (Or.inl h'), fun e he h' => h e he (Or.inr h')⟩,
        fun h e he h' => h'.elim (h.1 e he) (h.2 e he)⟩
    rw [this]
    exact (pP k).isRadical.inf (pQ k).isRadical
  · have := (height_Q k).trans (h ▸ height_P k)
    exact absurd this (by decide)

end E5
end TRACE216
