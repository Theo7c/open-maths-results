import BLOCK.Basic
/-! (B) and (B0) are equivalent, by algebra alone. -/
namespace BLOCK
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem B0_of_B (A : Matrix ι ι ℝ) (hB : PropertyB A) : B0 A := by
  have hd : ∀ γ, pminor A γ ≠ 0 → ∀ i, ppt A γ i i ≠ 0 := by
    intro γ hγ i
    obtain ⟨l, c, h1, -, h3⟩ := hB γ hγ
    cases hc : c i with
    | none => exact (h3 i hc).ne'
    | some k => exact ((h1 k).1 i (by simp [hc]) i (by simp [hc])).ne
  have hn : Nondegenerate A := by
    intro γ
    induction γ using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h := pminor_ppt A s {a} ih
      have e : symmDiff {a} s = insert a s := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · tauto
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, ha⟩
          · exact Or.inr ⟨hx, by rintro rfl; exact ha hx⟩
      rw [e, pminor_singleton] at h
      rw [← h]; exact mul_ne_zero (hd s ih a) ih
  refine ⟨hn, fun γ i j hi hj => ?_⟩
  obtain ⟨l, c, h1, h2, h3⟩ := hB γ (hn γ)
  cases hci : c i with
  | none => exact absurd (h3 i hci) (not_lt.2 hi.le)
  | some k =>
    cases hcj : c j with
    | none => exact absurd (h3 j hcj) (not_lt.2 hj.le)
    | some k' =>
      by_cases hk : k = k'
      · subst hk; exact ((h1 k).1 i (by simp [hci]) j (by simp [hcj])).le
      · exact (h2 i j k k' hci hcj hk).le

lemma ppt_sum (M : Matrix ι ι ℝ) (T : Finset ι) (h : pminor M T ≠ 0) {a b : ι} (ha : a ∈ T)
    (hb : b ∈ T) : ∑ c ∈ T, ppt M T a c * M c b = if a = b then 1 else 0 := by
  have h1 := congrFun (congrFun (ppt_mul_Dr M T h) a) b
  rw [Matrix.mul_apply] at h1
  have h2 : Dr Tᶜ M a b = if a = b then 1 else 0 := by simp [Dr, ha, Matrix.one_apply]
  rw [h2] at h1
  rw [← h1]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun c hc => by simp [Dr, hc]
  · intro c _ hc
    have : c ≠ b := by rintro rfl; exact hc hb
    simp [Dr, hc, this]

lemma ppt_diag_mul (M : Matrix ι ι ℝ) (T : Finset ι) (h : pminor M T ≠ 0) {a : ι} (ha : a ∈ T) :
    ppt M T a a * pminor M T = pminor M (T.erase a) := by
  have := pminor_ppt M T {a} h
  rw [pminor_singleton] at this
  rw [this]; congr 1
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨rfl, h⟩ | h)
    · exact absurd ha h
    · exact ⟨h.2, h.1⟩
  · intro h; exact Or.inr ⟨h.2, h.1⟩

/-- An entrywise negative principal submatrix has all principal minors negative. -/
lemma clique {M : Matrix ι ι ℝ} (hM : B0 M) : ∀ (n : ℕ) (T : Finset ι), T.card = n → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ T, M a b < 0) → pminor M T < 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT h
  obtain ⟨a, ha⟩ := hT
  rcases (T.erase a).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · have : T = {a} := by rw [← Finset.insert_erase ha, he]; rfl
    rw [this, pminor_singleton]; exact h a ha a ha
  · rcases lt_or_gt_of_ne (hM.1 T) with h1 | h1
    · exact h1
    exfalso
    have hba := Finset.ne_of_mem_erase hb
    have hb := Finset.mem_of_mem_erase hb
    have hdiag : ∀ c ∈ T, ppt M T c c < 0 := by
      intro c hc
      have h2 : pminor M (T.erase c) < 0 := by
        refine ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hc) _ rfl ?_ ?_
        · by_cases hca : c = a
          · exact ⟨b, Finset.mem_erase.2 ⟨by rw [hca]; exact hba, hb⟩⟩
          · exact ⟨a, Finset.mem_erase.2 ⟨Ne.symm hca, ha⟩⟩
        · intro x hx y hy
          exact h x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      rw [← ppt_diag_mul M T (hM.1 T) hc] at h2
      by_contra hcon
      push Not at hcon
      linarith [mul_nonneg hcon h1.le]
    have hs := ppt_sum M T (hM.1 T) ha hb
    rw [if_neg (Ne.symm hba)] at hs
    have hnn : ∀ c ∈ T, 0 ≤ ppt M T a c * M c b := fun c hc =>
      mul_nonneg_of_nonpos_of_nonpos (hM.2 T a c (hdiag a ha) (hdiag c hc)) (h c hc b hb).le
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs a ha
    exact (mul_pos_of_neg_of_neg (hdiag a ha) (h a ha b hb)).ne' this

lemma zero_symm {M : Matrix ι ι ℝ} (hM : B0 M) {i j : ι} (hi : M i i < 0) (hj : M j j < 0)
    (h : M i j = 0) : M j i = 0 := by
  have hij : i ≠ j := by rintro rfl; linarith
  have hP := ppt_single M i hi.ne
  have p1 : ppt M {i} i i < 0 := by rw [hP]; simpa [piv] using hi
  have p2 : ppt M {i} j j < 0 := by rw [hP]; simpa [piv, hij.symm, h] using hj
  have p3 := (hM.ppt {i}).nonpos p2 p1
  rw [hP] at p3
  simp only [piv, hij.symm, ite_false, ite_true] at p3
  have p4 := hM.nonpos hj hi
  by_contra hne
  have := div_pos_of_neg_of_neg (lt_of_le_of_ne p4 hne) hi
  linarith

/-- The arithmetic behind `zero_trans`. -/
lemma arith {a b c d e g h x y z w D m1 m2 : ℝ} (ha : a < 0) (_hd : d < 0) (hg : g < 0)
    (hb : b < 0) (he : e < 0) (hc : c < 0) (hh : h < 0) (d2 : d * g - e * h < 0) (hD : D ≠ 0)
    (hm1 : m1 < 0) (hm2 : m2 < 0)
    (q1 : x * b + (y * d + z * h) = 0) (q2 : x * 0 + (y * e + z * g) = 0)
    (q3 : x * a + (y * c + z * 0) = 1) (di : x * D = m2) (dk : w * D = m1)
    (B : x < 0 → w < 0 → z ≤ 0) : False := by
  have q4 : y * (d * g - e * h) = -(x * (b * g)) := by linear_combination g * q1 - h * q2
  have b5 := mul_pos_of_neg_of_neg hb hg
  rcases lt_or_gt_of_ne hD with hm | hm
  · have hx : 0 < x := by
      by_contra hc
      push Not at hc
      linarith [mul_nonneg_of_nonpos_of_nonpos hc hm.le]
    have hy : 0 < y := by
      by_contra hc
      push Not at hc
      linarith [mul_nonneg_of_nonpos_of_nonpos hc d2.le, mul_pos hx b5]
    linarith [mul_neg_of_pos_of_neg hx ha, mul_neg_of_pos_of_neg hy hc]
  · have hx : x < 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_nonneg hc hm.le]
    have hw : w < 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_nonneg hc hm.le]
    have hz := B hx hw
    have hy : y < 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_nonpos_of_nonneg_of_nonpos hc d2.le, mul_neg_of_neg_of_pos hx b5]
    linarith [mul_pos_of_neg_of_neg hy he, mul_nonneg_of_nonpos_of_nonpos hz hg.le]

lemma zero_trans {M : Matrix ι ι ℝ} (hM : B0 M) {i j k : ι} (hi : M i i < 0) (hj : M j j < 0)
    (hk : M k k < 0) (h1 : M i j ≠ 0) (h2 : M j k ≠ 0) : M i k ≠ 0 := by
  intro h3
  have hki := zero_symm hM hi hk h3
  have hij : i ≠ j := by rintro rfl; exact h2 h3
  have hjk : j ≠ k := by rintro rfl; exact h1 h3
  have hik : i ≠ k := by rintro rfl; linarith
  have b1 := lt_of_le_of_ne (hM.nonpos hi hj) h1
  have b2 := lt_of_le_of_ne (hM.nonpos hj hk) h2
  have b3 := lt_of_le_of_ne (hM.nonpos hj hi) fun h => h1 (zero_symm hM hj hi h)
  have b4 := lt_of_le_of_ne (hM.nonpos hk hj) fun h => h2 (zero_symm hM hk hj h)
  have mjk : pminor M {j, k} < 0 := clique hM _ _ rfl ⟨j, by simp⟩ (by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption)
  have mij : pminor M {i, j} < 0 := clique hM _ _ rfl ⟨j, by simp⟩ (by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption)
  have d2 : M j j * M k k - M j k * M k j < 0 := by
    have := ppt_diag_mul M {j, k} (hM.1 _) (a := j) (by simp)
    have e := pminor_ppt M {j} {k} (hM.1 _)
    rw [pminor_singleton, pminor_singleton, ppt_single M j hj.ne] at e
    simp only [piv, hjk.symm, ite_false] at e
    have e2 : symmDiff ({k} : Finset ι) {j} = {j, k} := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact Or.inr ⟨rfl, hjk⟩
        · exact Or.inl ⟨rfl, hjk.symm⟩
    rw [e2] at e
    have hj' := hj.ne
    field_simp at e
    linarith
  set T : Finset ι := {i, j, k} with hT
  have hne := hM.1 T
  have hiT : i ∈ T := by simp [hT]
  have hjT : j ∈ T := by simp [hT]
  have hkT : k ∈ T := by simp [hT]
  have d_i := ppt_diag_mul M T hne hiT
  have d_k := ppt_diag_mul M T hne hkT
  have e1 : T.erase i = {j, k} := by
    ext x; simp only [hT, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hij.symm, by tauto⟩
      · exact ⟨hik.symm, by tauto⟩
  have e2 : T.erase k = {i, j} := by
    ext x; simp only [hT, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hik, by tauto⟩
      · exact ⟨hjk, by tauto⟩
  rw [e1] at d_i
  rw [e2] at d_k
  have ex : ∀ g : ι → ℝ, ∑ c ∈ T, g c = g i + (g j + g k) := by
    intro g
    rw [hT, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton]
  have q1 := ppt_sum M T hne hiT hjT
  have q2 := ppt_sum M T hne hiT hkT
  have q3 := ppt_sum M T hne hiT hiT
  rw [ex] at q1 q2 q3
  rw [if_neg hij] at q1
  rw [if_neg hik, h3] at q2
  rw [if_pos rfl, hki] at q3
  exact arith hi hj hk b1 b2 b3 b4 d2 hne mij mjk q1 q2 q3 d_i d_k (hM.2 T i k)

theorem B_of_B0 (A : Matrix ι ι ℝ) (hA : B0 A) : PropertyB A := by
  intro γ _
  set M := ppt A γ
  have hM : B0 M := hA.ppt γ
  let s : Setoid {i // M i i < 0} :=
    { r := fun a b => M a b ≠ 0
      iseqv := ⟨fun a => a.2.ne, fun {a b} h h' => h (zero_symm hM b.2 a.2 h'),
        fun {a b c} h h' => zero_trans hM a.2 b.2 c.2 h h'⟩ }
  let e := Finite.equivFin (Quotient s)
  have some_iff : ∀ i k, (if h : M i i < 0 then some (e ⟦⟨i, h⟩⟧) else none) = some k →
      ∃ h : M i i < 0, e ⟦⟨i, h⟩⟧ = k := by
    intro i k h
    by_cases hi : M i i < 0
    · simp only [hi, dite_true, Option.some.injEq] at h; exact ⟨hi, h⟩
    · simp [hi] at h
  refine ⟨_, fun i => if h : M i i < 0 then some (e ⟦⟨i, h⟩⟧) else none, ?_, ?_, ?_⟩
  · intro k
    have ent : ∀ i ∈ Finset.univ.filter (fun i => (if h : M i i < 0 then some (e ⟦⟨i, h⟩⟧) else none) = some k),
        ∀ j ∈ Finset.univ.filter (fun i => (if h : M i i < 0 then some (e ⟦⟨i, h⟩⟧) else none) = some k), M i j < 0 := by
      intro i hi j hj
      obtain ⟨hi, hi'⟩ := some_iff i k (Finset.mem_filter.1 hi).2
      obtain ⟨hj, hj'⟩ := some_iff j k (Finset.mem_filter.1 hj).2
      have := Quotient.exact (e.injective (hi'.trans hj'.symm))
      exact lt_of_le_of_ne (hM.nonpos hi hj) this
    exact ⟨ent, fun T hT hne => clique hM _ T rfl hne fun a ha b hb => ent a (hT ha) b (hT hb)⟩
  · intro i j k k' hi hj hk
    obtain ⟨hi, hi'⟩ := some_iff i k hi
    obtain ⟨hj, hj'⟩ := some_iff j k' hj
    by_contra hne
    apply hk
    rw [← hi', ← hj']
    exact congrArg e (Quotient.sound hne)
  · intro i hi
    by_cases h : M i i < 0
    · simp [h] at hi
    · exact lt_of_le_of_ne (not_lt.1 h) (hM.1.diag i).symm

theorem bImpliesB0 : BImpliesB0 := fun _ A h => B0_of_B A h
#print axioms bImpliesB0
end BLOCK
