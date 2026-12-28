import UTC.Grp
/-! `N`, `S` as subgroups; `λ` is a character of `N`, fixed by `S`; intertwining. -/
open Matrix
namespace UTC
variable {n : ℕ} {F : Type*} [Field F] {Λ : SetPartition n}

lemma mem_N {g : UT n F} : g ∈ patternSet (F := F) (cN Λ) ↔ Supp (cN Λ) (mat g - 1) :=
  mem_patternSet cN_sub_Phi
lemma mem_S {g : UT n F} : g ∈ patternSet (F := F) (cS Λ) ↔ Supp (cS Λ) (mat g - 1) :=
  mem_patternSet cS_sub_Phi

/-- a labelling, only to be able to quote the lemmas of `Grp.lean` -/
def lab1 (Λ : SetPartition n) (F : Type*) [Field F] : Labelling Λ F := fun _ => 1

/-- The pattern subgroup `N`. -/
def NN (Λ : SetPartition n) (F : Type*) [Field F] : Subgroup (UT n F) where
  carrier := patternSet (cN Λ)
  one_mem' := by rw [mem_N, mat_one, sub_self]; exact Supp.zero
  mul_mem' := by
    intro g h hg hh
    rw [mem_N] at *
    have e : mat (g * h) - 1 = (mat g - 1) * mat h + (mat h - 1) := by
      rw [mat_mul, sub_mul, one_mul]; abel
    rw [e]
    exact (right_mul_mat (lab1 Λ F) hg h).1.add hh
  inv_mem' := by
    intro g hg
    change g⁻¹ ∈ patternSet (F := F) (cN Λ)
    change g ∈ patternSet (F := F) (cN Λ) at hg
    rw [mem_N] at *
    have e : mat g⁻¹ - 1 = (-1 : F) • ((mat g - 1) * mat g⁻¹) := by
      rw [sub_mul, one_mul, mat_mul_inv]; simp
    rw [e]
    exact (right_mul_mat (lab1 Λ F) hg g⁻¹).1.smul _

lemma mem_NN {g : UT n F} : g ∈ NN Λ F ↔ Supp (cN Λ) (mat g - 1) := mem_N

lemma mem_S_iff (a : Labelling Λ F) {g : UT n F} : g ∈ patternSet (F := F) (cS Λ) ↔
    ∀ y, Supp (cN Λ) y → Supp (cN Λ) (mat g * y) ∧ eStar a (mat g * y) = eStar a y := by
  have e : ∀ y, mat g * y = y + (mat g - 1) * y := fun y => by
    rw [sub_mul, one_mul, add_sub_cancel]
  rw [mem_S]
  constructor
  · intro h y hy
    have := left_mul a h hy
    rw [e, eStar_add, this.2, add_zero]
    exact ⟨hy.add this.1, rfl⟩
  · intro h
    by_contra hcon
    obtain ⟨y, h1, h2, h3⟩ := exists_witness a (supp_sub_one g) hcon
    have := (h y h1).2
    rw [e, eStar_add] at this
    exact h3 (by simpa using this)

/-- The pattern subgroup `S`. -/
def SS (Λ : SetPartition n) (F : Type*) [Field F] [Finite F] : Subgroup (UT n F) :=
  let M : Submonoid (UT n F) :=
    { carrier := patternSet (cS Λ)
      one_mem' := by rw [mem_S, mat_one, sub_self]; exact Supp.zero
      mul_mem' := by
        intro g h hg hh
        rw [mem_S_iff (lab1 Λ F)] at *
        intro y hy
        rw [mat_mul, mul_assoc]
        have h1 := hh y hy
        have h2 := hg _ h1.1
        exact ⟨h2.1, h2.2.trans h1.2⟩ }
  { M with
    inv_mem' := by
      intro g hg
      have h1 : g⁻¹ = g ^ (orderOf g - 1) :=
        inv_eq_of_mul_eq_one_left (by
          rw [pow_sub_one_mul (orderOf_pos g).ne', pow_orderOf_eq_one])
      rw [h1]
      exact M.pow_mem hg _ }

variable [Finite F]

lemma mem_SS_pattern {g : UT n F} : g ∈ SS Λ F ↔ g ∈ patternSet (F := F) (cS Λ) := Iff.rfl
lemma mem_SS {g : UT n F} : g ∈ SS Λ F ↔ Supp (cS Λ) (mat g - 1) := mem_S

lemma NN_le_SS : NN Λ F ≤ SS Λ F := fun _ h => mem_SS.2 ((mem_NN.1 h).mono cN_sub_cS)

variable (ψ : AddChar F ℂ) (a : Labelling Λ F)

omit [Finite F] in
lemma lam_one : lam ψ a 1 = 1 := by
  rw [lam, mat_one, sub_self, eStar_zero, AddChar.map_zero_eq_one]

omit [Finite F] in
lemma lam_mul {g : UT n F} (hg : g ∈ NN Λ F) (h : UT n F) :
    lam ψ a (g * h) = lam ψ a g * lam ψ a h := by
  have e : mat (g * h) - 1 = (mat g - 1) * mat h + (mat h - 1) := by
    rw [mat_mul, sub_mul, one_mul]; abel
  rw [lam, e, eStar_add, (right_mul_mat a (mem_NN.1 hg) h).2, AddChar.map_add_eq_mul]; rfl

omit [Finite F] in
lemma lam_inv_mul {g : UT n F} (hg : g ∈ NN Λ F) : lam ψ a g⁻¹ * lam ψ a g = 1 := by
  rw [← lam_mul ψ a (inv_mem hg), inv_mul_cancel, lam_one]

omit [Finite F] in
lemma lam_ne_zero {g : UT n F} (hg : g ∈ NN Λ F) : lam ψ a g ≠ 0 :=
  right_ne_zero_of_mul_eq_one (lam_inv_mul ψ a hg)

lemma lam_star {g : UT n F} (hg : g ∈ NN Λ F) : star (lam ψ a g) = lam ψ a g⁻¹ := by
  have h1 : star (lam ψ a g) * lam ψ a g = 1 := by
    have : Fintype F := Fintype.ofFinite F
    unfold lam
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ (lam_ne_zero ψ a hg) (h1.trans (lam_inv_mul ψ a hg).symm)

lemma lam_conj {g x : UT n F} (hg : g ∈ SS Λ F) (hx : x ∈ NN Λ F) :
    g⁻¹ * x * g ∈ NN Λ F ∧ lam ψ a (g⁻¹ * x * g) = lam ψ a x := by
  have e : mat (g⁻¹ * x * g) - 1 = mat g⁻¹ * (mat x - 1) * mat g := by
    rw [mat_mul, mat_mul, mul_sub, sub_mul, mul_one, mat_inv_mul]
  have h1 := (mem_S_iff a).1 (mem_SS_pattern.1 (inv_mem hg)) _ (mem_NN.1 hx)
  have h2 := right_mul_mat a h1.1 g
  rw [mem_NN, lam, e, h2.2, h1.2]
  exact ⟨h2.1, rfl⟩

/-- If `u ∉ S` then `u` does not intertwine `λ`. -/
lemma exists_conj_ne (hψ : ψ ≠ 1) {u : UT n F} (hu : u ∉ SS Λ F) :
    ∃ x ∈ NN Λ F, u⁻¹ * x * u ∈ NN Λ F ∧ lam ψ a (u⁻¹ * x * u) ≠ lam ψ a x := by
  have hu' : ¬ Supp (cS Λ) (mat u⁻¹ - 1) := fun h => hu (by
    have := inv_mem (mem_SS.2 h); rwa [inv_inv] at this)
  obtain ⟨y, h1, h2, h3⟩ := exists_witness a (supp_sub_one u⁻¹) hu'
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  set c := eStar a ((mat u⁻¹ - 1) * y) with hc
  have hy' : Supp (cN Λ) ((t / c) • y) := h1.smul _
  have hx := mat_el (hy'.mono cN_sub_Phi)
  have hxN : el ((t / c) • y) ∈ NN Λ F := by
    rw [mem_NN, hx, add_sub_cancel_left]; exact hy'
  have hz : Supp (cN Λ) (mat u⁻¹ * y) := by
    have := h1.add h2
    rwa [sub_mul, one_mul, add_sub_cancel] at this
  have hez : eStar a (mat u⁻¹ * y) = eStar a y + c := by
    rw [hc, ← eStar_add, sub_mul, one_mul, add_sub_cancel]
  have h4 := right_mul_mat a (hz.smul (t / c)) u
  have e : mat (u⁻¹ * el ((t / c) • y) * u) - 1 = (t / c) • (mat u⁻¹ * y) * mat u := by
    rw [mat_mul, mat_mul, hx, mul_add, add_mul, mul_one, mat_inv_mul, add_sub_cancel_left,
      mul_smul_comm]
  refine ⟨_, hxN, by rw [mem_NN, e]; exact h4.1, ?_⟩
  rw [lam, lam, e, h4.2, hx, add_sub_cancel_left, eStar_smul, eStar_smul, hez, mul_add,
    div_mul_cancel₀ _ h3, AddChar.map_add_eq_mul]
  intro h
  refine ht (mul_left_cancel₀ (a := ψ (t / c * eStar a y)) ?_ (by rw [h, mul_one]))
  intro h0
  have := AddChar.map_add_eq_mul ψ (t / c * eStar a y) (-(t / c * eStar a y))
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
  exact one_ne_zero this

/-- Commutation in `S` modulo `N`. -/
lemma commute_mod {g h : UT n F} (hg : g ∈ SS Λ F) (hh : h ∈ SS Λ F) {z : Mat n F}
    (hz : Supp (cN Λ) z) (e : mat g * mat h = mat h * mat g + z) :
    ∃ x ∈ NN Λ F, g * h = h * g * x ∧ lam ψ a x = ψ (eStar a z) := by
  have h1 := (mem_S_iff a).1 (mem_SS_pattern.1 (inv_mem (mul_mem hh hg))) _ hz
  have e2 : mat ((h * g)⁻¹ * (g * h)) - 1 = mat (h * g)⁻¹ * z := by
    rw [mat_mul, mat_mul g h, e, ← mat_mul h g, mul_add, mat_inv_mul, add_sub_cancel_left]
  refine ⟨(h * g)⁻¹ * (g * h), ?_, by rw [mul_inv_cancel_left], ?_⟩
  · rw [mem_NN, e2]; exact h1.1
  · rw [lam, e2, h1.2]

section Index
variable {F : Type*} [Field F] [Fintype F]

lemma card_NN : Nat.card (NN Λ F) = Fintype.card F ^ (cN Λ).card :=
  card_pattern (F := F) cN_sub_Phi
lemma card_SS : Nat.card (SS Λ F) = Fintype.card F ^ (cS Λ).card :=
  card_pattern (F := F) cS_sub_Phi

/-- `[UT_n(q) : S] = q^{d(Λ) - |Cr(Λ)|}` -/
lemma index_SS : Nat.card (UT n F ⧸ SS Λ F) * Fintype.card F ^ (Cr Λ).card =
    Fintype.card F ^ d Λ := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (SS Λ F)
  rw [card_UT, card_SS, card_Phi (Λ := Λ), card_cS, pow_add, pow_add] at h
  have hq : 0 < Fintype.card F ^ (cN Λ).card := pow_pos Fintype.card_pos _
  apply Nat.eq_of_mul_eq_mul_left hq
  rw [h]; ring

end Index
end UTC
