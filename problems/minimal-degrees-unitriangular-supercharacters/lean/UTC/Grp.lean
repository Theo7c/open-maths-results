import UTC.Comb
/-! The pattern subgroups `N ⊆ S` of `UT_n(q)`, the character `λ`, and when `u` intertwines `λ`. -/
open Matrix
namespace UTC
variable {n : ℕ} {F : Type*} [Field F] {Λ : SetPartition n}

abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F

/-- `x` vanishes off the positions `C`. -/
def Supp (C : Finset (Fin n × Fin n)) (x : Mat n F) : Prop := ∀ i j, (i, j) ∉ C → x i j = 0

lemma Supp.add {C} {x y : Mat n F} (hx : Supp C x) (hy : Supp C y) : Supp C (x + y) :=
  fun i j h => by rw [Matrix.add_apply, hx i j h, hy i j h, add_zero]
lemma Supp.sub {C} {x y : Mat n F} (hx : Supp C x) (hy : Supp C y) : Supp C (x - y) :=
  fun i j h => by rw [Matrix.sub_apply, hx i j h, hy i j h, sub_zero]
lemma Supp.smul {C} {x : Mat n F} (c : F) (hx : Supp C x) : Supp C (c • x) :=
  fun i j h => by rw [Matrix.smul_apply, hx i j h, smul_zero]
lemma Supp.zero {C} : Supp C (0 : Mat n F) := fun _ _ _ => rfl

lemma mem_Phi {i j : Fin n} : (i, j) ∈ Phi n ↔ i < j := by simp [Phi]

lemma cN_sub_Phi : cN Λ ⊆ Phi n := fun ⟨_, _⟩ h => mem_Phi.2 (mem_cN.1 h).1
lemma cS_sub_Phi : cS Λ ⊆ Phi n := fun ⟨_, _⟩ h => mem_Phi.2 (cS_lt h)
lemma cN_sub_cS : cN Λ ⊆ cS Λ := Finset.subset_union_left

lemma Supp.mono {C D} (h : C ⊆ D) {x : Mat n F} (hx : Supp C x) : Supp D x :=
  fun i j hij => hx i j fun h' => hij (h h')

/-! ### matrices of group elements -/

lemma mat_mul (g h : UT n F) : mat (g * h) = mat g * mat h := rfl
lemma mat_one : mat (1 : UT n F) = 1 := rfl
lemma mat_injective : Function.Injective (mat : UT n F → Mat n F) := fun _ _ h =>
  Subtype.ext (Units.ext h)
lemma mat_inv_mul (g : UT n F) : mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]
lemma mat_mul_inv (g : UT n F) : mat g * mat g⁻¹ = 1 := by
  rw [← mat_mul, mul_inv_cancel, mat_one]

lemma supp_sub_one (g : UT n F) : Supp (Phi n) (mat g - 1) := by
  intro i j h
  rw [mem_Phi, not_lt] at h
  rcases h.eq_or_lt with rfl | h
  · simp [show mat g j j = 1 from g.2.1 j]
  · simp [show mat g i j = 0 from g.2.2 i j h, Matrix.one_apply, h.ne']

lemma exists_mat (x : Mat n F) (hx : Supp (Phi n) x) : ∃ g : UT n F, mat g = 1 + x := by
  have hd : ∀ i, x i i = 0 := fun i => hx i i (by simp [mem_Phi])
  have hl : ∀ i j, j < i → x i j = 0 := fun i j h => hx i j (by simp [mem_Phi, h.le])
  have ht : (1 + x).BlockTriangular id := fun i j h => by
    have h' : j < i := h
    simp [hl i j h', Matrix.one_apply, h'.ne']
  have hdet : (1 + x).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, fun i => ?_, fun i j h => ?_⟩, rfl⟩
  · change (1 + x) i i = 1
    simp [hd]
  · exact ht h

/-- `1 + x` as a group element (junk if `x` is not strictly upper triangular) -/
noncomputable def el (x : Mat n F) : UT n F :=
  open Classical in if h : Supp (Phi n) x then (exists_mat x h).choose else 1

lemma mat_el {x : Mat n F} (h : Supp (Phi n) x) : mat (el x) = 1 + x := by
  rw [el, dif_pos h]; exact (exists_mat x h).choose_spec

lemma mem_patternSet {C} (hC : C ⊆ Phi n) {g : UT n F} :
    g ∈ patternSet (F := F) C ↔ Supp C (mat g - 1) := by
  constructor
  · intro h i j hij
    by_cases hlt : i < j
    · simp [h i j hlt hij, Matrix.one_apply, hlt.ne]
    · exact supp_sub_one g i j (by rwa [mem_Phi])
  · intro h i j hlt hij
    have := h i j hij
    simpa [Matrix.one_apply, hlt.ne] using this

/-- the matrix with entries `f` on `C` and `0` elsewhere -/
def ofC (C : Finset (Fin n × Fin n)) (f : C → F) : Mat n F :=
  Matrix.of fun i j => if h : (i, j) ∈ C then f ⟨(i, j), h⟩ else 0

lemma ofC_mem {C : Finset (Fin n × Fin n)} (f : C → F) {i j : Fin n} (h : (i, j) ∈ C) :
    ofC C f i j = f ⟨(i, j), h⟩ := dite_eq_left h

lemma ofC_supp {C : Finset (Fin n × Fin n)} (f : C → F) : Supp C (ofC C f) :=
  fun _ _ h => dite_eq_right h

lemma card_pattern [Fintype F] {C} (hC : C ⊆ Phi n) :
    Nat.card (patternSet (F := F) C) = Fintype.card F ^ C.card := by
  classical
  have e : patternSet (F := F) C ≃ (C → F) :=
    { toFun := fun g p => mat g.1 p.1.1 p.1.2
      invFun := fun f => ⟨el (ofC C f), by
          rw [mem_patternSet hC, mat_el ((ofC_supp f).mono hC), add_sub_cancel_left]
          exact ofC_supp f⟩
      left_inv := by
        rintro ⟨g, hg⟩
        rw [mem_patternSet hC] at hg
        have hx : ofC C (fun p => mat g p.1.1 p.1.2) = mat g - 1 := by
          ext i j
          by_cases h : (i, j) ∈ C
          · have : i < j := mem_Phi.1 (hC h)
            rw [ofC_mem _ h]
            simp [this.ne]
          · rw [ofC_supp _ i j h, hg i j h]
        apply Subtype.ext
        apply mat_injective
        change mat (el (ofC C (fun p => mat g p.1.1 p.1.2))) = _
        rw [hx, mat_el (hg.mono hC), add_sub_cancel]
      right_inv := by
        intro f
        funext ⟨⟨i, j⟩, hp⟩
        change mat (el (ofC C f)) i j = _
        have : i < j := mem_Phi.1 (hC hp)
        rw [mat_el ((ofC_supp f).mono hC), Matrix.add_apply, ofC_mem _ hp]
        simp [this.ne] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]

lemma card_UT [Fintype F] : Nat.card (UT n F) = Fintype.card F ^ (Phi n).card := by
  rw [← card_pattern (F := F) subset_rfl]
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun g => ?_)).symm
  exact (mem_patternSet subset_rfl).2 (supp_sub_one g)

/-! ### the functional `e*` -/
variable (a : Labelling Λ F)

lemma eStar_add (x y : Mat n F) : eStar a (x + y) = eStar a x + eStar a y := by
  simp [eStar, mul_add, Finset.sum_add_distrib]
lemma eStar_sub (x y : Mat n F) : eStar a (x - y) = eStar a x - eStar a y := by
  simp [eStar, mul_sub, Finset.sum_sub_distrib]
lemma eStar_smul (c : F) (x : Mat n F) : eStar a (c • x) = c * eStar a x := by
  simp [eStar, Finset.mul_sum, mul_left_comm]
lemma eStar_eq_zero {x : Mat n F} (h : ∀ i j, IsArc Λ i j → x i j = 0) : eStar a x = 0 :=
  Finset.sum_eq_zero fun p _ => by rw [h _ _ p.2, mul_zero]
lemma eStar_zero : eStar a (0 : Mat n F) = 0 := eStar_eq_zero a fun _ _ _ => rfl
lemma eStar_eq_single {x : Mat n F} {i j : Fin n} (hij : IsArc Λ i j)
    (h : ∀ r s, IsArc Λ r s → (r, s) ≠ (i, j) → x r s = 0) :
    eStar a x = a ⟨(i, j), hij⟩ * x i j := by
  unfold eStar
  rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
  · rintro ⟨⟨r, s⟩, hp⟩ - hne
    rw [h r s hp (fun h => hne (Subtype.ext h)), mul_zero]
  · simp

/-- `𝔫` is a right ideal and `e*(𝔫 · 𝔲𝔱) = 0`. -/
lemma right_mul {y b : Mat n F} (hy : Supp (cN Λ) y) (hb : Supp (Phi n) b) :
    Supp (cN Λ) (y * b) ∧ eStar a (y * b) = 0 := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkj : k < j
    · rw [hy i k, zero_mul]
      intro hik
      rw [mem_cN] at hik hij
      exact hij ⟨hik.1.trans hkj, fun l hl => (hik.2 l hl).trans hkj.le⟩
    · rw [hb k j (by rwa [mem_Phi]), mul_zero]
  · refine eStar_eq_zero a fun i j hij => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkj : k < j
    · rw [hy i k, zero_mul]
      exact fun hik => absurd ((mem_cN.1 hik).2 j hij) (not_le.2 hkj)
    · rw [hb k j (by rwa [mem_Phi]), mul_zero]

lemma right_mul_mat {y : Mat n F} (hy : Supp (cN Λ) y) (g : UT n F) :
    Supp (cN Λ) (y * mat g) ∧ eStar a (y * mat g) = eStar a y := by
  have h := right_mul a hy (supp_sub_one g)
  have e : y * mat g = y + y * (mat g - 1) := by rw [mul_sub, mul_one, add_sub_cancel]
  rw [e, eStar_add, h.2, add_zero]
  exact ⟨hy.add h.1, rfl⟩

/-- Lemma 1 of the paper: `𝔰 · 𝔫 ⊆ 𝔫` and `e*(𝔰 · 𝔫) = 0`. -/
lemma left_mul {h y : Mat n F} (hh : Supp (cS Λ) h) (hy : Supp (cN Λ) y) :
    Supp (cN Λ) (h * y) ∧ eStar a (h * y) = 0 := by
  have key : ∀ i j k l, (i, j) ∈ cS Λ → (j, k) ∈ cN Λ → IsArc Λ i l → k ≤ l → False := by
    intro i j k l h1 h2 h3 h4
    have hjk := (mem_cN.1 h2).1
    rcases Finset.mem_union.1 h1 with h | h
    · exact absurd ((mem_cN.1 h).2 l h3) (not_le.2 (hjk.trans_le h4))
    · obtain ⟨k', l', h5, h6, -, -, h7⟩ := mem_Cr.1 h
      obtain rfl := h5.right_unique h3
      exact absurd ((mem_cN.1 h2).2 l' h6) (not_le.2 (h4.trans_lt h7))
  constructor
  · intro i k hik
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : (i, j) ∈ cS Λ
    · by_cases h2 : (j, k) ∈ cN Λ
      · exfalso
        rw [mem_cN] at hik
        push Not at hik
        obtain ⟨l, h3, h4⟩ := hik ((cS_lt h1).trans (mem_cN.1 h2).1)
        exact key i j k l h1 h2 h3 h4.le
      · rw [hy j k h2, mul_zero]
    · rw [hh i j h1, zero_mul]
  · refine eStar_eq_zero a fun i k hik => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : (i, j) ∈ cS Λ
    · by_cases h2 : (j, k) ∈ cN Λ
      · exact (key i j k k h1 h2 hik le_rfl).elim
      · rw [hy j k h2, mul_zero]
    · rw [hh i j h1, zero_mul]

/-- Converse of Lemma 1: if `h` is not in `𝔰`, some `y ∈ 𝔫` has `h y ∈ 𝔫` and `e*(h y) ≠ 0`. -/
lemma exists_witness {h : Mat n F} (hh : Supp (Phi n) h) (hS : ¬ Supp (cS Λ) h) :
    ∃ y, Supp (cN Λ) y ∧ Supp (cN Λ) (h * y) ∧ eStar a (h * y) ≠ 0 := by
  classical
  unfold Supp at hS
  push Not at hS
  obtain ⟨i₀, k, h1, h2⟩ := hS
  have arc_of : ∀ i, (i, k) ∉ cS Λ → h i k ≠ 0 → ∃ j, IsArc Λ i j ∧ k < j := by
    intro i hi hne
    have hik : i < k := by
      by_contra hcon; exact hne (hh i k (by rwa [mem_Phi]))
    have : (i, k) ∉ cN Λ := fun h => hi (cN_sub_cS h)
    rw [mem_cN] at this
    push Not at this
    exact this hik
  let J := Finset.univ.filter fun j : Fin n =>
    ∃ i, (i, k) ∉ cS Λ ∧ h i k ≠ 0 ∧ IsArc Λ i j ∧ k < j
  have hJ : J.Nonempty := by
    obtain ⟨j, h3, h4⟩ := arc_of i₀ h1 h2
    exact ⟨j, by simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i₀, h1, h2, h3, h4⟩⟩
  obtain ⟨j, hj, hmax⟩ := J.exists_max_image id hJ
  simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, id] at hj hmax
  obtain ⟨i, hi, hne, hij, hkj⟩ := hj
  have hik : i < k := by
    by_contra hcon; exact hne (hh i k (by rwa [mem_Phi]))
  have hkjN : (k, j) ∈ cN Λ := by
    refine mem_cN.2 ⟨hkj, fun l hl => ?_⟩
    by_contra hcon
    exact hi (Finset.mem_union_right _ (mem_Cr.2 ⟨j, l, hij, hl, hik, hkj, not_le.1 hcon⟩))
  have hent : ∀ r s, (h * Matrix.single k j (1 : F)) r s = if s = j then h r k else 0 := by
    intro r s
    by_cases hs : s = j
    · subst hs; simp
    · rw [if_neg hs, Matrix.mul_single_apply_of_ne _ _ _ _ _ hs]
  refine ⟨Matrix.single k j 1, ?_, ?_, ?_⟩
  · intro r s hrs
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩; exact hrs hkjN
  · intro r s hrs
    rw [hent]
    split_ifs with hs
    · subst hs
      by_contra hne'
      have hrk : r < k := by
        by_contra hcon; exact hne' (hh r k (by rwa [mem_Phi]))
      rw [mem_cN] at hrs
      push Not at hrs
      obtain ⟨l, hl, hl'⟩ := hrs (hrk.trans hkj)
      refine absurd (hmax l ⟨r, ?_, hne', hl, hkj.trans hl'⟩) (not_le.2 hl')
      intro hmem
      rcases Finset.mem_union.1 hmem with h5 | h5
      · exact absurd ((mem_cN.1 h5).2 l hl) (not_le.2 (hkj.trans hl'))
      · obtain ⟨k2, l2, h6, h7, -, -, h8⟩ := mem_Cr.1 h5
        obtain rfl := h6.right_unique hl
        exact absurd ((mem_cN.1 hkjN).2 l2 h7) (not_le.2 (hl'.trans h8))
    · rfl
  · rw [eStar_eq_single a hij]
    · rw [hent, if_pos rfl]
      exact mul_ne_zero (Units.ne_zero _) hne
    · intro r s hrs hne'
      rw [hent]
      split_ifs with hs
      · subst hs
        exact absurd (by rw [hrs.left_unique hij]) hne'
      · rfl

end UTC
