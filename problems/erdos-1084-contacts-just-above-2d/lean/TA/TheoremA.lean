/- Theorem A of contact-theorem.md (SHA-256 a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218).
It determines f_d(2d+j) for 4 ≤ j and d ≥ 4096 (j+2)^2. Erdos problem 1084 in general stays open. -/
import TA.Construct

set_option autoImplicit false

open Finset ContactSection4 ContactSection5

namespace TA

/-- Number of contacts: unordered pairs of distinct indices at distance one. -/
noncomputable def contacts {P : Type*} {d : ℕ} (X : P → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (SimpleGraph.fromRel fun x y => ‖X x - X y‖ = 1).edgeSet.ncard

/-- `f_d(n)`: the largest number of contacts among `n` points at mutual distances at least one. -/
noncomputable def maxContacts (d n : ℕ) : ℕ :=
  sSup {c | ∃ X : Fin n → EuclideanSpace ℝ (Fin d),
    (∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) ∧ contacts X = c}

/-- The point `±e_k/√2`. -/
noncomputable def pt {d : ℕ} (v : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single v.1 (sg v.2 * (√2)⁻¹)

/-- Congruent to `{±e_k/√2 : k}`. -/
def IsCross {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d), Z = φ '' Set.range pt

/-- The value `U = 2d(d-1) + jd + C(j,2)`. -/
def U (d j : ℕ) : ℕ := 2 * d * (d - 1) + j * d + j.choose 2

section Count

variable {P : Type*} [Fintype P] {d : ℕ}

lemma contacts_add (X : P → EuclideanSpace ℝ (Fin d)) :
    2 * (contacts X + numNoncontacts X) + Fintype.card P = Fintype.card P * Fintype.card P := by
  classical
  unfold contacts numNoncontacts
  rw [mul_add, two_edges, two_edges, ← Finset.sum_add_distrib]
  have h : ∀ p, ∑ q, ind (SimpleGraph.fromRel fun x y => ‖X x - X y‖ = 1) p q +
      ∑ q, ind (graph X) p q + 1 = Fintype.card P := by
    intro p
    rw [← Finset.sum_add_distrib]
    have e : ∀ q, ind (SimpleGraph.fromRel fun x y => ‖X x - X y‖ = 1) p q + ind (graph X) p q +
        (if q = p then 1 else 0) = 1 := by
      intro q
      have a1 : (SimpleGraph.fromRel fun x y => ‖X x - X y‖ = 1).Adj p q ↔
          p ≠ q ∧ ‖X p - X q‖ = 1 := by
        rw [SimpleGraph.fromRel_adj, norm_sub_rev (X q) (X p), or_self]
      have a2 := graph_adj X p q
      by_cases hpq : q = p
      · rw [ind_not fun h => (a1.1 h).1 hpq.symm, ind_not fun h => (a2.1 h).1 hpq.symm, if_pos hpq]
      · by_cases h1 : ‖X p - X q‖ = 1
        · rw [ind_of (a1.2 ⟨Ne.symm hpq, h1⟩), ind_not fun h => (a2.1 h).2 h1, if_neg hpq]
        · rw [ind_not fun h => h1 (a1.1 h).2, ind_of (a2.2 ⟨Ne.symm hpq, h1⟩), if_neg hpq]
    have h1 : ∑ q : P, (if q = p then 1 else 0) = 1 := by simp
    conv_lhs => rw [← h1]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun q _ => e q]
    simp
  have h2 : ∑ p : P, (∑ q, ind (SimpleGraph.fromRel fun x y => ‖X x - X y‖ = 1) p q +
      ∑ q, ind (graph X) p q + 1) = Fintype.card P * Fintype.card P := by
    rw [Finset.sum_congr rfl fun p _ => h p]; simp
  rw [Finset.sum_add_distrib] at h2
  simpa using h2

lemma contacts_eq {j : ℕ} (hd : 1 ≤ d) (X : P → EuclideanSpace ℝ (Fin d))
    (hcard : Fintype.card P = 2 * d + j) :
    contacts X + numNoncontacts X = U d j + (j + 1) * d := by
  have h := contacts_add X
  rw [hcard] at h
  have hc : 2 * j.choose 2 + j = j * j := by
    have h1 := Nat.choose_two_right j
    have h2 := Nat.even_mul_pred_self j
    have h3 := Nat.div_mul_cancel h2.two_dvd
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel] at h1 h3
      nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  unfold U
  simp only [Nat.add_sub_cancel]
  nlinarith

lemma num_comp {Q : Type*} [Fintype Q] (X : P → EuclideanSpace ℝ (Fin d)) (σ : Q ≃ P) :
    numNoncontacts (X ∘ σ) = numNoncontacts X := by
  classical
  have h : 2 * numNoncontacts (X ∘ σ) = 2 * numNoncontacts X := by
    unfold numNoncontacts
    rw [two_edges, two_edges, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h : (graph (X ∘ σ)).Adj p q ↔ (graph X).Adj (σ p) (σ q) := by
      rw [graph_adj, graph_adj, σ.injective.ne_iff]; rfl
    by_cases h1 : (graph X).Adj (σ p) (σ q)
    · rw [ind_of (h.2 h1), ind_of h1]
    · rw [ind_not fun h2 => h1 (h.1 h2), ind_not h1]
  omega

end Count

/-! ### Cross-polytopes -/

section Cross

variable {d : ℕ}

lemma sqrt_inv : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma norm_pt (v : Fin d × Bool) : ‖pt v‖ ^ 2 = 1 / 2 := by
  unfold pt
  rw [EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs, mul_pow, sg_sq, one_mul, pow_two, sqrt_inv]

lemma pt_contact {v w : Fin d × Bool} (h : v.1 ≠ w.1) : ‖pt v - pt w‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sub_sq_real, norm_pt, norm_pt]
  have : inner ℝ (pt v) (pt w) = 0 := by
    unfold pt
    rw [EuclideanSpace.inner_single_left]
    simp [h]
  rw [this]; norm_num

lemma pt_inj : Function.Injective (pt : Fin d × Bool → EuclideanSpace ℝ (Fin d)) := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  have hk : k = k' := by
    by_contra hne
    have := pt_contact (v := (k, b)) (w := (k', b')) hne
    rw [h, sub_self, norm_zero] at this
    exact zero_ne_one this
  subst hk
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x k) h
  have h2 : (√2)⁻¹ ≠ (0 : ℝ) := by positivity
  have h3 : sg b = sg b' := by
    have : sg b * (√2)⁻¹ = sg b' * (√2)⁻¹ := by simpa [pt] using h1
    exact mul_right_cancel₀ h2 this
  cases b <;> cases b' <;> first | rfl | (exfalso; norm_num [sg] at h3)

lemma IsCross.ncard {Z : Set (EuclideanSpace ℝ (Fin d))} (h : IsCross Z) : Z.ncard = 2 * d := by
  obtain ⟨φ, rfl⟩ := h
  rw [Set.ncard_image_of_injective _ φ.injective, ← Set.image_univ,
    Set.ncard_image_of_injective _ pt_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp; ring

lemma cross_of_pairs (hd : 1 ≤ d) {P : Type*} {X : P → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} {e : Fin d × Bool → P}
    (hs : ∀ v, ‖X (e v) - c‖ ^ 2 = 1 / 2)
    (hanti : ∀ a, X (e (a, true)) - c = -(X (e (a, false)) - c))
    (horth : ∀ a b, a ≠ b → inner ℝ (X (e (a, false)) - c) (X (e (b, false)) - c) = 0) :
    IsCross (Set.range (X ∘ e)) := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hon : Orthonormal ℝ fun k : Fin d => √2 • (X (e (k, false)) - c) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, h2]
    split_ifs with hab
    · subst hab
      rw [real_inner_self_eq_norm_sq, hs]; norm_num
    · rw [horth a b hab, mul_zero]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp
  have hcoe := coe_basisOfOrthonormalOfCardEqFinrank hon hcard
  let B : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by rw [hcoe]; exact hon)
  have hB : ∀ k, B k = √2 • (X (e (k, false)) - c) := fun k => by
    simp only [B, Module.Basis.coe_toOrthonormalBasis, hcoe]
  refine ⟨B.repr.symm.toIsometryEquiv.trans (IsometryEquiv.addRight c), ?_⟩
  rw [← Set.range_comp]
  congr 1
  funext ⟨k, b⟩
  have e1 : pt (k, b) = (sg b * (√2)⁻¹) • EuclideanSpace.single k (1 : ℝ) := by
    unfold pt
    ext i
    simp [Pi.single_apply]
  have h3 : (√2)⁻¹ * √2 = (1 : ℝ) := inv_mul_cancel₀ (by positivity)
  have e2 : B.repr.symm (pt (k, b)) = sg b • (X (e (k, false)) - c) := by
    rw [e1, map_smul, B.repr_symm_single, hB, smul_smul, mul_assoc, h3, mul_one]
  change X (e (k, b)) = B.repr.symm (pt (k, b)) + c
  rw [e2]
  cases b
  · simp [sg]
  · have := hanti k
    simp only [sg, if_true, neg_smul, one_smul, ← this, sub_add_cancel]

end Cross

/-! ### Theorem A -/

section Main

variable {P : Type*} [Fintype P] [DecidableEq P] {d j : ℕ}

lemma exists_coord_of_few (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d)
    (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hcard : Fintype.card P = 2 * d + j) (hm : numNoncontacts X < (j + 2) * (d - 1)) :
    ∃ e y, Coord X e y := by
  obtain ⟨c, e, _, he, hmem, hanti, horth⟩ := theoremB_cross_polytope hj hd X hsep hcard hm
  obtain ⟨y, hy⟩ := exists_coord (by nlinarith) he
    (fun v => (mem_sphere X c _).1 ((hmem _).2 ⟨v, rfl⟩)) hanti horth
  exact ⟨e, y, hy⟩

lemma room (hd : 4096 * (j + 2) ^ 2 ≤ d) : (j + 1) * d + j < (j + 2) * (d - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by
    have : 0 < 4096 * (j + 2) ^ 2 := by positivity
    omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- Fewest noncontacts, unconditionally. -/
theorem noncontacts_lower (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d)
    (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hcard : Fintype.card P = 2 * d + j) :
    (j + 1) * d ≤ numNoncontacts X ∧ (¬ OddSq d → (j + 1) * d + j ≤ numNoncontacts X) := by
  have hr := room (j := j) hd
  by_cases hm : numNoncontacts X < (j + 2) * (d - 1)
  · obtain ⟨e, y, hC⟩ := exists_coord_of_few hj hd X hsep hcard hm
    exact ⟨hC.lower_one hsep hcard, hC.lower_two hsep hcard hj (by nlinarith)⟩
  · push Not at hm
    exact ⟨by omega, fun _ => by omega⟩

/-- Few noncontacts force a unique cross-polytope. -/
theorem unique_cross (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d)
    (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hcard : Fintype.card P = 2 * d + j) (hm : numNoncontacts X < (j + 2) * (d - 1)) :
    ∃! Z : Set (EuclideanSpace ℝ (Fin d)), Z ⊆ Set.range X ∧ IsCross Z := by
  classical
  have hXinj : Function.Injective X := fun x y hxy => by
    by_contra hne
    have := hsep x y hne
    rw [hxy, sub_self, norm_zero] at this
    norm_num at this
  have hjd : 2 * (j + 1) < d := by nlinarith
  obtain ⟨c, i, hi, hji, his, hlow, _, hdeg⟩ := theoremB hj (by omega) hd X hsep hcard
    (hm.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le d 1)))
  have hij : i = j := by
    by_contra hne
    have h1 : i = j + 1 := by omega
    rw [h1, show d + j - (j + 1) = d - 1 by omega] at hlow
    exact absurd hlow (not_le.2 hm)
  have hS : (sphere X c).card = 2 * d := by
    have := Finset.card_add_card_compl (sphere X c)
    omega
  have hSn : (X '' (sphere X c : Set P)).ncard = 2 * d := by
    rw [Set.ncard_image_of_injective _ hXinj, Set.ncard_coe_finset, hS]
  -- every cross-polytope in the set is the sphere part
  have key : ∀ Z : Set (EuclideanSpace ℝ (Fin d)), Z ⊆ Set.range X → IsCross Z →
      Z = X '' (sphere X c : Set P) := by
    intro Z hZ hcr
    refine Set.eq_of_subset_of_ncard_le ?_ (by rw [hSn, hcr.ncard]) (Set.toFinite _)
    intro z hz
    obtain ⟨p, rfl⟩ := hZ hz
    refine ⟨p, Finset.mem_coe.2 ((hdeg p).2 ?_), rfl⟩
    obtain ⟨S, hSdef⟩ : ∃ S : Finset P, S = univ.filter fun q => X q ∈ Z := ⟨_, rfl⟩
    have hScard : S.card = 2 * d := by
      rw [← hcr.ncard, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hXinj]
      congr 1
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [hSdef] at hq
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      · intro hw
        obtain ⟨q, rfl⟩ := hZ hw
        exact ⟨q, Finset.mem_coe.2 (hSdef ▸ Finset.mem_filter.2 ⟨Finset.mem_univ q, hw⟩), rfl⟩
    have hSc : Sᶜ.card = j := by
      have := Finset.card_add_card_compl S
      omega
    obtain ⟨φ, hφ⟩ := hcr
    rw [hφ] at hz
    obtain ⟨_, ⟨⟨k, b⟩, rfl⟩, hp⟩ := hz
    obtain ⟨nb, hnb, hnbc⟩ := mem_nb X p
    have hsub : nb ⊆ Sᶜ ∪ univ.filter fun q => X q = φ (pt (k, !b)) := by
      intro q hq
      obtain ⟨hpq, hdist⟩ := (graph_adj X p q).1 ((hnb q).1 hq)
      by_cases hqS : q ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ q, ?_⟩)
        rw [hSdef, Finset.mem_filter, hφ] at hqS
        obtain ⟨_, _, ⟨⟨k', b'⟩, rfl⟩, hq'⟩ := hqS
        have hk : k = k' := by
          by_contra hne
          apply hdist
          rw [← hp, ← hq', ← dist_eq_norm, φ.dist_eq, dist_eq_norm]
          exact pt_contact hne
        subst hk
        have hb : b' = !b := by
          cases b <;> cases b' <;> first | rfl | exact (hpq (hXinj (hp.symm.trans hq'))).elim
        rw [← hq', hb]
      · exact Finset.mem_union_left _ (Finset.mem_compl.2 hqS)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (univ.filter fun q => X q = φ (pt (k, !b))).card ≤ 1 :=
      Finset.card_le_one.2 fun q hq q' hq' => hXinj
        ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm)
    have h3 : 2 * deg (noncontact X) p < d := by omega
    have h4 : 2 * (deg (noncontact X) p : ℝ) < d := by exact_mod_cast h3
    linarith
  obtain ⟨c', e, _, he, hmem, hanti, horth⟩ := theoremB_cross_polytope hj hd X hsep hcard hm
  have hcr : IsCross (Set.range (X ∘ e)) := cross_of_pairs (by omega)
    (fun v => (mem_sphere X c' _).1 ((hmem _).2 ⟨v, rfl⟩)) hanti horth
  have hsub : Set.range (X ∘ e) ⊆ Set.range X := Set.range_comp_subset_range _ _
  exact ⟨_, ⟨hsub, hcr⟩, fun Z hZ => (key Z hZ.1 hZ.2).trans (key _ hsub hcr).symm⟩

/-- **Theorem A.** -/
theorem theoremA (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d) :
    ((∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2) → maxContacts d (2 * d + j) = U d j) ∧
    ((¬ ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2) → maxContacts d (2 * d + j) = U d j - j) ∧
    ∀ X : Fin (2 * d + j) → EuclideanSpace ℝ (Fin d), (∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) →
      contacts X = maxContacts d (2 * d + j) →
      ∃! Z : Set (EuclideanSpace ℝ (Fin d)), Z ⊆ Set.range X ∧ IsCross Z := by
  have hd1 : 1 ≤ d := by nlinarith
  have hjU : j ≤ U d j := by unfold U; nlinarith
  have hcardF : Fintype.card (Fin (2 * d + j)) = 2 * d + j := Fintype.card_fin _
  let σ : Fin (2 * d + j) ≃ (Fin d × Bool) ⊕ Fin j :=
    Fintype.equivOfCardEq (by simp; ring)
  -- the largest value is attained and bounded
  have great : ∀ t, t ≤ j →
      (∀ X : Fin (2 * d + j) → EuclideanSpace ℝ (Fin d), (∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) →
        (j + 1) * d + t ≤ numNoncontacts X) →
      (∃ X : (Fin d × Bool) ⊕ Fin j → EuclideanSpace ℝ (Fin d),
        (∀ p q, p ≠ q → 1 ≤ ‖X p - X q‖) ∧ numNoncontacts X ≤ (j + 1) * d + t) →
      maxContacts d (2 * d + j) = U d j - t := by
    rintro t ht hlow ⟨X, hX, hn⟩
    refine IsGreatest.csSup_eq ⟨⟨X ∘ σ, fun x y hxy => hX _ _ (σ.injective.ne hxy), ?_⟩, ?_⟩
    · have h1 := contacts_eq hd1 (X ∘ σ) hcardF
      have h2 := hlow (X ∘ σ) fun x y hxy => hX _ _ (σ.injective.ne hxy)
      rw [num_comp] at h1 h2
      omega
    · rintro _ ⟨Y, hY, rfl⟩
      have h1 := contacts_eq hd1 Y hcardF
      have h2 := hlow Y hY
      omega
  have hA : (∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2) → maxContacts d (2 * d + j) = U d j := fun h =>
    great 0 (Nat.zero_le j) (fun X hX => (noncontacts_lower hj hd X hX hcardF).1)
      (construct_odd hj hd h)
  have hB : (¬ ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2) → maxContacts d (2 * d + j) = U d j - j := fun h =>
    great j le_rfl (fun X hX => (noncontacts_lower hj hd X hX hcardF).2 h)
      (construct_other hj hd h)
  refine ⟨hA, hB, fun X hX hmax => unique_cross hj hd X hX hcardF ?_⟩
  have h1 := contacts_eq hd1 X hcardF
  have h2 : U d j - j ≤ maxContacts d (2 * d + j) := by
    by_cases h : ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2
    · rw [hA h]; omega
    · rw [hB h]
  have := room (j := j) hd
  omega

end Main

end TA

#print axioms TA.unique_cross
#print axioms TA.theoremA
