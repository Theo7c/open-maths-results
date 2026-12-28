import BACK.Local

/-! Lemma 3, by counting sequences of random transversals. -/

namespace BACK

open Finset

/-- The transversal `{(a, f a)}` of `Fin M × Fin n`. -/
def slice {M n : ℕ} (f : Fin M → Fin n) : Set (Fin M × Fin n) := {v | f v.1 = v.2}

theorem slice_count {M n : ℕ} {D : Type*} [Fintype D] (u v : Fin M × Fin n) (huv : u ≠ v) :
    Nat.card {p : (Fin M → Fin n) × D // u ∈ slice p.1 ∧ v ∈ slice p.1} * n ^ 2 ≤
      Nat.card ((Fin M → Fin n) × D) := by
  classical
  by_cases h : u.1 = v.1
  · have : IsEmpty {p : (Fin M → Fin n) × D // u ∈ slice p.1 ∧ v ∈ slice p.1} :=
      ⟨fun ⟨p, h1, h2⟩ => huv (Prod.ext h (by
        have h1' : p.1 u.1 = u.2 := h1
        have h2' : p.1 v.1 = v.2 := h2
        rw [← h1', ← h2', h]))⟩
    simp
  · let F : {p : (Fin M → Fin n) × D // u ∈ slice p.1 ∧ v ∈ slice p.1} × (Fin n × Fin n) →
        (Fin M → Fin n) × D := fun x =>
      (Function.update (Function.update x.1.1.1 u.1 x.2.1) v.1 x.2.2, x.1.1.2)
    have hF : Function.Injective F := by
      rintro ⟨⟨⟨f, d⟩, h1, h2⟩, x, y⟩ ⟨⟨⟨f', d'⟩, h1', h2'⟩, x', y'⟩ he
      have e1 := congrArg Prod.fst he
      have e2 : d = d' := congrArg Prod.snd he
      simp only [F] at e1
      have h1 : f u.1 = u.2 := h1
      have h2 : f v.1 = v.2 := h2
      have h1' : f' u.1 = u.2 := h1'
      have h2' : f' v.1 = v.2 := h2'
      have ex : x = x' := by simpa [Function.update_of_ne h] using congrFun e1 u.1
      have ey : y = y' := by simpa using congrFun e1 v.1
      have ef : f = f' := by
        funext a
        by_cases ha : a = u.1
        · rw [ha, h1, h1']
        by_cases hb : a = v.1
        · rw [hb, h2, h2']
        simpa [Function.update_of_ne ha, Function.update_of_ne hb] using congrFun e1 a
      subst ex ey ef e2
      rfl
    have := Nat.card_le_card_of_injective F hF
    rw [Nat.card_prod {p : (Fin M → Fin n) × D // _}, Nat.card_prod (Fin n), Nat.card_fin,
      ← sq] at this
    exact this

/-- Independent coordinates: prescribing `r` different coordinates. -/
theorem coord_count {P : Type*} [Fintype P] {m r : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (E : Fin r → P → Prop)
    (hE : ∀ l, (Nat.card {p // E l p} : ℝ) ≤ Fintype.card P * δ)
    (i : Fin r → Fin m) (hi : Function.Injective i) :
    (Nat.card {ω : Fin m → P // ∀ l, E l (ω (i l))} : ℝ) ≤ (Fintype.card P : ℝ) ^ m * δ ^ r := by
  classical
  have e : {ω : Fin m → P // ∀ l, E l (ω (i l))} ≃
      ∀ x : Fin m, {p : P // ∀ l, i l = x → E l p} :=
    { toFun := fun ω x => ⟨ω.1 x, fun l hl => hl ▸ ω.2 l⟩
      invFun := fun w => ⟨fun x => (w x).1, fun l => (w (i l)).2 l rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi, Nat.cast_prod]
  have hb : ∀ x : Fin m, (Nat.card {p : P // ∀ l, i l = x → E l p} : ℝ) ≤
      Fintype.card P * (if x ∈ univ.image i then δ else 1) := by
    intro x
    split_ifs with hx
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hx
      refine le_trans ?_ (hE l)
      exact_mod_cast Nat.card_le_card_of_injective
        (fun p : {p : P // ∀ l', i l' = i l → E l' p} => (⟨p.1, p.2 l rfl⟩ : {p // E l p}))
        (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))
    · rw [mul_one, ← Nat.card_eq_fintype_card]
      exact_mod_cast Nat.card_le_card_of_injective (fun p : {p : P // _} => p.1)
        Subtype.val_injective
  have hprod : ∏ x : Fin m, (Nat.card {p : P // ∀ l, i l = x → E l p} : ℝ) ≤
      ∏ x : Fin m, (Fintype.card P * (if x ∈ univ.image i then δ else 1) : ℝ) := by
    gcongr with x _
    exact hb x
  refine hprod.trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter,
    prod_const, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

/-- Exponential moment of the number of good coordinates. -/
theorem moment {P : Type*} [Fintype P] {m : ℕ} (G : P → Prop) [DecidablePred G] (c : ℝ)
    (hG : c * Fintype.card P ≤ #{p | G p}) (_hc : c ≤ 1) :
    ∑ ω : Fin m → P, (1 / 2 : ℝ) ^ #{i | G (ω i)} ≤
      (Fintype.card P : ℝ) ^ m * (1 - c / 2) ^ m := by
  classical
  have h1 : ∀ ω : Fin m → P, (1 / 2 : ℝ) ^ #{i | G (ω i)} =
      ∏ i, (if G (ω i) then (1 / 2 : ℝ) else 1) := by
    intro ω; rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp_rw [h1]
  have h2 := prod_univ_sum (fun _ : Fin m => (univ : Finset P))
    (fun _ p => if G p then (1 / 2 : ℝ) else 1)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  refine pow_le_pow_left₀ (sum_nonneg fun p _ => by split_ifs <;> norm_num) ?_ m
  have h3 : ∀ p : P, (if G p then (1 / 2 : ℝ) else 1) = 1 - (1 / 2) * (if G p then 1 else 0) := by
    intro p; split_ifs <;> norm_num
  simp_rw [h3]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  nlinarith

/-- Choice of the parameter `t`. -/
theorem exists_t (M g : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ t : ℕ, 2 * g * M ^ (2 * (g + 1)) < t ∧ 2 * ((M : ℝ) * t ^ (g + 2)) * ρ ^ t ≤ 1 / 2 := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (g + 2)
    (by rwa [abs_of_nonneg h0] : |ρ| < 1)).const_mul (2 * (M : ℝ))
  rw [mul_zero] at h
  have h' := h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨t, h2, h3⟩ := (h'.and (Filter.eventually_gt_atTop (2 * g * M ^ (2 * (g + 1))))).exists
  exact ⟨t, h3, by linarith [h2]⟩

theorem regroup (a b p d : ℝ) (r : ℕ) : a ^ r * b ^ r * (p * d ^ r) = p * (a * b * d) ^ r := by
  rw [mul_pow, mul_pow]; ring

set_option maxHeartbeats 1000000 in
theorem sparse (M g : ℕ) (hM : 0 < M) (D : Type) [Fintype D] [Nonempty D] :
    ∃ n : ℕ, ∀ Good : (Fin M × Fin n → Fin (M * n)) → (Fin M → Fin n) → D → Prop,
      (∀ r, Function.Injective r → ∀ f, ∃ d, Good r f d) →
      ∃ (ι : Type) (F : ι → Fin M → Fin n) (d : ι → D),
        NoShortCycle (fun i => slice (F i)) g ∧
        ∀ r, Function.Injective r → ∃ i, Good r (F i) (d i) := by
  classical
  have hq : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  set c : ℝ := 1 / Fintype.card D with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one hq]; exact hq1
  obtain ⟨t, ht1, ht2⟩ := exists_t M g (1 - c / 2) (by linarith) (by linarith)
  have ht : 0 < t := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = t ^ (g + 2) := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set N := M * n with hN
  intro Good hGood
  have hN0 : 0 < N := by positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  set m := N * t with hm
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let P := (Fin M → Fin n) × D
  have hp : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have hpm : (0 : ℝ) < (Fintype.card P : ℝ) ^ m := by positivity
  let G : (Fin M × Fin n → Fin N) → P → Prop := fun r p => Function.Injective r → Good r p.1 p.2
  let Cyc : ∀ j : ℕ, (Fin m → P) → Finset ((Fin (j + 2) → Fin M × Fin n) × (Fin (j + 2) → Fin m)) :=
    fun j ω => {x | IsCycle (fun i => slice (ω i).1) j x.1 x.2}
  let cyc : (Fin m → P) → ℕ := fun ω => ∑ j ∈ range g, #(Cyc j ω)
  -- cycles
  have hslice : ∀ u v : Fin M × Fin n, u ≠ v →
      (Nat.card {p : P // u ∈ slice p.1 ∧ v ∈ slice p.1} : ℝ) ≤
        Fintype.card P * (1 / (n : ℝ) ^ 2) := by
    intro u v huv
    have h := slice_count (D := D) u v huv
    rw [mul_one_div, le_div_iff₀ (by positivity), ← Nat.card_eq_fintype_card]
    exact_mod_cast h
  have hone : ∀ j (x : (Fin (j + 2) → Fin M × Fin n) × (Fin (j + 2) → Fin m)),
      ((#{ω : Fin m → P | x ∈ Cyc j ω} : ℕ) : ℝ) ≤
        (Fintype.card P : ℝ) ^ m * (1 / (n : ℝ) ^ 2) ^ (j + 2) := by
    intro j x
    by_cases hx : (∀ l, x.1 l ≠ x.1 (l + 1)) ∧ Function.Injective x.2
    · have h := coord_count (P := P) (m := m) (1 / (n : ℝ) ^ 2) (by positivity)
        (fun l p => x.1 l ∈ slice p.1 ∧ x.1 (l + 1) ∈ slice p.1)
        (fun l => hslice _ _ (hx.1 l)) x.2 hx.2
      refine le_trans ?_ h
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
      simp only [Cyc, mem_filter, mem_univ, true_and] at hω ⊢
      exact hω.2.2
    · have : ({ω : Fin m → P | x ∈ Cyc j ω} : Finset _) = ∅ := by
        refine filter_eq_empty_iff.2 fun ω _ hω => hx ?_
        simp only [Cyc, mem_filter, mem_univ, true_and] at hω
        exact ⟨hω.1, hω.2.1⟩
      rw [this]; simp only [card_empty, Nat.cast_zero]; positivity
  have hcycj : ∀ j ∈ range g, ∑ ω : Fin m → P, (#(Cyc j ω) : ℝ) ≤
      (Fintype.card P : ℝ) ^ m * ((M : ℝ) ^ 2 * t) ^ (g + 1) := by
    intro j hj
    have hj := mem_range.1 hj
    have hsw : ∑ ω : Fin m → P, (#(Cyc j ω) : ℝ) =
        ∑ x : (Fin (j + 2) → Fin M × Fin n) × (Fin (j + 2) → Fin m),
          ((#{ω : Fin m → P | x ∈ Cyc j ω} : ℕ) : ℝ) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (Fin m → P)))
        (t := (univ : Finset ((Fin (j + 2) → Fin M × Fin n) × (Fin (j + 2) → Fin m))))
        (fun ω x => x ∈ Cyc j ω)
      simp only [bipartiteAbove, bipartiteBelow, filter_univ_mem] at this
      exact_mod_cast this
    rw [hsw]
    refine (sum_le_sum fun x _ => hone j x).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_prod]
    simp only [Fintype.card_fin]
    have e : (((N ^ (j + 2) * m ^ (j + 2) : ℕ)) : ℝ) *
        ((Fintype.card P : ℝ) ^ m * (1 / (n : ℝ) ^ 2) ^ (j + 2)) =
        (Fintype.card P : ℝ) ^ m * ((M : ℝ) ^ 2 * t) ^ (j + 2) := by
      have : ((M : ℝ) ^ 2 * t) = (N : ℝ) * (m : ℝ) * (1 / (n : ℝ) ^ 2) := by
        rw [hm, hN]; push_cast; field_simp
      rw [this, ← regroup, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    refine (le_of_eq e).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (by omega)) hpm.le
    nlinarith [one_le_pow₀ (n := 2) hMR]
  have hcyc : ∑ ω : Fin m → P, (cyc ω : ℝ) / N < (Fintype.card P : ℝ) ^ m / 2 := by
    rw [← sum_div, div_lt_iff₀ hNR]
    have h1 : ∑ ω : Fin m → P, (cyc ω : ℝ) ≤
        g * ((Fintype.card P : ℝ) ^ m * ((M : ℝ) ^ 2 * t) ^ (g + 1)) := by
      simp only [cyc, Nat.cast_sum]
      rw [sum_comm]
      refine (sum_le_sum hcycj).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
    refine h1.trans_lt ?_
    have h2 : (2 * g * (M : ℝ) ^ (2 * (g + 1))) < t := by exact_mod_cast ht1
    have h3 : (2 * g * (M : ℝ) ^ (2 * (g + 1))) * (t : ℝ) ^ (g + 1) < t * (t : ℝ) ^ (g + 1) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    have h4 : (N : ℝ) = M * t ^ (g + 2) := by rw [hN, hn]; push_cast; ring
    have h5 : (t : ℝ) * (t : ℝ) ^ (g + 1) ≤ N := by
      rw [h4]
      have : (0 : ℝ) < (t : ℝ) ^ (g + 2) := by positivity
      calc (t : ℝ) * (t : ℝ) ^ (g + 1) = 1 * (t : ℝ) ^ (g + 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hMR this.le
    have h6 := mul_lt_mul_of_pos_left (h3.trans_le h5) hpm
    calc _ = (Fintype.card P : ℝ) ^ m * (2 * g * (M : ℝ) ^ (2 * (g + 1)) * (t : ℝ) ^ (g + 1)) / 2 := by
            rw [mul_pow, ← pow_mul]; ring
      _ < _ := by linarith
  -- good pairs
  have hGcard : ∀ r, c * Fintype.card P ≤ #{p | G r p} := by
    intro r
    have h1 : ∀ f : Fin M → Fin n, ∃ d, G r (f, d) := by
      intro f
      by_cases hr : Function.Injective r
      · obtain ⟨d, hd⟩ := hGood r hr f
        exact ⟨d, fun _ => hd⟩
      · exact ⟨Classical.arbitrary D, fun h => absurd h hr⟩
    choose d hd using h1
    have h2 : Fintype.card (Fin M → Fin n) ≤ #{p | G r p} := by
      rw [← card_univ]
      exact card_le_card_of_injOn (fun f => (f, d f)) (fun f _ => by simpa using hd f)
        (fun a _ b _ h => congrArg Prod.fst h)
    have h3 : c * Fintype.card P = Fintype.card (Fin M → Fin n) := by
      simp only [P, Fintype.card_prod, hcdef]; push_cast; field_simp
    rw [h3]; exact_mod_cast h2
  have hmom : ∑ ω : Fin m → P, ∑ r : Fin M × Fin n → Fin N,
      (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ #{i | G r (ω i)} ≤ (Fintype.card P : ℝ) ^ m / 2 := by
    rw [sum_comm]
    have h1 : ∀ r ∈ (univ : Finset (Fin M × Fin n → Fin N)),
        ∑ ω : Fin m → P, (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ #{i | G r (ω i)} ≤
          2 ^ N * ((Fintype.card P : ℝ) ^ m * (1 - c / 2) ^ m) := by
      intro r _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment (G r) c (hGcard r) hc1) (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod]
    simp only [Fintype.card_fin]
    have h4 : (N : ℝ) = M * t ^ (g + 2) := by rw [hN, hn]; push_cast; ring
    have h5 : (0 : ℝ) ≤ 1 - c / 2 := by linarith
    have h7 : 2 * (N : ℝ) * (1 - c / 2) ^ t ≤ 1 / 2 := by rw [h4]; exact ht2
    have h6 : (2 * (N : ℝ) * (1 - c / 2) ^ t) ^ N ≤ 1 / 2 :=
      (pow_le_pow_left₀ (by positivity) h7 N).trans
        (pow_le_of_le_one (by norm_num) (by norm_num) hN0.ne')
    have h8 : (1 - c / 2) ^ m = ((1 - c / 2) ^ t) ^ N := by rw [← pow_mul, hm, mul_comm t N]
    have h9 : ((N ^ N : ℕ) : ℝ) * (2 ^ N * ((Fintype.card P : ℝ) ^ m * (1 - c / 2) ^ m)) =
        (Fintype.card P : ℝ) ^ m * (2 * (N : ℝ) * (1 - c / 2) ^ t) ^ N := by
      rw [h8, mul_pow (2 * (N : ℝ)), mul_pow 2]; push_cast; ring
    refine (le_of_eq h9).trans ?_
    have := mul_le_mul_of_nonneg_left h6 hpm.le
    linarith
  -- choose the sequence
  have hsum : ∑ ω : Fin m → P, ((cyc ω : ℝ) / N + ∑ r : Fin M × Fin n → Fin N,
      (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ #{i | G r (ω i)}) < ∑ _ω : Fin m → P, (1 : ℝ) := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
      Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨ω, -, hω⟩ := exists_lt_of_sum_lt hsum
  have hnn : ∀ r : Fin M × Fin n → Fin N,
      0 ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ #{i | G r (ω i)} := fun r => by positivity
  have hω1 : cyc ω < N := by
    have h1 : (cyc ω : ℝ) / N < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun r _ => hnn r)) hω
    rw [div_lt_one hNR] at h1
    exact_mod_cast h1
  have hω2 : ∀ r, N < #{i | G r (ω i)} := by
    intro r
    have h1 := single_le_sum (fun r _ => hnn r) (mem_univ r)
    have h2 : (0 : ℝ) ≤ (cyc ω : ℝ) / N := by positivity
    have h3 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ #{i | G r (ω i)} < 1 := by linarith
    by_contra hle
    push Not at hle
    have h4 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ #{i | G r (ω i)} :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have h5 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 ^ N by positivity)
    linarith
  -- delete one index from each cycle
  let heads : Finset (Fin m) := (range g).biUnion fun j => (Cyc j ω).image fun x => x.2 0
  have hheads : #heads < N :=
    (card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)).trans_lt hω1
  refine ⟨{i : Fin m // i ∉ heads}, fun i => (ω i).1, fun i => (ω i).2, ?_, ?_⟩
  · rintro j hj v i ⟨h1, h2, h3⟩
    refine (i 0).2 (mem_biUnion.2 ⟨j, mem_range.2 (by omega), mem_image.2
      ⟨(v, fun l => (i l).1), ?_, rfl⟩⟩)
    simp only [Cyc, mem_filter, mem_univ, true_and]
    exact ⟨h1, Subtype.val_injective.comp h2, h3⟩
  · intro r hr
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (hheads.trans (hω2 r))
    exact ⟨⟨i, hi'⟩, (mem_filter.1 hi).2 hr⟩

end BACK
