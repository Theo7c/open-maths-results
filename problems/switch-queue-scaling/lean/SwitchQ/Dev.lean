import SwitchQ.Cuts

/-! # The uniform deviation lemma (section 3 of the written proof)

Instead of a tail bound for the worst cut we bound the mean of one explicit random variable `Ψ`,
a sum of exponential moments, that controls all cuts at once. -/

open Finset MeasureTheory Real

namespace SwitchQ

section light
variable {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V] {l r : ι → V} {w : ι → ℝ}

/-- Cut counting inside a vertex set `K`. -/
lemma card_light (hw : ∀ i, 0 ≤ w i) (K : Finset V)
    (hcut : ∀ S ⊆ K, S.Nonempty → S ≠ K → 1 ≤ ∑ i with Ins l r K i ∧ Cr l r S i, w i)
    (N : ℕ) (hN : Fintype.card V ≤ N) (hN1 : 1 ≤ N) (q : ℕ) (hq : 1 ≤ q) (a : ℝ) (ha : 2 * a ≤ q) :
    #{S ∈ K.powerset | ∑ i with Ins l r K i ∧ Cr l r S i, w i ≤ a} ≤ (2 * N) ^ q := by
  classical
  let l' : {i // Ins l r K i} → {v // v ∈ K} := fun i => ⟨l i.1, i.2.1⟩
  let r' : {i // Ins l r K i} → {v // v ∈ K} := fun i => ⟨r i.1, i.2.2⟩
  have hsum : ∀ S' : Finset {v // v ∈ K}, ∑ i with Cr l' r' S' i, w i.1 =
      ∑ i with Ins l r K i ∧ Cr l r (S'.map ⟨Subtype.val, Subtype.val_injective⟩) i, w i := by
    intro S'
    rw [sum_filter, sum_filter]
    rw [← sum_subtype_of_mem_univ' (p := Ins l r K)
      (f := fun i => if Cr l r (S'.map ⟨Subtype.val, Subtype.val_injective⟩) i then w i else 0)]
    · refine sum_congr rfl fun i _ => ?_
      have : Cr l' r' S' i ↔ Cr l r (S'.map ⟨Subtype.val, Subtype.val_injective⟩) i.1 := by
        simp only [Cr, l', r', mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
          exists_eq_right]
        simp [i.2.1, i.2.2]
      simp only [this]
    · intro i; by_cases h : Ins l r K i <;> simp [h]
  have h1 := card_cuts l' r' (fun i => w i.1) (fun i => hw _) (by
    intro S' hne hn
    rw [hsum]
    refine hcut _ ?_ (hne.map) ?_
    · intro x hx; obtain ⟨y, _, rfl⟩ := mem_map.1 hx; exact y.2
    · intro h
      refine hn (eq_univ_iff_forall.2 fun y => ?_)
      have : y.1 ∈ S'.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [h]; exact y.2
      obtain ⟨z, hz, hzy⟩ := mem_map.1 this
      rwa [← Subtype.val_injective hzy]) N
    ((Fintype.card_subtype_le _).trans hN) hN1 q hq a ha
  refine le_trans ?_ h1
  have hinv : ∀ S ⊆ K, (S.subtype (· ∈ K)).map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    intro S hS
    ext x; simp only [mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h => h.1, fun h => ⟨h, hS h⟩⟩
  refine card_le_card_of_injOn (fun S => S.subtype (· ∈ K)) ?_ ?_
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset, mem_univ, true_and] at hS ⊢
    rw [hsum, hinv S hS.1]; exact hS.2
  · intro S hS S' hS' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hS hS'
    rw [← hinv S hS.1, ← hinv S' hS'.1]
    simp only at h
    rw [h]
where
  sum_subtype_of_mem_univ' {ι : Type} [Fintype ι] {p : ι → Prop} [DecidablePred p] {g f : ι → ℝ}
      (h : ∀ i, g i = if p i then f i else 0) : ∑ i : {i // p i}, f i.1 = ∑ i, g i := by
    simp_rw [h]
    rw [← sum_filter, ← sum_subtype_eq_sum_filter]
    simp

/-- Exponential weights of nontrivial cuts sum to something tiny. -/
lemma sum_exp_cuts (hw : ∀ i, 0 ≤ w i) (K : Finset V)
    (hcut : ∀ S ⊆ K, S.Nonempty → S ≠ K → 1 ≤ ∑ i with Ins l r K i ∧ Cr l r S i, w i)
    (N : ℕ) (hN : Fintype.card V ≤ N) (hN1 : 1 ≤ N) (H : ℝ) (hH : 1 ≤ H) (hNH : (2 * N : ℝ) ≤ exp H) :
    ∑ S ∈ K.powerset with S.Nonempty ∧ S ≠ K,
      exp (-(64 * H * ∑ i with Ins l r K i ∧ Cr l r S i, w i)) ≤ 4 * exp (-(60 * H)) := by
  classical
  set al : Finset V → ℝ := fun S => ∑ i with Ins l r K i ∧ Cr l r S i, w i with hal
  set F := K.powerset.filter fun S => S.Nonempty ∧ S ≠ K with hF
  have hal1 : ∀ S ∈ F, 1 ≤ al S := by
    intro S hS; simp only [hF, mem_filter, mem_powerset] at hS
    exact hcut S hS.1 hS.2.1 hS.2.2
  rw [← sum_fiberwise_of_maps_to (t := F.image fun S => ⌊al S⌋₊)
    (g := fun S => ⌊al S⌋₊) (fun S hS => mem_image_of_mem _ hS)]
  have hk : ∀ k ∈ F.image fun S => ⌊al S⌋₊, 1 ≤ k := by
    intro k hk
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hk
    exact (Nat.one_le_floor_iff _).2 (hal1 S hS)
  have step : ∀ k ∈ F.image fun S => ⌊al S⌋₊,
      ∑ S ∈ F with ⌊al S⌋₊ = k, exp (-(64 * H * al S)) ≤ 2 * exp (-(60 * H)) * (1/2) ^ k := by
    intro k hkm
    have hk1 := hk k hkm
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hcard : #{S ∈ F | ⌊al S⌋₊ = k} ≤ (2 * N) ^ (2 * (k + 1)) := by
      refine le_trans (card_le_card ?_) (card_light hw K hcut N hN hN1 (2 * (k+1)) (by omega)
        ((k : ℝ) + 1) (by push_cast; linarith))
      intro S hS
      simp only [mem_filter, hF] at hS ⊢
      refine ⟨hS.1.1, ?_⟩
      have := Nat.lt_floor_add_one (al S)
      rw [hS.2] at this; exact this.le
    calc _ ≤ ∑ S ∈ F with ⌊al S⌋₊ = k, exp (-(64 * H * k)) := by
          refine sum_le_sum fun S hS => exp_le_exp.2 ?_
          simp only [mem_filter] at hS
          have : (k : ℝ) ≤ al S := by
            rw [← hS.2]; exact Nat.floor_le (by linarith [hal1 S hS.1])
          have : 64 * H * k ≤ 64 * H * al S := by gcongr
          linarith
      _ = #{S ∈ F | ⌊al S⌋₊ = k} * exp (-(64 * H * k)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * N : ℝ) ^ (2 * (k + 1)) * exp (-(64 * H * k)) := by
          gcongr; exact_mod_cast hcard
      _ ≤ exp H ^ (2 * (k + 1)) * exp (-(64 * H * k)) := by gcongr
      _ = exp (-(60 * H)) * exp ((2 * (k + 1) - 64 * k + 60) * H) := by
          rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      _ ≤ exp (-(60 * H)) * (2 * (1/2) ^ k) := by
          gcongr
          have h2 : (1/2 : ℝ) ^ k = exp (-(k * log 2)) := by
            rw [← exp_log (by norm_num : (0:ℝ) < 1/2), ← exp_nat_mul]
            congr 1; rw [one_div, log_inv]; ring
          have h3 : 2 * exp (-(k * log 2)) = exp (log 2 + -(k * log 2)) := by
            rw [exp_add, exp_log (by norm_num)]
          rw [h2, h3]
          refine exp_le_exp.2 ?_
          have h4 : log 2 ≤ 1 := by
            have := log_two_lt_d9; linarith
          have h5 : (2 * ((k:ℝ) + 1) - 64 * k + 60) * H ≤ (2 * ((k:ℝ) + 1) - 64 * k + 60) * 1 :=
            mul_le_mul_of_nonpos_left hH (by linarith)
          nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ k - 1)]
      _ = _ := by ring
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  have h6 : ∑ k ∈ F.image fun S => ⌊al S⌋₊, (1/2 : ℝ) ^ k ≤ 2 := by
    calc _ ≤ ∑' k : ℕ, (1/2 : ℝ) ^ k :=
          Summable.sum_le_tsum _ (fun _ _ => by positivity) summable_geometric_two
      _ = 2 := tsum_geometric_two
  nlinarith [exp_pos (-(60 * H))]

end light

/-- Slicing a positive number at the levels of a finite set. -/
lemma exists_slices (T : Finset ℝ) (hT : ∀ x ∈ T, 0 < x) :
    ∃ d : ℝ → ℝ, (∀ x, 0 ≤ d x) ∧ ∀ k ∈ T, ∑ x ∈ T with x ≤ k, d x = k ∧
      ∑ x ∈ T with x ≤ k, d x / √x ≤ 2 * √k := by
  classical
  induction T using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  | insert M T hM ih =>
    obtain ⟨d, hd, hd2⟩ := ih fun x hx => hT x (mem_insert_of_mem hx)
    have hMpos : 0 < M := hT M (mem_insert_self _ _)
    have hMT : M ∉ T := fun h => lt_irrefl _ (hM M h)
    obtain ⟨p, hp0, hpM, hp1, hp2⟩ : ∃ p, 0 ≤ p ∧ p ≤ M ∧ ∑ x ∈ T, d x = p ∧
        ∑ x ∈ T, d x / √x ≤ 2 * √p := by
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, hMpos.le, by simp, by simp⟩
      · have h1 := hd2 _ (T.max'_mem hne)
        rw [filter_true_of_mem fun x hx => T.le_max' x hx] at h1
        exact ⟨T.max' hne, (hT _ (mem_insert_of_mem (T.max'_mem hne))).le, (hM _ (T.max'_mem hne)).le, h1⟩
    refine ⟨Function.update d M (M - p), fun x => ?_, fun k hk => ?_⟩
    · by_cases h : x = M
      · subst h; simp [hpM]
      · simp [h, hd]
    have hcongr : ∀ (g : ℝ → ℝ → ℝ), ∀ x ∈ T, g x (Function.update d M (M - p) x) = g x (d x) := by
      intro g x hx
      rw [Function.update_of_ne]; rintro rfl; exact hMT hx
    rcases mem_insert.1 hk with rfl | hkT
    · have : (insert k T).filter (· ≤ k) = insert k T :=
        filter_true_of_mem fun x hx => by
          rcases mem_insert.1 hx with rfl | h
          · exact le_rfl
          · exact (hM x h).le
      rw [this, sum_insert hMT, sum_insert hMT, sum_congr rfl (hcongr fun _ y => y),
        sum_congr rfl (hcongr fun x y => y / √x), hp1, Function.update_self]
      refine ⟨by ring, ?_⟩
      have hs : 0 < √k := sqrt_pos.2 hMpos
      have : (k - p) / √k ≤ 2 * √k - 2 * √p := by
        rw [div_le_iff₀ hs]
        have e1 := mul_self_sqrt hMpos.le
        have e2 := mul_self_sqrt hp0
        nlinarith [sq_nonneg (√k - √p)]
      linarith
    · have : (insert M T).filter (· ≤ k) = T.filter (· ≤ k) := by
        rw [filter_insert, if_neg (not_le.2 (hM k hkT))]
      rw [this, sum_congr rfl fun x hx => hcongr (fun _ y => y) x (mem_filter.1 hx).1,
        sum_congr rfl fun x hx => hcongr (fun x y => y / √x) x (mem_filter.1 hx).1]
      exact hd2 k hkT

lemma log_le_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ √y := by
  have h0 := sqrt_pos.2 hy
  have h3 : log (√y / 2) ≤ √y / 2 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div h0.ne' (by norm_num), log_sqrt hy.le] at h3
  have := log_two_lt_d9
  linarith

/-! ## The lemma -/

section dev
variable {ι V Ω : Type} [Fintype ι] [Fintype V] [DecidableEq V] {l r : ι → V} {P : ι → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- The signed sum over the edges leaving and entering `S`. -/
def signed (l r : ι → V) (T : Finset ι) (S : Finset V) (z z' : ι → ℝ) : ℝ :=
  ∑ e ∈ T with l e ∈ S ∧ r e ∉ S, z e - ∑ e ∈ T with l e ∉ S ∧ r e ∈ S, z' e

omit [Fintype ι] [Fintype V] in
lemma cr_inter {K S : Finset V} {e : ι} (h : Ins l r K e) : Cr l r (S ∩ K) e ↔ Cr l r S e := by
  unfold Cr
  rw [mem_inter, mem_inter, and_iff_left h.1, and_iff_left h.2]

lemma signed_eq (T : Finset ι) (S : Finset V) (z z' : ι → ℝ) :
    signed l r T S z z' = ∑ e ∈ T with Cr l r S e, (if l e ∈ S then z e else - z' e) := by
  classical
  unfold signed
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : l e ∈ S <;> by_cases h2 : r e ∈ S <;> simp [Cr, h1, h2]

set_option maxHeartbeats 1000000 in
theorem deviation (hlr : ∀ i, l i ≠ r i) (hP : ∀ i, 0 ≤ P i) (N : ℕ) (hN : Fintype.card V ≤ N)
    (hN1 : 1 ≤ N) (hE : Fintype.card ι ≤ N ^ 2) (b H : ℝ) (hb : 0 < b) (hH : 1 ≤ H)
    (hNH : (2 * N : ℝ) ≤ exp H)
    (T : Finset ι) (hT : ∀ e, e ∈ T ↔ 2 ^ 26 * H / b ≤ strength l r P e)
    (x x' : ι → Ω → ℝ) (hx : MGF μ P b x x') :
    ∃ Ψ : Ω → ℝ, (∀ ω, 0 ≤ Ψ ω) ∧ Integrable Ψ μ ∧ ∫ ω, Ψ ω ∂μ ≤ exp (-(50 * H)) ∧
      ∀ ω S, |signed l r T S (fun e => x e ω) (fun e => x' e ω)| ≤
        √(b * H) * (32 + √(Ψ ω) / 4) * ∑ e ∈ T with Cr l r S e, P e / √(strength l r P e) := by
  classical
  set k := strength l r P with hk
  choose cmp hcv hcs hcm using fun κ v => exists_comp (l := l) (r := r) hP κ v
  set τ := 2 ^ 26 * H / b with hτ
  have hτ0 : 0 < τ := by positivity
  let al : Finset V → Finset V → ℝ := fun K S => ∑ e with Ins l r K e ∧ Cr l r S e, P e / k e
  let Y : Finset V → Finset V → Ω → ℝ := fun K S ω =>
    ∑ e with Ins l r K e ∧ Cr l r S e, (if l e ∈ S then x e ω else - x' e ω) / k e
  let θ : ℝ → ℝ := fun κ => 8 * √(H * κ / b)
  let nt : Finset V → Finset (Finset V) := fun K => K.powerset.filter fun S => S.Nonempty ∧ S ≠ K
  let Ψ : Ω → ℝ := fun ω => ∑ e ∈ T, ∑ v : V, ∑ S ∈ nt (cmp (k e) v),
    (exp (θ (k e) * Y (cmp (k e) v) S ω - 128 * H * al (cmp (k e) v) S) +
     exp (-(θ (k e) * Y (cmp (k e) v) S ω) - 128 * H * al (cmp (k e) v) S))
  have hkge : ∀ κ K e, Strong l r P κ K → Ins l r K e → κ ≤ k e := fun κ K e h1 h2 =>
    le_strength (hlr e) h2 h1
  have hw : ∀ e, 0 ≤ P e / k e := fun e =>
    div_nonneg (hP e) (hkge 0 univ e (fun S _ _ _ => sum_nonneg fun i _ => hP i)
      ⟨mem_univ _, mem_univ _⟩)
  have hcut : ∀ κ, 0 < κ → ∀ v, ∀ S ⊆ cmp κ v, S.Nonempty → S ≠ cmp κ v → 1 ≤ al (cmp κ v) S :=
    fun κ hκ v S h1 h2 h3 => cut_ge_one hlr hP hκ (hcs κ v) (hcm κ v) h1 h2 h3
  -- one exponential moment
  have key : ∀ κ, τ ≤ κ → ∀ K, Strong l r P κ K → ∀ S, ∀ σ : ℝ, |σ| = 1 →
      Integrable (fun ω => exp (σ * (θ κ * Y K S ω) - 128 * H * al K S)) μ ∧
      ∫ ω, exp (σ * (θ κ * Y K S ω) - 128 * H * al K S) ∂μ ≤ exp (-(64 * H * al K S)) := by
    intro κ hκ K hK S σ hσ
    have hκ0 : 0 < κ := hτ0.trans_le hκ
    let s : ι → ℝ := fun e => if Ins l r K e ∧ Cr l r S e ∧ l e ∈ S then σ * θ κ / k e else 0
    let s' : ι → ℝ := fun e => if Ins l r K e ∧ Cr l r S e ∧ l e ∉ S then -(σ * θ κ / k e) else 0
    have hθ0 : 0 ≤ θ κ := by positivity
    have hθκ : θ κ ≤ κ := by
      have h1 : H * κ / b ≤ (κ / 8) ^ 2 := by
        have : 2 ^ 26 * H ≤ κ * b := by rw [hτ, div_le_iff₀ hb] at hκ; exact hκ
        rw [div_le_iff₀ hb]
        nlinarith [mul_le_mul_of_nonneg_right this hκ0.le, mul_pos hκ0 hb]
      have h2 : √(H * κ / b) ≤ κ / 8 := by
        rw [← sqrt_sq (by positivity : 0 ≤ κ / 8)]; exact sqrt_le_sqrt h1
      change 8 * √(H * κ / b) ≤ κ
      linarith
    have hbd : ∀ e, Ins l r K e → |σ * θ κ / k e| ≤ 1 := by
      intro e he
      have h1 := hkge κ K e hK he
      rw [abs_div, abs_mul, hσ, one_mul, abs_of_nonneg hθ0, abs_of_pos (hκ0.trans_le h1)]
      exact div_le_one_of_le₀ (hθκ.trans h1) (hκ0.le.trans h1)
    obtain ⟨h1, h2⟩ := hx s s' (fun e => by
        simp only [s]; split_ifs with h
        · exact hbd e h.1
        · simp) (fun e => by
        simp only [s']; split_ifs with h
        · rw [abs_neg]; exact hbd e h.1
        · simp) (fun e => by
        by_cases h : l e ∈ S
        · right; simp [s', h]
        · left; simp [s, h])
    have e1 : ∀ ω, ∑ e, (s e * x e ω + s' e * x' e ω) = σ * (θ κ * Y K S ω) := by
      intro ω
      simp only [Y, mul_sum]
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases h3 : Ins l r K e ∧ Cr l r S e
      · by_cases h4 : l e ∈ S <;> simp [s, s', h3, h4] <;> ring
      · have h5 : ¬(Ins l r K e ∧ Cr l r S e ∧ l e ∈ S) := fun h => h3 ⟨h.1, h.2.1⟩
        have h6 : ¬(Ins l r K e ∧ Cr l r S e ∧ l e ∉ S) := fun h => h3 ⟨h.1, h.2.1⟩
        simp only [s, s', if_neg h5, if_neg h6, if_neg h3]; ring
    have e2 : b * ∑ e, (s e ^ 2 + s' e ^ 2) * P e ≤ 64 * H * al K S := by
      have h3 : ∀ e, (s e ^ 2 + s' e ^ 2) * P e ≤
          if Ins l r K e ∧ Cr l r S e then θ κ ^ 2 / κ * (P e / k e) else 0 := by
        intro e
        by_cases h3 : Ins l r K e ∧ Cr l r S e
        · have h7 := hkge κ K e hK h3.1
          have h8 : (σ * θ κ / k e) ^ 2 * P e ≤ θ κ ^ 2 / κ * (P e / k e) := by
            have : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
            rw [div_pow, mul_pow, this, one_mul]
            have h9 : θ κ ^ 2 / k e ^ 2 * P e = θ κ ^ 2 / k e * (P e / k e) := by
              rw [sq (k e)]; have := (hκ0.trans_le h7).ne'; field_simp
            rw [h9]
            gcongr
            exact hw e
          rw [if_pos h3]
          by_cases h4 : l e ∈ S
          · simpa [s, s', h3, h4] using h8
          · simpa [s, s', h3, h4] using h8
        · have h5 : ¬(Ins l r K e ∧ Cr l r S e ∧ l e ∈ S) := fun h => h3 ⟨h.1, h.2.1⟩
          have h6 : ¬(Ins l r K e ∧ Cr l r S e ∧ l e ∉ S) := fun h => h3 ⟨h.1, h.2.1⟩
          simp only [s, s', if_neg h5, if_neg h6, if_neg h3]; simp
      have h4 : θ κ ^ 2 / κ * b = 64 * H := by
        have : θ κ ^ 2 = 64 * (H * κ / b) := by
          simp only [θ]; rw [mul_pow, sq_sqrt (by positivity)]; norm_num
        rw [this]; field_simp
      calc _ ≤ b * ∑ e, (if Ins l r K e ∧ Cr l r S e then θ κ ^ 2 / κ * (P e / k e) else 0) := by
            gcongr with e; exact h3 e
        _ = (θ κ ^ 2 / κ * b) * al K S := by
            simp only [al]; rw [← sum_filter, ← mul_sum]; ring
        _ = _ := by rw [h4]
    simp_rw [e1] at h1 h2
    have e3 : ∀ ω, exp (σ * (θ κ * Y K S ω) - 128 * H * al K S) =
        exp (σ * (θ κ * Y K S ω)) * exp (-(128 * H * al K S)) := fun ω => by
      rw [← exp_add]; ring_nf
    simp_rw [e3]
    refine ⟨h1.mul_const _, ?_⟩
    rw [integral_mul_const]
    calc _ ≤ exp (64 * H * al K S) * exp (-(128 * H * al K S)) := by
          gcongr; exact h2.trans (exp_le_exp.2 e2)
      _ = _ := by rw [← exp_add]; ring_nf
  have key1 : ∀ κ, τ ≤ κ → ∀ K, Strong l r P κ K → ∀ S,
      Integrable (fun ω => exp (θ κ * Y K S ω - 128 * H * al K S)) μ ∧
      ∫ ω, exp (θ κ * Y K S ω - 128 * H * al K S) ∂μ ≤ exp (-(64 * H * al K S)) := by
    intro κ hκ K hK S; simpa using key κ hκ K hK S 1 (by simp)
  have key2 : ∀ κ, τ ≤ κ → ∀ K, Strong l r P κ K → ∀ S,
      Integrable (fun ω => exp (-(θ κ * Y K S ω) - 128 * H * al K S)) μ ∧
      ∫ ω, exp (-(θ κ * Y K S ω) - 128 * H * al K S) ∂μ ≤ exp (-(64 * H * al K S)) := by
    intro κ hκ K hK S; simpa using key κ hκ K hK S (-1) (by simp)
  have hint : ∀ e ∈ T, ∀ v S, Integrable (fun ω =>
      (exp (θ (k e) * Y (cmp (k e) v) S ω - 128 * H * al (cmp (k e) v) S) +
       exp (-(θ (k e) * Y (cmp (k e) v) S ω) - 128 * H * al (cmp (k e) v) S))) μ := fun e he v S =>
    (key1 _ ((hT e).1 he) _ (hcs _ v) S).1.add (key2 _ ((hT e).1 he) _ (hcs _ v) S).1
  refine ⟨Ψ, fun ω => ?_, ?_, ?_, fun ω S => ?_⟩
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  · exact integrable_finset_sum _ fun e he => integrable_finset_sum _ fun v _ =>
      integrable_finset_sum _ fun S _ => hint e he v S
  · have h1 : ∫ ω, Ψ ω ∂μ ≤ ∑ e ∈ T, ∑ v : V, (2 * (4 * exp (-(60 * H)))) := by
      simp only [Ψ]
      rw [integral_finset_sum _ fun e he => integrable_finset_sum _ fun v _ =>
        integrable_finset_sum _ fun S _ => hint e he v S]
      refine sum_le_sum fun e he => ?_
      rw [integral_finset_sum _ fun v _ => integrable_finset_sum _ fun S _ => hint e he v S]
      refine sum_le_sum fun v _ => ?_
      rw [integral_finset_sum _ fun S _ => hint e he v S]
      have h2 := (hT e).1 he
      have h3 := sum_exp_cuts (l := l) (r := r) hw (cmp (k e) v) (hcut _ (hτ0.trans_le h2) v)
        N hN hN1 H hH hNH
      calc _ ≤ ∑ S ∈ nt (cmp (k e) v), 2 * exp (-(64 * H * al (cmp (k e) v) S)) := by
            refine sum_le_sum fun S _ => ?_
            have a1 := key1 _ h2 _ (hcs _ v) S
            have a2 := key2 _ h2 _ (hcs _ v) S
            rw [integral_add a1.1 a2.1]
            linarith [a1.2, a2.2]
        _ ≤ _ := by rw [← mul_sum]; gcongr
    refine h1.trans ?_
    rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have h2 : (#T : ℝ) * Fintype.card V ≤ N ^ 2 * N := by
      have : (#T : ℝ) ≤ N ^ 2 := by exact_mod_cast (card_le_univ T).trans hE
      have h3 : (Fintype.card V : ℝ) ≤ N := by exact_mod_cast hN
      gcongr
    have h3 : (8 : ℝ) * (N ^ 2 * N) ≤ exp (3 * H) := by
      have : (2 * N : ℝ) ^ 3 ≤ exp H ^ 3 := by gcongr
      rw [← exp_nat_mul] at this
      push_cast at this
      linarith
    calc _ = (#T * Fintype.card V : ℝ) * (8 * exp (-(60 * H))) := by ring
      _ ≤ (N ^ 2 * N) * (8 * exp (-(60 * H))) := by gcongr
      _ = 8 * (N ^ 2 * N) * exp (-(60 * H)) := by ring
      _ ≤ exp (3 * H) * exp (-(60 * H)) := by gcongr
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  · -- pathwise bound
    set g := √(Ψ ω) with hg
    have hg0 : 0 ≤ g := sqrt_nonneg _
    have hY : ∀ e ∈ T, ∀ v S', S' ⊆ cmp (k e) v → |Y (cmp (k e) v) S' ω| ≤
        √(b * H) * (16 + g / 8) / √(k e) * al (cmp (k e) v) S' := by
      intro e he v S' hS'
      have hκ := (hT e).1 he
      have hκ0 : 0 < k e := hτ0.trans_le hκ
      set K := cmp (k e) v with hK
      by_cases htriv : S'.Nonempty ∧ S' ≠ K
      · have ha1 : 1 ≤ al K S' := hcut _ hκ0 v S' hS' htriv.1 htriv.2
        have hθ : 0 < θ (k e) := by positivity
        have hmem : (exp (θ (k e) * Y K S' ω - 128 * H * al K S') +
            exp (-(θ (k e) * Y K S' ω) - 128 * H * al K S')) ≤ Ψ ω := by
          have h1 : S' ∈ nt K := mem_filter.2 ⟨mem_powerset.2 hS', htriv⟩
          refine le_trans ?_ (single_le_sum (f := fun e => ∑ v : V, ∑ S ∈ nt (cmp (k e) v),
            (exp (θ (k e) * Y (cmp (k e) v) S ω - 128 * H * al (cmp (k e) v) S) +
            exp (-(θ (k e) * Y (cmp (k e) v) S ω) - 128 * H * al (cmp (k e) v) S)))
            (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) he)
          refine le_trans ?_ (single_le_sum (f := fun v => ∑ S ∈ nt (cmp (k e) v),
            (exp (θ (k e) * Y (cmp (k e) v) S ω - 128 * H * al (cmp (k e) v) S) +
            exp (-(θ (k e) * Y (cmp (k e) v) S ω) - 128 * H * al (cmp (k e) v) S)))
            (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ v))
          exact single_le_sum (f := fun S => (exp (θ (k e) * Y K S ω - 128 * H * al K S) +
            exp (-(θ (k e) * Y K S ω) - 128 * H * al K S))) (fun _ _ => by positivity) h1
        have hΨ : 0 < Ψ ω := lt_of_lt_of_le (by positivity) hmem
        have hlog : log (Ψ ω) ≤ g := log_le_sqrt hΨ
        have h1 : θ (k e) * Y K S' ω - 128 * H * al K S' ≤ log (Ψ ω) := by
          rw [le_log_iff_exp_le hΨ]
          linarith [exp_pos (-(θ (k e) * Y K S' ω) - 128 * H * al K S')]
        have h2 : -(θ (k e) * Y K S' ω) - 128 * H * al K S' ≤ log (Ψ ω) := by
          rw [le_log_iff_exp_le hΨ]
          linarith [exp_pos ((θ (k e) * Y K S' ω) - 128 * H * al K S')]
        have h3 : θ (k e) * |Y K S' ω| ≤ (128 * H + H * g) * al K S' := by
          have h4 : |θ (k e) * Y K S' ω| ≤ 128 * H * al K S' + g := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul, abs_of_pos hθ] at h4
          have h5 : g ≤ H * g * al K S' := by
            have : 1 * 1 ≤ H * al K S' := by gcongr
            nlinarith
          linarith
        have h6 : √(b * H) / √(k e) * θ (k e) = 8 * H := by
          simp only [θ]
          have e1 : √(H * k e / b) = √H * √(k e) / √b := by
            rw [sqrt_div (by positivity), sqrt_mul (by linarith)]
          rw [e1, sqrt_mul hb.le]
          have e2 := (sqrt_pos.2 hκ0).ne'
          have e3 := (sqrt_pos.2 hb).ne'
          have e4 : √H * √H = H := mul_self_sqrt (by linarith)
          field_simp
          nlinarith
        have h7 : θ (k e) * |Y K S' ω| ≤ θ (k e) * (√(b * H) * (16 + g / 8) / √(k e) * al K S') := by
          calc _ ≤ _ := h3
            _ = (8 * H) * (16 + g / 8) * al K S' := by ring
            _ = _ := by rw [← h6]; ring
        exact le_of_mul_le_mul_left h7 hθ
      · have hnone : ∀ e', ¬(Ins l r K e' ∧ Cr l r S' e') := by
          rintro e' ⟨h1, h2⟩
          by_cases h3 : S'.Nonempty
          · have h4 : S' = K := by by_contra h; exact htriv ⟨h3, h⟩
            rw [h4] at h2; exact h2 ⟨fun _ => h1.2, fun _ => h1.1⟩
          · rw [not_nonempty_iff_eq_empty] at h3
            rw [h3] at h2; exact h2 ⟨fun h => by simp at h, fun h => by simp at h⟩
        have h5 : ({e' | Ins l r K e' ∧ Cr l r S' e'} : Finset ι) = ∅ :=
          filter_eq_empty_iff.2 fun e' _ => hnone e'
        simp only [Y, al, h5, sum_empty, abs_zero, mul_zero, le_refl]
    -- layers
    obtain ⟨d, hd0, hd⟩ := exists_slices (T.image k) (by
      intro y hy; obtain ⟨e, he, rfl⟩ := mem_image.1 hy; exact hτ0.trans_le ((hT e).1 he))
    set z : ι → ℝ := fun e => if l e ∈ S then x e ω else - x' e ω with hz
    have layer : ∀ κ ∈ T.image k,
        |∑ e ∈ T with Cr l r S e ∧ κ ≤ k e, z e / k e| ≤
        √(b * H) * (16 + g / 8) / √κ * ∑ e ∈ T with Cr l r S e ∧ κ ≤ k e, P e / k e := by
      intro κ hκ
      obtain ⟨e0, he0, rfl⟩ := mem_image.1 hκ
      have hτκ := (hT e0).1 he0
      set F := T.filter fun e => Cr l r S e ∧ k e0 ≤ k e with hF
      have hfib : ∀ K ∈ F.image (fun e => cmp (k e0) (l e)),
          (F.filter fun e => cmp (k e0) (l e) = K) =
            ({e | Ins l r K e ∧ Cr l r (S ∩ K) e} : Finset ι) := by
        intro K hK
        obtain ⟨e1, _, rfl⟩ := mem_image.1 hK
        ext e
        simp only [hF, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h1, h2⟩, h3⟩
          rw [← h3]
          have h4 : l e ∈ cmp (k e0) (l e) := hcv _ _
          obtain ⟨U, hU, hUs⟩ := strength_spec (l := l) (r := r) (w := P) e (hlr e)
          have h5 : r e ∈ cmp (k e0) (l e) :=
            hcm _ _ U (hUs.mono h2) ⟨l e, mem_inter.2 ⟨hU.1, h4⟩⟩ hU.2
          exact ⟨⟨h4, h5⟩, (cr_inter ⟨h4, h5⟩).2 h1⟩
        · rintro ⟨h1, h2⟩
          have h3 := hkge _ _ _ (hcs (k e0) (l e1)) h1
          refine ⟨⟨(hT e).2 (hτκ.trans h3), (cr_inter h1).1 h2, h3⟩, ?_⟩
          · have h4 : l e ∈ cmp (k e0) (l e) := hcv _ _
            exact subset_antisymm (hcm _ _ _ (hcs _ _) ⟨l e, mem_inter.2 ⟨h4, h1.1⟩⟩)
              (hcm _ _ _ (hcs _ _) ⟨l e, mem_inter.2 ⟨h1.1, h4⟩⟩)
      rw [← sum_fiberwise_of_maps_to (s := F) (t := F.image fun e => cmp (k e0) (l e))
        (g := fun e => cmp (k e0) (l e)) (fun e he => mem_image_of_mem _ he),
        ← sum_fiberwise_of_maps_to (s := F) (t := F.image fun e => cmp (k e0) (l e))
        (g := fun e => cmp (k e0) (l e)) (fun e he => mem_image_of_mem _ he) (fun e => P e / k e)]
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun K hK => ?_)
      rw [hfib K hK]
      have hYK : ∑ e with Ins l r K e ∧ Cr l r (S ∩ K) e, z e / k e = Y K (S ∩ K) ω := by
        refine sum_congr rfl fun e he => ?_
        simp only [mem_filter, mem_univ, true_and] at he
        have : l e ∈ S ∩ K ↔ l e ∈ S := by rw [mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, he.1.1⟩⟩
        simp only [hz, this]
      rw [hYK]
      obtain ⟨e1, _, rfl⟩ := mem_image.1 hK
      exact hY e0 he0 (l e1) _ inter_subset_right
    have hexp : ∀ f : ι → ℝ, ∀ c : ℝ → ℝ, ∑ κ ∈ T.image k, c κ * ∑ e ∈ T with Cr l r S e ∧ κ ≤ k e, f e =
        ∑ e ∈ T with Cr l r S e, f e * ∑ κ ∈ T.image k with κ ≤ k e, c κ := by
      intro f c
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : Cr l r S e
      · simp only [h, true_and, if_true]
        refine sum_congr rfl fun κ _ => ?_
        split_ifs <;> ring
      · simp [h]
    have e1 : signed l r T S (fun e => x e ω) (fun e => x' e ω) =
        ∑ κ ∈ T.image k, d κ * ∑ e ∈ T with Cr l r S e ∧ κ ≤ k e, z e / k e := by
      rw [signed_eq, hexp]
      refine sum_congr rfl fun e he => ?_
      have he' := (mem_filter.1 he).1
      rw [(hd _ (mem_image_of_mem _ he')).1]
      have := (hτ0.trans_le ((hT e).1 he')).ne'
      simp only [hz]; field_simp
    rw [e1]
    have hcoef : 0 ≤ √(b * H) * (16 + g / 8) := mul_nonneg (sqrt_nonneg _)
      (add_nonneg (by norm_num) (div_nonneg (sqrt_nonneg _) (by norm_num)))
    calc _ ≤ ∑ κ ∈ T.image k, d κ * (√(b * H) * (16 + g / 8) / √κ *
            ∑ e ∈ T with Cr l r S e ∧ κ ≤ k e, P e / k e) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun κ hκ => ?_)
          rw [abs_mul, abs_of_nonneg (hd0 κ)]
          exact mul_le_mul_of_nonneg_left (layer κ hκ) (hd0 κ)
      _ = √(b * H) * (16 + g / 8) * ∑ κ ∈ T.image k, d κ / √κ *
            ∑ e ∈ T with Cr l r S e ∧ κ ≤ k e, P e / k e := by
          rw [mul_sum]; exact sum_congr rfl fun κ _ => by ring
      _ = √(b * H) * (16 + g / 8) * ∑ e ∈ T with Cr l r S e, P e / k e *
            ∑ κ ∈ T.image k with κ ≤ k e, d κ / √κ := by rw [hexp]
      _ ≤ √(b * H) * (16 + g / 8) * ∑ e ∈ T with Cr l r S e, P e / k e * (2 * √(k e)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun e he => ?_) hcoef
          exact mul_le_mul_of_nonneg_left (hd _ (mem_image_of_mem _ (mem_filter.1 he).1)).2 (hw e)
      _ = _ := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun e he => ?_
          have h1 : 0 < k e := hτ0.trans_le ((hT e).1 (mem_filter.1 he).1)
          have h2 : P e / k e * (2 * √(k e)) = 2 * (P e / √(k e)) := by
            have h3 := (sqrt_pos.2 h1).ne'
            have h4 : k e = √(k e) * √(k e) := (mul_self_sqrt h1.le).symm
            rw [div_mul_eq_mul_div, div_eq_iff h1.ne']
            nth_rw 3 [h4]
            field_simp
          rw [h2]; ring

end dev
end SwitchQ
