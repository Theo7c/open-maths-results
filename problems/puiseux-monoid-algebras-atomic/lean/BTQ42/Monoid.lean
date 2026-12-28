import BTQ42.Defs

/-! Step 1 and Step 2 of the paper: words in `M_r`, uniqueness, normal forms, small elements. -/
namespace BTQ42
open Finset

lemma pow_mem_M (r : ℚ) (n : ℕ) : r ^ n ∈ M r := AddSubmonoid.subset_closure ⟨n, rfl⟩

lemma M_nonneg {r : ℚ} (hr : 0 < r) {x : ℚ} (hx : x ∈ M r) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; positivity
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy

lemma mul_r_mem {r x : ℚ} (hx : x ∈ M r) : r * x ∈ M r := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; simpa [pow_succ'] using pow_mem_M r (n + 1)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy

/-- Value of a word. -/
noncomputable def val (r : ℚ) : (ℕ →₀ ℕ) →+ ℚ :=
  Finsupp.liftAddHom fun n => (AddMonoidHom.mulRight (r ^ n)).comp (Nat.castAddMonoidHom ℚ)

lemma val_apply (r : ℚ) (w : ℕ →₀ ℕ) : val r w = w.sum fun n a => (a : ℚ) * r ^ n := rfl

@[simp] lemma val_single (r : ℚ) (n a : ℕ) : val r (Finsupp.single n a) = a * r ^ n := by
  simp [val_apply]

lemma val_eq_sum (r : ℚ) (w : ℕ →₀ ℕ) (N : ℕ) (h : ∀ i, N ≤ i → w i = 0) :
    val r w = ∑ i ∈ range N, (w i : ℚ) * r ^ i := by
  rw [val_apply]
  refine Finsupp.sum_of_support_subset _ (fun i hi => ?_) _ (by simp)
  by_contra hc
  exact (Finsupp.mem_support_iff.1 hi) (h i (by simpa using hc))

lemma exists_bound (w : ℕ →₀ ℕ) : ∃ N, ∀ i, N ≤ i → w i = 0 := by
  refine ⟨w.support.sup id + 1, fun i hi => ?_⟩
  by_contra hc
  have : i ≤ w.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hc)
  omega

lemma val_mem (r : ℚ) (w : ℕ →₀ ℕ) : val r w ∈ M r := by
  rw [val_apply]
  refine sum_mem fun n _ => ?_
  have := nsmul_mem (pow_mem_M r n) (w n)
  simpa using this

lemma exists_word {r x : ℚ} (hx : x ∈ M r) : ∃ w, val r w = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact ⟨Finsupp.single n 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by simp⟩

lemma int_sum {p q : ℕ} (hq : 0 < q) (b : ℕ → ℕ) : ∀ N, ∃ z : ℤ,
    (q : ℚ) ^ N * ∑ i ∈ range N, (b i : ℚ) * ((p : ℚ) / q) ^ i = z := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  intro N
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨q * z + q * b N * p ^ N, ?_⟩
    have h2 : (q : ℚ) ^ N * ((p : ℚ) / q) ^ N = p ^ N := by
      rw [← mul_pow, mul_div_cancel₀ _ hq']
    rw [sum_range_succ]
    push_cast
    rw [← hz, ← h2]; ring

lemma uniq_aux {p q : ℕ} (hc : p.Coprime q) (hp : 0 < p) (hpq : p < q) :
    ∀ (N : ℕ) (b c : ℕ → ℕ) (k : ℕ), (∀ i < N, c i < p) → (k = 0 ∨ q ≤ k) →
      ∑ i ∈ range N, (c i : ℚ) * ((p : ℚ) / q) ^ i
        = k + ∑ i ∈ range N, (b i : ℚ) * ((p : ℚ) / q) ^ i →
      k = 0 ∧ ∀ i < N, b i = c i := by
  have hq0 : 0 < q := by omega
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hp' : (p : ℚ) ≠ 0 := by positivity
  intro N
  induction N with
  | zero =>
    intro b c k _ _ h
    simp only [range_zero, sum_empty, add_zero] at h
    exact ⟨by exact_mod_cast h.symm, by simp⟩
  | succ N ih =>
    intro b c k hcp hk h
    obtain ⟨z1, hz1⟩ := int_sum (p := p) hq0 (fun i => c (i + 1)) N
    obtain ⟨z2, hz2⟩ := int_sum (p := p) hq0 (fun i => b (i + 1)) N
    have ih' := ih (fun i => b (i + 1)) (fun i => c (i + 1))
    rw [sum_range_succ', sum_range_succ'] at h
    have e : ∀ d : ℕ → ℕ, ∑ i ∈ range N, (d (i + 1) : ℚ) * ((p : ℚ) / q) ^ (i + 1)
        = (p : ℚ) / q * ∑ i ∈ range N, (d (i + 1) : ℚ) * ((p : ℚ) / q) ^ i := by
      intro d; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
    rw [e, e] at h
    generalize ∑ i ∈ range N, (c (i + 1) : ℚ) * ((p : ℚ) / q) ^ i = C at *
    generalize ∑ i ∈ range N, (b (i + 1) : ℚ) * ((p : ℚ) / q) ^ i = B at *
    simp only [pow_zero, mul_one] at h
    have h1 : (p : ℚ) * (C - B) = q * (k + b 0 - c 0) := by
      field_simp at h; linarith
    have h2 : (p : ℤ) * (z1 - z2) = (q : ℤ) ^ (N + 1) * (k + b 0 - c 0) := by
      have : (p : ℚ) * (z1 - z2) = (q : ℚ) ^ (N + 1) * (k + b 0 - c 0) := by
        rw [← hz1, ← hz2, pow_succ, mul_assoc, ← h1]; ring
      exact_mod_cast this
    have hcop : IsCoprime (p : ℤ) ((q : ℤ) ^ (N + 1)) :=
      (Nat.isCoprime_iff_coprime.2 hc).pow_right
    obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left ⟨_, h2.symm⟩
    have hc0 := hcp 0 (by omega)
    have hj0 : 0 ≤ j := by
      by_contra hneg
      have : (p : ℤ) * j ≤ p * (-1) := by
        apply mul_le_mul_of_nonneg_left <;> omega
      omega
    lift j to ℕ using hj0
    have hjQ : (k : ℚ) + b 0 - c 0 = p * j := by exact_mod_cast hj
    have h3 : C = ((q * j : ℕ) : ℚ) + B := by
      rw [hjQ] at h1
      have : (p : ℚ) * (C - B - q * j) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hp'
      push_cast; linarith
    obtain ⟨h4, h5⟩ := ih' (q * j) (fun i hi => hcp _ (by omega))
      (by rcases Nat.eq_zero_or_pos j with h | h
          · left; simp [h]
          · right; exact Nat.le_mul_of_pos_right _ h) h3
    have hj1 : j = 0 := by
      rcases Nat.mul_eq_zero.1 h4 with h | h <;> omega
    subst hj1
    simp only [Nat.cast_zero, mul_zero] at hj
    refine ⟨by omega, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => exact h5 i (by omega)

/-- Lemma 1(a): a word with all entries `< p` is the only word for its value. -/
lemma word_unique {p q : ℕ} (hc : p.Coprime q) (hp : 0 < p) (hpq : p < q) {b c : ℕ →₀ ℕ}
    (hcp : ∀ i, c i < p) (h : val ((p : ℚ) / q) b = val ((p : ℚ) / q) c) : b = c := by
  obtain ⟨N1, h1⟩ := exists_bound b
  obtain ⟨N2, h2⟩ := exists_bound c
  have h1' : ∀ i, max N1 N2 ≤ i → b i = 0 := fun i hi => h1 i (by omega)
  have h2' : ∀ i, max N1 N2 ≤ i → c i = 0 := fun i hi => h2 i (by omega)
  rw [val_eq_sum _ b _ h1', val_eq_sum _ c _ h2'] at h
  have := (uniq_aux hc hp hpq (max N1 N2) b c 0 (fun i _ => hcp i) (Or.inl rfl)
    (by simpa using h.symm)).2
  ext i
  by_cases hi : i < max N1 N2
  · exact this i hi
  · rw [h1' i (by omega), h2' i (by omega)]

/-- A multiset of nonzero elements of `M_r` has a word at least as long as its size. -/
lemma multiset_word {r : ℚ} (t : Multiset (M r)) (ht : ∀ a ∈ t, a ≠ 0) :
    ∃ w, val r w = (t.sum : M r) ∧ t.card ≤ w.degree := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨w, hw, hl⟩ := ih fun b hb => ht b (Multiset.mem_cons_of_mem hb)
    obtain ⟨v, hv⟩ := exists_word a.2
    have hv0 : v.degree ≠ 0 := by
      intro h0
      rw [Finsupp.degree_eq_zero_iff] at h0
      apply ht a (Multiset.mem_cons_self _ _)
      ext; rw [← hv, h0]; simp
    refine ⟨v + w, by simp [hw, hv], ?_⟩
    rw [map_add, Multiset.card_cons]; omega

/-- Elements with a small word have bounded length. -/
lemma length_bound {p q : ℕ} (hc : p.Coprime q) (hp : 0 < p) (hpq : p < q) {c : ℕ →₀ ℕ}
    (hcp : ∀ i, c i < p) (t : Multiset (M ((p : ℚ) / q))) (ht : ∀ a ∈ t, a ≠ 0)
    (z : M ((p : ℚ) / q)) (h : ((t.sum + z : M ((p : ℚ) / q)) : ℚ) = val ((p : ℚ) / q) c) :
    t.card ≤ c.degree := by
  obtain ⟨w, hw, hl⟩ := multiset_word t ht
  obtain ⟨v, hv⟩ := exists_word z.2
  have : w + v = c := word_unique hc hp hpq hcp (by rw [← h, map_add, hw, hv]; simp)
  rw [← this, map_add]; omega

/-- Lemma 1(b): `r^n` is an atom. -/
lemma pow_atom {p q : ℕ} (hc : p.Coprime q) (hp : 1 < p) (hpq : p < q) (n : ℕ)
    (y z : M ((p : ℚ) / q)) (h : ((y + z : M ((p : ℚ) / q)) : ℚ) = ((p : ℚ) / q) ^ n) :
    y = 0 ∨ z = 0 := by
  by_contra hcon
  push Not at hcon
  have := length_bound hc (by omega) hpq (c := Finsupp.single n 1)
    (fun i => by rw [Finsupp.single_apply]; split_ifs <;> omega) {y, z}
    (by simp [hcon.1, hcon.2]) 0 (by simpa using h)
  simp at this

lemma normal_aux {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : ∀ (N : ℕ) (w : ℕ →₀ ℕ),
    (∀ i, N ≤ i → w i = 0) → ∃ (c : ℕ →₀ ℕ) (a : ℕ), (∀ i, c i < p) ∧ (∀ i, N ≤ i → c i = 0) ∧
      val ((p : ℚ) / q) w = val ((p : ℚ) / q) c + a * ((p : ℚ) / q) ^ N := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  intro N
  induction N with
  | zero =>
    intro w hw
    have : w = 0 := by ext i; simpa using hw i (by omega)
    exact ⟨0, 0, by simp [hp], by simp, by simp [this]⟩
  | succ N ih =>
    intro w hw
    obtain ⟨c, a, h1, h2, h3⟩ := ih (w.erase N) fun i hi => by
      rcases eq_or_ne i N with rfl | hne
      · simp
      · rw [Finsupp.erase_ne hne]; exact hw i (by omega)
    refine ⟨c + Finsupp.single N ((a + w N) % p), q * ((a + w N) / p), fun i => ?_, fun i hi => ?_, ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; rw [h2 _ le_rfl, zero_add]; exact Nat.mod_lt _ hp
      · simpa using h1 i
    · rw [Finsupp.add_apply, Finsupp.single_apply, h2 i (by omega), ite_eq_right (by omega), add_zero]
    · have e : val ((p : ℚ) / q) w = val ((p : ℚ) / q) (w.erase N) + w N * ((p : ℚ) / q) ^ N := by
        conv_lhs => rw [← Finsupp.erase_add_single N w]
        simp
      have hd : ((a : ℚ) + w N) = p * ((a + w N) / p : ℕ) + ((a + w N) % p : ℕ) := by
        exact_mod_cast (Nat.div_add_mod (a + w N) p).symm
      rw [e, h3, map_add, val_single, pow_succ]
      push_cast
      have : (q : ℚ) * ((a + w N) / p : ℕ) * (((p : ℚ) / q) ^ N * ((p : ℚ) / q))
          = p * ((a + w N) / p : ℕ) * ((p : ℚ) / q) ^ N := by field_simp
      rw [this]
      linear_combination ((p : ℚ) / q) ^ N * hd

/-- Lemma 1(c), in the form used below. -/
lemma common_divisor {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (S : Finset (M ((p : ℚ) / q)))
    (hS : S.Nonempty) : ∃ d : M ((p : ℚ) / q), (∀ s ∈ S, ∃ t, s = d + t) ∧
      ∃ s ∈ S, ∃ c : ℕ →₀ ℕ, (∀ i, c i < p) ∧ (s : ℚ) = d + val ((p : ℚ) / q) c := by
  have h1 : ∀ s : M ((p : ℚ) / q), ∃ w N, val ((p : ℚ) / q) w = s ∧ ∀ i, N ≤ i → w i = 0 := by
    intro s
    obtain ⟨w, hw⟩ := exists_word s.2
    obtain ⟨N, hN⟩ := exists_bound w
    exact ⟨w, N, hw, hN⟩
  choose w N hw hN using h1
  have h2 := fun s : M ((p : ℚ) / q) => normal_aux hp hq (max (S.sup N) (N s)) (w s)
    fun i hi => hN s i (le_trans (le_max_right _ _) hi)
  have h2 : ∀ s ∈ S, ∃ (c : ℕ →₀ ℕ) (a : ℕ), (∀ i, c i < p) ∧
      (s : ℚ) = val ((p : ℚ) / q) c + a * ((p : ℚ) / q) ^ (S.sup N) := by
    intro s hs
    obtain ⟨c, a, h, _, h'⟩ := h2 s
    rw [max_eq_left (Finset.le_sup hs), hw] at h'
    exact ⟨c, a, h, h'⟩
  choose! c a hcp hs using h2
  obtain ⟨s0, hs0, hmin⟩ := S.exists_min_image a hS
  have hmem : ∀ n : ℕ, (n : ℚ) * ((p : ℚ) / q) ^ (S.sup N) ∈ M ((p : ℚ) / q) := fun n => by
    simpa using nsmul_mem (pow_mem_M ((p : ℚ) / q) (S.sup N)) n
  refine ⟨⟨_, hmem (a s0)⟩, fun s h => ?_, s0, hs0, c s0, hcp s0 hs0, ?_⟩
  · refine ⟨⟨_, add_mem (val_mem _ (c s)) (hmem (a s - a s0))⟩, ?_⟩
    ext
    simp only [AddSubmonoid.coe_add]
    rw [hs s h, Nat.cast_sub (hmin s h)]; ring
  · rw [hs s0 hs0]; exact add_comm _ _

/-- The subgroup `l^(m+1) ℤ_(l)`-like set: `x` times a power of `q` is an integer multiple of `l^(m+1)`. -/
def Hdiv (l m q : ℕ) : AddSubgroup ℚ where
  carrier := {x | ∃ (k : ℕ) (a : ℤ), (q : ℚ) ^ k * x = (l : ℚ) ^ (m + 1) * a}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, a, h⟩ ⟨k', a', h'⟩
    refine ⟨k + k', q ^ k' * a + q ^ k * a', ?_⟩
    push_cast
    linear_combination (q : ℚ) ^ k' * h + (q : ℚ) ^ k * h'
  neg_mem' := by
    rintro x ⟨k, a, h⟩
    refine ⟨k, -a, ?_⟩
    push_cast
    linear_combination -h

/-- Lemma 2. -/
lemma small_mem {p q l : ℕ} (hp : 0 < p) (hpq : p < q) (hl : l ∣ p) (m : ℕ) {x : ℚ}
    (hx : x ∈ M ((p : ℚ) / q)) : x < ((p : ℚ) / q) ^ m → x ∈ Hdiv l m q := by
  have hq : 0 < q := by omega
  have hr : 0 < (p : ℚ) / q := by positivity
  have hr1 : (p : ℚ) / q < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hpq
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    intro h
    have hn : m < n := (pow_lt_pow_iff_right_of_lt_one₀ hr hr1).1 h
    obtain ⟨a, ha⟩ : l ^ (m + 1) ∣ p ^ n :=
      (pow_dvd_pow l hn).trans (pow_dvd_pow_of_dvd hl n)
    refine ⟨n, a, ?_⟩
    rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast ha
  | zero => intro _; exact zero_mem _
  | add x y hx hy ihx ihy =>
    intro h
    have := M_nonneg hr hx
    have := M_nonneg hr hy
    exact add_mem (ihx (by linarith)) (ihy (by linarith))

lemma Hdiv_eq_zero {l m q e : ℕ} (hlq : l.Coprime q) (hq : 0 < q) {x : ℚ} (hx : x ∈ Hdiv l m q)
    {z : ℤ} (hz : (q : ℚ) ^ e * x = z) (h : |(q : ℚ) ^ e * x| < (l : ℚ) ^ (m + 1)) : x = 0 := by
  obtain ⟨k, a, ha⟩ := hx
  have h1 : (q : ℤ) ^ k * z = (l : ℤ) ^ (m + 1) * (a * q ^ e) := by
    have : (q : ℚ) ^ k * z = (l : ℚ) ^ (m + 1) * (a * q ^ e) := by
      rw [← hz]; linear_combination (q : ℚ) ^ e * ha
    exact_mod_cast this
  have hcop : IsCoprime ((l : ℤ) ^ (m + 1)) ((q : ℤ) ^ k) :=
    (Nat.isCoprime_iff_coprime.2 hlq).pow
  have hd := hcop.dvd_of_dvd_mul_left ⟨_, h1⟩
  rw [hz] at h
  have h0 : z = 0 := Int.eq_zero_of_abs_lt_dvd hd (by exact_mod_cast h)
  rw [h0] at hz
  have hq' : (q : ℚ) ^ e ≠ 0 := by positivity
  simpa [hq'] using hz

end BTQ42
