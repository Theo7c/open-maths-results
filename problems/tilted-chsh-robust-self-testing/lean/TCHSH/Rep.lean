import TCHSH.Packed
import TCHSH.Eval
/-! Signed coefficients stored with an offset, and correctness of the packed operations on them. -/
open Finset
namespace TCHSH

/-- packed number with digits `f` on the slots `A` -/
def pk (A : Finset ℕ) (f : ℕ → ℕ) : ℕ := ∑ m ∈ A, f m * 2 ^ (160 * m)

theorem pk_range {A : Finset ℕ} {N : ℕ} (hA : A ⊆ range N) (f : ℕ → ℕ) :
    pk A f = ∑ m ∈ range N, (if m ∈ A then f m else 0) * 2 ^ (160 * m) := by
  unfold pk; simp only [ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA]

theorem ite_lt {A : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ m ∈ A, f m < 2 ^ 160) (m : ℕ) : (if m ∈ A then f m else 0) < 2 ^ 160 := by
  split_ifs with h
  · exact hf m h
  · positivity

theorem pk_lt {A : Finset ℕ} {N : ℕ} (hA : A ⊆ range N) {f : ℕ → ℕ} (hf : ∀ m ∈ A, f m < 2 ^ 160) :
    pk A f < 2 ^ (160 * N) := by
  rw [pk_range hA]; exact pack_lt 160 _ N fun m _ => ite_lt hf m

theorem dig_pk {A : Finset ℕ} {N : ℕ} (hA : A ⊆ range N) {f : ℕ → ℕ} (hf : ∀ m ∈ A, f m < 2 ^ 160) {m : ℕ} (hm : m < N) :
    dig 160 (pk A f) m = if m ∈ A then f m else 0 := by
  rw [pk_range hA]; exact dig_pack 160 _ N (fun m _ => ite_lt hf m) hm

/-- numbers with the same slots are equal -/
theorem ext_dig {N P Q : ℕ} (hP : P < 2 ^ (160 * N)) (hQ : Q < 2 ^ (160 * N)) (h : ∀ m < N, dig 160 P m = dig 160 Q m) : P = Q := by
  rw [← pack_dig 160 N P hP, ← pack_dig 160 N Q hQ]
  exact sum_congr rfl fun m hm => by rw [h m (mem_range.mp hm)]

theorem exists_range (A : Finset ℕ) : ∃ N, A ⊆ range N := ⟨A.sup id + 1, fun m hm => by
  have := le_sup (f := id) hm; simp only [mem_range, id] at *; omega⟩

theorem land_pk {A : Finset ℕ} {f g : ℕ → ℕ} (hf : ∀ m ∈ A, f m < 2 ^ 160) (hg : ∀ m ∈ A, g m < 2 ^ 160) :
    pk A f &&& pk A g = pk A fun m => f m &&& g m := by
  obtain ⟨N, hA⟩ := exists_range A
  have h : ∀ m ∈ A, f m &&& g m < 2 ^ 160 := fun m hm => Nat.and_lt_two_pow _ (hg m hm)
  refine ext_dig (N := N) (Nat.and_lt_two_pow _ (pk_lt hA hg)) (pk_lt hA h) fun m hm => ?_
  rw [dig_land, dig_pk hA hf hm, dig_pk hA hg hm, dig_pk hA h hm]
  split_ifs <;> simp

/-- select the slots `B ⊆ A`, dividing each by `2^F` -/
theorem shift_land_pk {A B : Finset ℕ} (hBA : B ⊆ A) {F : ℕ} (hF : F ≤ 160) {f : ℕ → ℕ} (hf : ∀ m ∈ A, f m < 2 ^ 160) :
    (pk A f >>> F) &&& pk B (fun _ => 2 ^ (160 - F) - 1) = pk B fun m => f m / 2 ^ F := by
  obtain ⟨N, hA⟩ := exists_range A
  have hB := hBA.trans hA
  have h1 : ∀ m ∈ B, 2 ^ (160 - F) - 1 < 2 ^ 160 := fun m _ => by
    have : 2 ^ (160 - F) ≤ 2 ^ 160 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 0 < 2 ^ (160 - F) := by positivity
    omega
  have h2 : ∀ m ∈ B, f m / 2 ^ F < 2 ^ 160 := fun m hm => (Nat.div_le_self _ _).trans_lt (hf m (hBA hm))
  refine ext_dig (N := N) (Nat.and_lt_two_pow _ (pk_lt hB h1)) (pk_lt hB h2) fun m hm => ?_
  by_cases h : m ∈ B
  · rw [dig_shift_mask hF (by rw [dig_pk hB h1 hm]; simp [h]), dig_pk hA hf hm, dig_pk hB h2 hm]
    simp [h, hBA h]
  · rw [dig_mask_zero (by rw [dig_pk hB h1 hm]; simp [h]), dig_pk hB h2 hm]; simp [h]

theorem mod_pk {A : Finset ℕ} {f : ℕ → ℕ} (h : ∑ m ∈ A, f m < 2 ^ 160 - 1) : pk A f % (2 ^ 160 - 1) = ∑ m ∈ A, f m := by
  have key : pk A f ≡ ∑ m ∈ A, f m [MOD 2 ^ 160 - 1] := by
    apply Nat.ModEq.sum; intro m _
    have h1 : 2 ^ 160 ≡ 1 [MOD 2 ^ 160 - 1] := by decide
    have h2 := (h1.pow m).mul_left (f m)
    rw [← pow_mul, one_pow, mul_one] at h2; exact h2
  rw [key, Nat.mod_eq_of_lt h]

/-- `U` stores the signed coefficients `c` on the slots `A`, each with offset `2^159` -/
structure Rep (A : Finset ℕ) (U : ℕ) (c : ℕ → ℤ) : Prop where
  lo : ∀ m ∈ A, -2 ^ 159 ≤ c m
  hi : ∀ m ∈ A, c m < 2 ^ 159
  eq : (U : ℤ) = ∑ m ∈ A, (c m + 2 ^ 159) * 2 ^ (160 * m)

/-- the offset itself -/
def off (A : Finset ℕ) : ℕ := pk A fun _ => 2 ^ 159

theorem off_cast (A : Finset ℕ) : (off A : ℤ) = ∑ m ∈ A, 2 ^ 159 * 2 ^ (160 * m) := by simp [off, pk]

theorem Rep.nat {A : Finset ℕ} {U : ℕ} {c : ℕ → ℤ} (h : Rep A U c) :
    U = pk A fun m => (c m + 2 ^ 159).toNat := by
  zify; rw [h.eq]; unfold pk; push_cast
  exact sum_congr rfl fun m hm => by rw [Int.toNat_of_nonneg (by linarith [h.lo m hm])]

theorem Rep.lt {A : Finset ℕ} {U : ℕ} {c : ℕ → ℤ} (h : Rep A U c) : ∀ m ∈ A, (c m + 2 ^ 159).toNat < 2 ^ 160 := fun m hm => by
  have := h.lo m hm; have := h.hi m hm; omega

theorem rep_of_int {A : Finset ℕ} {U : ℕ} {V : ℤ} {c : ℕ → ℤ} (hU : (U : ℤ) = V) (hb : ∀ m ∈ A, |c m| < 2 ^ 159)
    (h : V = ∑ m ∈ A, (c m + 2 ^ 159) * 2 ^ (160 * m)) : Rep A U c :=
  ⟨fun m hm => (abs_lt.mp (hb m hm)).1.le, fun m hm => (abs_lt.mp (hb m hm)).2, hU.trans h⟩

/-- a natural subtraction that comes out as a packed number did not underflow -/
theorem sub_cast_of {P Q : ℕ} {A : Finset ℕ} {c : ℕ → ℤ} (hb : ∀ m ∈ A, |c m| < 2 ^ 159)
    (h : (P : ℤ) - Q = ∑ m ∈ A, (c m + 2 ^ 159) * 2 ^ (160 * m)) : Rep A (P - Q) c := by
  have h0 : 0 ≤ (P : ℤ) - Q := by
    rw [h]; exact sum_nonneg fun m hm => mul_nonneg (by linarith [(abs_lt.mp (hb m hm)).1]) (by positivity)
  exact rep_of_int (by rw [Nat.cast_sub (by omega)]) hb h

theorem rep_add {A : Finset ℕ} {U V : ℕ} {c d : ℕ → ℤ} (h : Rep A U c) (h' : Rep A V d) (hb : ∀ m ∈ A, |c m + d m| < 2 ^ 159) :
    Rep A (U + V - off A) fun m => c m + d m := by
  refine sub_cast_of hb ?_
  push_cast; rw [h.eq, h'.eq, off_cast, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

theorem rep_sub {A : Finset ℕ} {U V : ℕ} {c d : ℕ → ℤ} (h : Rep A U c) (h' : Rep A V d) (hb : ∀ m ∈ A, |c m - d m| < 2 ^ 159) :
    Rep A (U + off A - V) fun m => c m - d m := by
  refine sub_cast_of hb ?_
  push_cast; rw [h.eq, h'.eq, off_cast, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

theorem rep_scale {A : Finset ℕ} {U k : ℕ} {c : ℕ → ℤ} (h : Rep A U c) (hb : ∀ m ∈ A, |c m * k| < 2 ^ 159) :
    Rep A (U * k + off A - off A * k) fun m => c m * k := by
  refine sub_cast_of hb ?_
  push_cast; rw [h.eq, off_cast, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

/-- **sum of the sizes of the coefficients**, as the checker computes it -/
theorem asum_eq {A : Finset ℕ} {U : ℕ} {c : ℕ → ℤ} (h : Rep A U c) (hs : ∑ m ∈ A, (c m).natAbs < 2 ^ 160 - 1) :
    (2 * (U &&& ((U &&& off A) - ((U &&& off A) >>> 159))) + off A - U) % (2 ^ 160 - 1) = ∑ m ∈ A, (c m).natAbs := by
  have hH : ∀ m ∈ A, (2 : ℕ) ^ 159 < 2 ^ 160 := fun _ _ => by norm_num
  have e1 : U &&& off A = pk A fun m => if 0 ≤ c m then 2 ^ 159 else 0 := by
    conv_lhs => rw [h.nat]
    rw [off, land_pk h.lt hH]
    refine sum_congr rfl fun m hm => ?_
    congr 1
    beta_reduce
    have h1 := h.lo m hm; have h2 := h.hi m hm
    rw [Nat.and_two_pow]
    by_cases h0 : 0 ≤ c m
    · have : (c m + 2 ^ 159).toNat = 2 ^ 159 + (c m).toNat := by omega
      rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (by omega)]; simp [h0]
    · rw [Nat.testBit_eq_false_of_lt (by omega)]; simp [h0]
  have e2 : (U &&& off A) >>> 159 = pk A fun m => if 0 ≤ c m then 1 else 0 := by
    rw [e1, Nat.shiftRight_eq_div_pow]
    have : (pk A fun m => if 0 ≤ c m then 2 ^ 159 else 0) = (pk A fun m => if 0 ≤ c m then 1 else 0) * 2 ^ 159 := by
      unfold pk; rw [sum_mul]; exact sum_congr rfl fun m _ => by beta_reduce; split_ifs <;> ring
    rw [this, Nat.mul_div_cancel _ (by positivity)]
  have e3 : (U &&& off A) - ((U &&& off A) >>> 159) = pk A fun m => if 0 ≤ c m then 2 ^ 159 - 1 else 0 := by
    rw [e2, e1]
    apply Nat.sub_eq_of_eq_add
    unfold pk; rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => by
      beta_reduce; rw [← add_mul]; congr 1; split_ifs <;> norm_num
  have e4 : U &&& ((U &&& off A) - ((U &&& off A) >>> 159)) = pk A fun m => (c m).toNat := by
    rw [e3]; conv_lhs => rw [h.nat]
    rw [land_pk h.lt fun m _ => by split_ifs <;> norm_num]
    refine sum_congr rfl fun m hm => ?_
    congr 1
    have h1 := h.lo m hm; have h2 := h.hi m hm
    by_cases h0 : 0 ≤ c m
    · simp only [h0, ite_true]; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    · simp only [h0, ite_false, Nat.and_zero]; omega
  have e5 : 2 * (U &&& ((U &&& off A) - ((U &&& off A) >>> 159))) + off A - U = pk A fun m => (c m).natAbs := by
    rw [e4]
    apply Nat.sub_eq_of_eq_add
    conv_rhs => rw [h.nat]
    unfold off pk; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have h1 := h.lo m hm
    have : 2 * (c m).toNat + 2 ^ 159 = (c m).natAbs + (c m + 2 ^ 159).toNat := by omega
    rw [← mul_assoc, ← add_mul, ← add_mul, this]
  rw [e5, mod_pk hs]

/-- **rounding**: keep the slots `B` and divide by `2^60`, rounding down -/
theorem rep_round {A B : Finset ℕ} (hBA : B ⊆ A) {V : ℕ} {c : ℕ → ℤ} (h : Rep A V c) :
    Rep B (((V >>> 60) &&& pk B fun _ => 2 ^ 100 - 1) + pk B fun _ => 2 ^ 159 - 2 ^ 99) fun m => c m / 2 ^ 60 := by
  have e : (V >>> 60) &&& (pk B fun _ => 2 ^ 100 - 1) = pk B fun m => (c m + 2 ^ 159).toNat / 2 ^ 60 := by
    conv_lhs => rw [h.nat]
    exact shift_land_pk hBA (F := 60) (by norm_num) h.lt
  refine ⟨fun m hm => ?_, fun m hm => ?_, ?_⟩
  · have := h.lo m (hBA hm); omega
  · have := h.hi m (hBA hm); omega
  · rw [e]; unfold pk; rw [← sum_add_distrib]; push_cast
    refine sum_congr rfl fun m hm => ?_
    have h1 := h.lo m (hBA hm)
    have : (((c m + 2 ^ 159).toNat / 2 ^ 60 : ℕ) : ℤ) = c m / 2 ^ 60 + 2 ^ 99 := by omega
    push_cast at this; rw [← add_mul, this]; ring

/-- **selecting** the slots `B`, offsets included -/
theorem rep_select {A B : Finset ℕ} (hBA : B ⊆ A) {V : ℕ} {c : ℕ → ℤ} (h : Rep A V c) :
    Rep B (V &&& pk B fun _ => 2 ^ 160 - 1) c := by
  have e : V &&& (pk B fun _ => 2 ^ 160 - 1) = pk B fun m => (c m + 2 ^ 159).toNat := by
    conv_lhs => rw [h.nat]
    have := shift_land_pk hBA (F := 0) (by norm_num) h.lt
    simpa using this
  refine ⟨fun m hm => h.lo m (hBA hm), fun m hm => h.hi m (hBA hm), ?_⟩
  rw [e]; unfold pk; push_cast
  exact sum_congr rfl fun m hm => by rw [Int.toNat_of_nonneg (by linarith [h.lo m (hBA hm)])]

/-- coefficient `m` of a product -/
def cv (A : Finset ℕ) (c d : ℕ → ℤ) (m : ℕ) : ℤ := ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 + x.2 = m), c x.1 * d x.2

theorem fiber' {A B : Finset ℕ} (hAB : ∀ i ∈ A, ∀ j ∈ A, i + j ∈ B) {R : Type*} [AddCommMonoid R] (f : ℕ × ℕ → R) :
    ∑ m ∈ B, ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 + x.2 = m), f x = ∑ x ∈ A ×ˢ A, f x :=
  sum_fiberwise_of_maps_to (fun x hx => hAB _ (mem_product.mp hx).1 _ (mem_product.mp hx).2) f

theorem sum_cv_le {A B : Finset ℕ} (hAB : ∀ i ∈ A, ∀ j ∈ A, i + j ∈ B) (c d : ℕ → ℤ) :
    ∑ m ∈ B, |cv A c d m| ≤ (∑ m ∈ A, |c m|) * ∑ m ∈ A, |d m| := by
  rw [sum_mul_sum, ← sum_product', ← fiber' hAB]
  refine sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_mul _ _).le)

/-- **multiplication** of offset-packed numbers -/
theorem rep_mul {A B : Finset ℕ} (hAB : ∀ i ∈ A, ∀ j ∈ A, i + j ∈ B) {U V : ℕ} {c d : ℕ → ℤ} (h : Rep A U c) (h' : Rep A V d)
    (hs : (∑ m ∈ A, |c m|) * ∑ m ∈ A, |d m| < 2 ^ 159) :
    Rep B (U * V + (off A * off A + off B) - off A * (U + V)) (cv A c d) := by
  refine sub_cast_of (fun m hm => ?_) ?_
  · exact ((single_le_sum (f := fun m => |cv A c d m|) (fun _ _ => abs_nonneg _) hm).trans (sum_cv_le hAB c d)).trans_lt hs
  · have e : ∑ m ∈ B, cv A c d m * 2 ^ (160 * m) = (∑ m ∈ A, c m * 2 ^ (160 * m)) * ∑ m ∈ A, d m * 2 ^ (160 * m) := by
      rw [sum_mul_sum, ← sum_product', ← fiber' hAB]
      refine sum_congr rfl fun m _ => ?_
      rw [cv, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [← (mem_filter.mp hx).2, mul_add, pow_add]; ring
    have s1 : ∀ (S : Finset ℕ) (f : ℕ → ℤ), ∑ m ∈ S, (f m + 2 ^ 159) * 2 ^ (160 * m) = ∑ m ∈ S, f m * 2 ^ (160 * m) + off S := by
      intro S f; rw [off_cast, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
    rw [s1 B (cv A c d), e]; push_cast; rw [h.eq, h'.eq, s1 A c, s1 A d]; ring

/-- the real polynomial with coefficients `c` -/
noncomputable def ev (A : Finset ℕ) (z : ℕ → ℝ) (c : ℕ → ℤ) : ℝ := ∑ m ∈ A, (c m : ℝ) * z m

theorem ev_mul {A B : Finset ℕ} (hAB : ∀ i ∈ A, ∀ j ∈ A, i + j ∈ B) {z : ℕ → ℝ}
    (hz : ∀ i ∈ A, ∀ j ∈ A, z (i + j) = z i * z j) (c d : ℕ → ℤ) : ev B z (cv A c d) = ev A z c * ev A z d := by
  unfold ev; rw [sum_mul_sum, ← sum_product', ← fiber' hAB]
  refine sum_congr rfl fun m _ => ?_
  rw [cv, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, hs⟩ := mem_filter.mp hx
  rw [← hs, hz _ (mem_product.mp hx1).1 _ (mem_product.mp hx1).2]; push_cast; ring

theorem abs_ev_le {A : Finset ℕ} {z : ℕ → ℝ} (hz : ∀ m ∈ A, |z m| ≤ 1) (c : ℕ → ℤ) : |ev A z c| ≤ ∑ m ∈ A, |(c m : ℝ)| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hz m hm)

/-- **error of rounding and truncating** -/
theorem ev_round {A B : Finset ℕ} (hBA : B ⊆ A) {z : ℕ → ℝ} (hz : ∀ m ∈ A, |z m| ≤ 1) (c : ℕ → ℤ) :
    |ev A z c / 2 ^ 60 - ev B z (fun m => c m / 2 ^ 60)| ≤ (∑ m ∈ A \ B, |(c m : ℝ)|) / 2 ^ 60 + B.card := by
  have h1 : ev A z c = ev (A \ B) z c + ev B z c := (sum_sdiff hBA).symm
  have h2 : |ev B z c / 2 ^ 60 - ev B z (fun m => c m / 2 ^ 60)| ≤ (B.card : ℝ) := by
    unfold ev; rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun m hm => ?_
    have e : (c m : ℝ) * z m / 2 ^ 60 - ((c m / 2 ^ 60 : ℤ) : ℝ) * z m = ((c m : ℝ) / 2 ^ 60 - ((c m / 2 ^ 60 : ℤ) : ℝ)) * z m := by ring
    have h3 : 2 ^ 60 * (c m / 2 ^ 60) ≤ c m := by omega
    have h4 : c m ≤ 2 ^ 60 * (c m / 2 ^ 60) + 2 ^ 60 := by omega
    have h3' : (2 : ℝ) ^ 60 * ((c m / 2 ^ 60 : ℤ) : ℝ) ≤ c m := by exact_mod_cast h3
    have h4' : (c m : ℝ) ≤ 2 ^ 60 * ((c m / 2 ^ 60 : ℤ) : ℝ) + 2 ^ 60 := by exact_mod_cast h4
    rw [e, abs_mul, Nat.cast_one, ← one_mul (1 : ℝ)]
    refine mul_le_mul ?_ (hz m (hBA hm)) (abs_nonneg _) zero_le_one
    rw [abs_le]; constructor
    · rw [neg_le_sub_iff_le_add]; rw [← sub_nonneg]; have : (0:ℝ) ≤ (c m : ℝ) / 2 ^ 60 - ((c m / 2 ^ 60 : ℤ) : ℝ) := by
        rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have h3 : |ev (A \ B) z c / 2 ^ 60| ≤ (∑ m ∈ A \ B, |(c m : ℝ)|) / 2 ^ 60 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
    have := abs_ev_le (A := A \ B) (z := z) (fun m hm => hz m (sdiff_subset hm)) c
    gcongr
  rw [h1, add_div, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add h3 h2)
end TCHSH
#print axioms TCHSH.rep_mul
#print axioms TCHSH.asum_eq
#print axioms TCHSH.rep_round
#print axioms TCHSH.ev_round
