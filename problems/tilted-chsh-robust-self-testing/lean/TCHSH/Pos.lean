import TCHSH.Ops
/-! Correctness of the positivity check (Bernstein coefficients). -/
open Finset
namespace TCHSH
open Eval

theorem forceI_eq {A : Type} (n : ℤ) (k : ℤ → A) : forceI n k = k n := by cases n <;> simp only [forceI, force_eq]
theorem forceL_eq {A : Type} (l : List ℤ) (k : List ℤ → A) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [forceL, forceI_eq, ih]
theorem forceLL_eq {A : Type} (l : List (List ℤ)) (k : List (List ℤ) → A) : forceLL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [forceLL, forceL_eq, ih]

/-- weighted sum of a list -/
def phi (w : ℕ → ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a * w 0 + phi (fun n => w (n + 1)) l

theorem phi_zip (a : ℤ) : ∀ (u v : List ℤ) (w : ℕ → ℝ), u.length = v.length →
    phi w (List.zipWith (fun x y => x + a * y) u v) = phi w u + a * phi w v := by
  intro u
  induction u with
  | nil => intro v w h; cases v <;> simp_all [phi]
  | cons x u ih =>
    intro v w h
    cases v with
    | nil => simp at h
    | cons y v =>
      simp only [List.zipWith_cons_cons, phi]
      rw [ih v _ (by simpa using h)]; push_cast; ring

theorem phi_zero (N : ℕ) : ∀ w, phi w (List.replicate N 0) = 0 := by
  induction N with
  | zero => intro w; rfl
  | succ N ih => intro w; simp [List.replicate_succ, phi, ih]

theorem phi_congr (y : ℝ) : ∀ (l : List ℤ) (w w' : ℕ → ℝ), (∀ i < l.length, w i = y * w' i) → phi w l = y * phi w' l := by
  intro l
  induction l with
  | nil => intro w w' _; simp [phi]
  | cons a l ih =>
    intro w w' h
    simp only [phi]
    rw [ih _ (fun n => w' (n + 1)) (fun i hi => h (i + 1) (by simpa using hi)), h 0 (by simp)]; ring

theorem phi_split (n : ℕ) : ∀ (l : List ℤ) (w : ℕ → ℝ), phi w l = phi w (l.take n) + phi (fun i => w (i + n)) (l.drop n) := by
  induction n with
  | zero => intro l w; simp [phi]
  | succ n ih =>
    intro l w
    cases l with
    | nil => simp [phi]
    | cons a l => simp only [List.take_succ_cons, List.drop_succ_cons, phi]; rw [ih l]; simp only [add_assoc, add_comm 1 n]

theorem linF_ok {p : List ℤ → Bool} {N : ℕ} (w : ℕ → ℝ) : ∀ (as : List ℤ) (vs : List (List ℤ)) (acc : List ℤ), acc.length = N →
    (∀ v ∈ vs, v.length = N) → linF p as vs acc = true →
    ∃ u, u.length = N ∧ p u = true ∧ phi w u = phi w acc + (List.zipWith (fun (a : ℤ) v => (a : ℝ) * phi w v) as vs).sum := by
  intro as
  induction as with
  | nil => intro vs acc h1 _ h; exact ⟨acc, h1, by simpa [linF] using h, by simp⟩
  | cons a as ih =>
    intro vs acc h1 h2 h
    cases vs with
    | nil => exact ⟨acc, h1, by simpa [linF] using h, by simp⟩
    | cons v vs =>
      simp only [linF, forceL_eq] at h
      have hv := h2 v List.mem_cons_self
      obtain ⟨u, h3, h4, h5⟩ := ih vs _ (by simp [h1, hv]) (fun v hv => h2 v (List.mem_cons_of_mem _ hv)) h
      refine ⟨u, h3, h4, ?_⟩
      rw [h5, phi_zip a acc v w (h1.trans hv.symm)]; simp only [List.zipWith_cons_cons, List.sum_cons]; ring

theorem allRows_iff {p : List ℤ → Bool} {z : List ℤ} {T : List (List ℤ)} : ∀ {R : List (List ℤ)}, allRows p z T R = true →
    ∀ r ∈ R, linF p r T z = true := by
  intro R
  induction R with
  | nil => intro _ r hr; simp at hr
  | cons r R ih =>
    intro h s hs
    unfold allRows at h
    cases h1 : linF p r T z
    · rw [h1] at h; simp at h
    · rw [h1] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h1
      · exact ih h s hs

/-- a polynomial of degree 6 whose Bernstein coefficients are all at least `β` is at least `β` on `[-1,1]` -/
theorem bern {p : List ℤ → Bool} {N : ℕ} {T0 T1 T2 T3 T4 T5 T6 : List ℤ} (hT : ∀ v ∈ [T0, T1, T2, T3, T4, T5, T6], v.length = N)
    {w : ℕ → ℝ} {x β : ℝ} (hx : |x| ≤ 1) (Q : ∀ v : List ℤ, v.length = N → p v = true → β ≤ phi w v)
    (h : allRows p (List.replicate N 0) [T0, T1, T2, T3, T4, T5, T6] bmat = true) :
    β ≤ 60 * (phi w T0 + x * phi w T1 + x ^ 2 * phi w T2 + x ^ 3 * phi w T3 + x ^ 4 * phi w T4 + x ^ 5 * phi w T5 + x ^ 6 * phi w T6) := by
  have row : ∀ r ∈ bmat, β ≤ (List.zipWith (fun (a : ℤ) v => (a : ℝ) * phi w v) r [T0, T1, T2, T3, T4, T5, T6]).sum := by
    intro r hr
    obtain ⟨u, h1, h2, h3⟩ := linF_ok w r _ _ (by simp) hT (allRows_iff h r hr)
    have := Q u h1 h2; rwa [h3, phi_zero, zero_add] at this
  have r0 := row [60, -60, 60, -60, 60, -60, 60] (by simp [bmat])
  have r1 := row [60, -40, 20, 0, -20, 40, -60] (by simp [bmat])
  have r2 := row [60, -20, -4, 12, -4, -20, 60] (by simp [bmat])
  have r3 := row [60, 0, -12, 0, 12, 0, -60] (by simp [bmat])
  have r4 := row [60, 20, -4, -12, -4, 20, 60] (by simp [bmat])
  have r5 := row [60, 40, 20, 0, -20, -40, -60] (by simp [bmat])
  have r6 := row [60, 60, 60, 60, 60, 60, 60] (by simp [bmat])
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil] at r0 r1 r2 r3 r4 r5 r6
  push_cast at r0 r1 r2 r3 r4 r5 r6
  generalize phi w T0 = a0 at *; generalize phi w T1 = a1 at *; generalize phi w T2 = a2 at *; generalize phi w T3 = a3 at *
  generalize phi w T4 = a4 at *; generalize phi w T5 = a5 at *; generalize phi w T6 = a6 at *
  rw [abs_le] at hx
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + x) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - x) / 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; linarith [hx.1]
  have v0 : 0 ≤ v := by rw [hv]; linarith [hx.2]
  have s0 := mul_nonneg (by positivity : 0 ≤ v ^ 6) (sub_nonneg.mpr r0)
  have s1 := mul_nonneg (by positivity : 0 ≤ 6 * v ^ 5 * u) (sub_nonneg.mpr r1)
  have s2 := mul_nonneg (by positivity : 0 ≤ 15 * v ^ 4 * u ^ 2) (sub_nonneg.mpr r2)
  have s3 := mul_nonneg (by positivity : 0 ≤ 20 * v ^ 3 * u ^ 3) (sub_nonneg.mpr r3)
  have s4 := mul_nonneg (by positivity : 0 ≤ 15 * v ^ 2 * u ^ 4) (sub_nonneg.mpr r4)
  have s5 := mul_nonneg (by positivity : 0 ≤ 6 * v * u ^ 5) (sub_nonneg.mpr r5)
  have s6 := mul_nonneg (by positivity : 0 ≤ u ^ 6) (sub_nonneg.mpr r6)
  have s := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg s0 s1) s2) s3) s4) s5) s6
  rw [← sub_nonneg]
  refine s.trans_eq ?_
  rw [hu, hv]; ring

/-- third level -/
theorem lvl3 {b : ℕ} {v : List ℤ} (hv : v.length = 7) {t : ℝ} (ht : |t| ≤ 1)
    (h : allRows (big (b : ℤ)) [0] (v.map fun x => [x]) bmat = true) : (b : ℝ) / 60 ≤ phi (fun k => t ^ k) v := by
  match v, hv with
  | [a0, a1, a2, a3, a4, a5, a6], _ =>
    have := bern (N := 1) (w := fun _ => 1) (β := (b : ℝ)) (by simp) ht (fun u hu hb => by
      match u, hu with
      | [.ofNat n], _ =>
        have h1 : Nat.ble b n = true := by
          cases h2 : Nat.ble b n
          · simp only [big, Int.toNat_natCast, h2] at hb; simp at hb
          · rfl
        have h1 := Nat.le_of_ble_eq_true h1
        simp only [phi, Int.ofNat_eq_natCast, Int.cast_natCast]
        have : (b : ℝ) ≤ n := by exact_mod_cast h1
        linarith
      | [.negSucc n], _ => simp [big] at hb) h
    simp only [phi] at this ⊢; norm_num at this ⊢; linarith

/-- second level -/
theorem lvl2 {b : ℕ} {v : List ℤ} (hv : v.length = 49) {y t : ℝ} (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (h : allRows (fun v => forceLL (v.map fun x => [x]) fun T => allRows (big (b : ℤ)) [0] T bmat) z7 (chunks 7 v) bmat = true) :
    (b : ℝ) / 3600 ≤ phi (fun n => y ^ (n / 7) * t ^ (n % 7)) v := by
  have := bern (N := 7) (w := fun k => t ^ k) (β := (b : ℝ) / 60) (by simp [hv]) hy (fun u hu hb => by
    rw [forceLL_eq] at hb; exact lvl3 hu ht hb) h
  have part : ∀ (j : ℕ) (l : List ℤ), l.length = 7 → phi (fun i => y ^ ((i + 7 * j) / 7) * t ^ ((i + 7 * j) % 7)) l = y ^ j * phi (fun k => t ^ k) l := by
    intro j l hl
    refine phi_congr _ l _ _ fun i hi => ?_
    rw [hl] at hi
    rw [show (i + 7 * j) / 7 = j by omega, show (i + 7 * j) % 7 = i by omega]
  have p0 := part 0 (v.take 7) (by simp [hv])
  have p1 := part 1 ((v.drop 7).take 7) (by simp [hv])
  have p2 := part 2 (((v.drop 7).drop 7).take 7) (by simp [hv])
  have p3 := part 3 ((((v.drop 7).drop 7).drop 7).take 7) (by simp [hv])
  have p4 := part 4 (((((v.drop 7).drop 7).drop 7).drop 7).take 7) (by simp [hv])
  have p5 := part 5 ((((((v.drop 7).drop 7).drop 7).drop 7).drop 7).take 7) (by simp [hv])
  have p6 := part 6 (((((((v.drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).take 7) (by simp [hv])
  have e : (((((((v.drop 7).drop 7).drop 7).drop 7).drop 7).drop 7).drop 7) = [] := List.eq_nil_of_length_eq_zero (by simp [hv])
  rw [phi_split 7 v, phi_split 7 (v.drop 7), phi_split 7 ((v.drop 7).drop 7), phi_split 7 (((v.drop 7).drop 7).drop 7),
    phi_split 7 ((((v.drop 7).drop 7).drop 7).drop 7), phi_split 7 (((((v.drop 7).drop 7).drop 7).drop 7).drop 7),
    phi_split 7 ((((((v.drop 7).drop 7).drop 7).drop 7).drop 7).drop 7), e]
  simp only [add_assoc, Nat.reduceMul, Nat.reduceAdd, add_zero] at p0 p1 p2 p3 p4 p5 p6 ⊢
  rw [p0, p1, p2, p3, p4, p5, p6]
  simp only [phi, add_zero, pow_zero, pow_one, one_mul]
  linarith

theorem K6_eq : K6 = ((range 7 ×ˢ range 7 ×ˢ range 7).filter fun p => p.1 + p.2.1 + p.2.2 ≤ 6).image slotOf := by decide +kernel

theorem coef_eq {U : ℕ} {f : ℕ → ℤ} (h : Rep K6 U f) {i j k : ℕ} (hi : i < 7) (hj : j < 7) (hk : k < 7) :
    coef U i j k = if i + j + k ≤ 6 then f (slotOf (i, j, k)) else 0 := by
  unfold coef
  split_ifs with h1
  · rw [show Nat.ble (Nat.add (Nat.add i j) k) 6 = true from Nat.ble_eq_true_of_le h1]
    have hm : slotOf (i, j, k) ∈ K6 := by
      rw [K6_eq]; exact mem_image_of_mem _ (by simp [hi, hj, hk, h1])
    change Int.subNatNat (Nat.land (Nat.shiftRight U (160 * slotOf (i, j, k))) S) Eval.H = _
    generalize slotOf (i, j, k) = m at *
    obtain ⟨N, hN⟩ := exists_range K6
    have h2 := dig_pk hN h.lt (mem_range.mp (hN hm))
    rw [← h.nat, if_pos hm] at h2
    have h3 : Nat.land (Nat.shiftRight U (160 * m)) S = dig 160 U m := by
      rw [S_eq]; unfold dig; rw [← Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ _
    rw [h3, h2, H_eq, Int.subNatNat_eq_coe, Int.toNat_of_nonneg (by linarith [h.lo m hm])]
    push_cast; ring
  · cases h2 : Nat.ble (Nat.add (Nat.add i j) k) 6
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h2) h1

theorem ev_eq {U : ℕ} {f : ℕ → ℤ} (h : Rep K6 U f) (x y t : ℝ) :
    ev K6 (mono x y t) f = ∑ i ∈ range 7, ∑ j ∈ range 7, ∑ k ∈ range 7, (coef U i j k : ℝ) * (x ^ i * y ^ j * t ^ k) := by
  unfold ev; rw [K6_eq, sum_image, sum_filter, sum_product]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_product]
    refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    rw [mem_range] at hi hj hk
    rw [coef_eq h hi hj hk]
    dsimp only
    split_ifs
    · congr 1; unfold mono slotOf; dsimp only
      rw [show ((i * 14 + j) * 14 + k) / 196 = i by omega, show ((i * 14 + j) * 14 + k) / 14 % 14 = j by omega,
        show ((i * 14 + j) * 14 + k) % 14 = k by omega]
    · simp
  · rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' e
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, slotOf] at *
    ext <;> simp only <;> omega

theorem phi_row (g : ℕ → ℕ → ℤ) (y t : ℝ) : phi (fun n => y ^ (n / 7) * t ^ (n % 7)) ((List.range 7).flatMap fun j => (List.range 7).map fun k => g j k)
    = ∑ j ∈ range 7, ∑ k ∈ range 7, (g j k : ℝ) * (y ^ j * t ^ k) := by
  simp only [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, phi, sum_range_succ, range_zero, sum_empty, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]
  ring

theorem positive_ok {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) {r : TM} {V : ℝ} (h : Good K6 (mono x y t) r V)
    (hp : positive r = true) : 0 < V := by
  obtain ⟨-, f, hf, -, he⟩ := h
  unfold positive at hp; simp only [forceLL_eq, force_eq] at hp
  have h1 := bern (N := 49) (w := fun n => y ^ (n / 7) * t ^ (n % 7)) (β := ((216000 * r.e + 1 : ℕ) : ℝ) / 3600) (x := x)
    (T0 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 0 j k)
    (T1 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 1 j k)
    (T2 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 2 j k)
    (T3 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 3 j k)
    (T4 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 4 j k)
    (T5 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 5 j k)
    (T6 := (List.range 7).flatMap fun j => (List.range 7).map fun k => coef r.U 6 j k)
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    hx (fun v hv hb => lvl2 hv hy ht (by simp only [forceLL_eq] at hb ⊢; exact hb)) hp
  simp only [phi_row] at h1
  have h2 : ev K6 (mono x y t) f = (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 0 j k : ℝ) * (y ^ j * t ^ k))
      + x * (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 1 j k : ℝ) * (y ^ j * t ^ k))
      + x ^ 2 * (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 2 j k : ℝ) * (y ^ j * t ^ k))
      + x ^ 3 * (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 3 j k : ℝ) * (y ^ j * t ^ k))
      + x ^ 4 * (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 4 j k : ℝ) * (y ^ j * t ^ k))
      + x ^ 5 * (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 5 j k : ℝ) * (y ^ j * t ^ k))
      + x ^ 6 * (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U 6 j k : ℝ) * (y ^ j * t ^ k)) := by
    rw [ev_eq hf, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    have e : ∀ i, (∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U i j k : ℝ) * (x ^ i * y ^ j * t ^ k))
        = x ^ i * ∑ j ∈ range 7, ∑ k ∈ range 7, (coef r.U i j k : ℝ) * (y ^ j * t ^ k) := fun i => by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, pow_zero, pow_one, one_mul]
  rw [← h2] at h1
  push_cast at h1
  have h3 := (abs_le.mp he).1
  have h4 : 0 < V * 2 ^ 60 := by linarith
  exact pos_of_mul_pos_left h4 (by positivity)
end TCHSH
#print axioms TCHSH.positive_ok
