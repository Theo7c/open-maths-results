import TCHSH.Slots
/-! Correctness of the checker's basic operations: every result is a polynomial that is within the stated error of the true value. -/
open Finset
namespace TCHSH
open Eval

theorem need_iff {b k : Bool} (h : need b k = true) : b = true ∧ k = true := by cases b <;> simp_all [need]

/-- what the proofs need to know about the slots `K ⊆ L` and the monomial values `z` -/
structure Geo (K L : Finset ℕ) (z : ℕ → ℝ) : Prop where
  sub : K ⊆ L
  card : K.card = 84
  add : ∀ i ∈ K, ∀ j ∈ K, i + j ∈ L
  le : ∀ m ∈ L, |z m| ≤ 1
  mul : ∀ i ∈ K, ∀ j ∈ K, z (i + j) = z i * z j
  zero : 0 ∈ K
  one : z 0 = 1

theorem geo {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) : Geo K6 K12 (mono x y t) :=
  ⟨K6_sub, card_K6, K_add, fun m _ => mono_le hx hy ht m, mono_add x y t, zero_mem, by simp [mono]⟩

/-- `t` describes the real number `X` at the point given by `z` -/
def Good (K : Finset ℕ) (z : ℕ → ℝ) (t : TM) (X : ℝ) : Prop :=
  t.a < 2 ^ 159 ∧ ∃ c : ℕ → ℤ, Rep K t.U c ∧ (∑ m ∈ K, (c m).natAbs) = t.a ∧ |X * 2 ^ 60 - ev K z c| ≤ (t.e : ℝ)

/-- the checker's division rounds up -/
theorem div_up {N : ℕ} {a : ℝ} (h : a ≤ N) : a / 2 ^ 60 ≤ ((Nat.add (Nat.div N O) 1 : ℕ) : ℝ) := by
  have h3 : N < (Nat.add (Nat.div N O) 1) * 2 ^ 60 := by rw [O_eq]; exact lt_div_succ N 60
  generalize Nat.add (Nat.div N O) 1 = D at *
  rw [div_le_iff₀ (by positivity)]
  have h4 : (N : ℝ) ≤ (D : ℝ) * 2 ^ 60 := by exact_mod_cast h3.le
  exact h.trans h4

theorem cast_natAbs (A : Finset ℕ) (c : ℕ → ℤ) : (∑ m ∈ A, |(c m : ℝ)|) = ((∑ m ∈ A, (c m).natAbs : ℕ) : ℝ) := by
  push_cast; exact sum_congr rfl fun m _ => by rw [Nat.cast_natAbs]; push_cast; rfl

theorem asum_ok {A : Finset ℕ} {U : ℕ} {c : ℕ → ℤ} (h : Rep A U c) (hs : ∑ m ∈ A, (c m).natAbs < 2 ^ 160 - 1) (k : ℕ → Bool) :
    asum U (off A) k = k (∑ m ∈ A, (c m).natAbs) := by
  unfold asum; simp only [force_eq]; rw [← asum_eq h hs, S_eq]; rfl

section
variable {K L : Finset ℕ} {c : Cst} (hc : CstFor K L c) {z : ℕ → ℝ} (g0 : Geo K L z) {k : TM → Bool}
include hc

theorem pack_ok {U e : ℕ} {f : ℕ → ℤ} (h : pack c U e k = true) (hr : Rep K U f)
    (hs : ∑ m ∈ K, (f m).natAbs < 2 ^ 159) {X : ℝ} (hX : |X * 2 ^ 60 - ev K z f| ≤ (e : ℝ)) :
    ∃ r, Good K z r X ∧ k r = true := by
  unfold pack at h; simp only [force_eq] at h; rw [hc.be, asum_ok hr (by omega)] at h
  exact ⟨_, ⟨hs, f, hr, rfl, hX⟩, h⟩

include g0 in
theorem fin_ok {A : Finset ℕ} (hA : K ⊆ A) (hz : ∀ m ∈ A, |z m| ≤ 1) {V e : ℕ} {f : ℕ → ℤ} (h : fin c V e k = true) (hr : Rep A V f)
    (hs : ∑ m ∈ A, (f m).natAbs < 2 ^ 159) {X : ℝ}
    (hX : |X * 2 ^ 60 - ev A z f / 2 ^ 60| + (∑ m ∈ A \ K, |(f m : ℝ)|) / 2 ^ 60 ≤ (e : ℝ)) :
    ∃ r, Good K z r X ∧ k r = true := by
  unfold fin at h; rw [hc.M, hc.kap] at h
  refine pack_ok hc h (rep_round hA hr) ?_ ?_
  · have h1 : ∑ m ∈ K, 2 ^ 60 * (f m / 2 ^ 60).natAbs ≤ ∑ m ∈ K, ((f m).natAbs + 2 ^ 60) := sum_le_sum fun m _ => by omega
    have h2 : ∑ m ∈ K, (f m).natAbs ≤ ∑ m ∈ A, (f m).natAbs := sum_le_sum_of_subset hA
    rw [sum_add_distrib, sum_const, g0.card, ← mul_sum] at h1
    simp only [smul_eq_mul] at h1; omega
  · have h1 := ev_round hA hz f
    rw [g0.card] at h1
    have e1 : X * 2 ^ 60 - ev K z (fun m => f m / 2 ^ 60)
        = (X * 2 ^ 60 - ev A z f / 2 ^ 60) + (ev A z f / 2 ^ 60 - ev K z (fun m => f m / 2 ^ 60)) := by ring
    rw [e1]
    have h2 := abs_add_le (X * 2 ^ 60 - ev A z f / 2 ^ 60) (ev A z f / 2 ^ 60 - ev K z (fun m => f m / 2 ^ 60))
    show _ ≤ ((e + 84 : ℕ) : ℝ)
    push_cast at *; linarith

theorem add_ok {x y : TM} {X Y : ℝ} (hx : Good K z x X) (hy : Good K z y Y) (h : Eval.add c x y k = true) :
    ∃ r, Good K z r (X + Y) ∧ k r = true := by
  obtain ⟨-, f, hf, ha, he⟩ := hx; obtain ⟨-, g, hg, ha', he'⟩ := hy
  unfold Eval.add at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : x.a + y.a ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb
  have hs : ∑ m ∈ K, (f m + g m).natAbs ≤ x.a + y.a := by
    rw [← ha, ← ha', ← sum_add_distrib]; exact sum_le_sum fun m _ => Int.natAbs_add_le _ _
  rw [hc.be] at h
  refine pack_ok hc h (rep_add hf hg fun m hm => ?_) (by omega) ?_
  · have := single_le_sum (f := fun m => (f m + g m).natAbs) (fun _ _ => Nat.zero_le _) hm
    beta_reduce at this; rw [Int.abs_eq_natAbs]; omega
  · have e1 : ev K z (fun m => f m + g m) = ev K z f + ev K z g := by
      unfold ev; rw [← sum_add_distrib]; exact sum_congr rfl fun m _ => by push_cast; ring
    show _ ≤ ((x.e + y.e : ℕ) : ℝ)
    rw [e1]; push_cast; rw [abs_le] at *; constructor <;> linarith [he.1, he.2, he'.1, he'.2]

theorem sub_ok {x y : TM} {X Y : ℝ} (hx : Good K z x X) (hy : Good K z y Y) (h : Eval.sub c x y k = true) :
    ∃ r, Good K z r (X - Y) ∧ k r = true := by
  obtain ⟨-, f, hf, ha, he⟩ := hx; obtain ⟨-, g, hg, ha', he'⟩ := hy
  unfold Eval.sub at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : x.a + y.a ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb
  have hs : ∑ m ∈ K, (f m - g m).natAbs ≤ x.a + y.a := by
    rw [← ha, ← ha', ← sum_add_distrib]; exact sum_le_sum fun m _ => Int.natAbs_sub_le _ _
  rw [hc.be] at h
  refine pack_ok hc h (rep_sub hf hg fun m hm => ?_) (by omega) ?_
  · have := single_le_sum (f := fun m => (f m - g m).natAbs) (fun _ _ => Nat.zero_le _) hm
    beta_reduce at this; rw [Int.abs_eq_natAbs]; omega
  · have e1 : ev K z (fun m => f m - g m) = ev K z f - ev K z g := by
      unfold ev; rw [← sum_sub_distrib]; exact sum_congr rfl fun m _ => by push_cast; ring
    show _ ≤ ((x.e + y.e : ℕ) : ℝ)
    rw [e1]; push_cast; rw [abs_le] at *; constructor <;> linarith [he.1, he.2, he'.1, he'.2]

include g0 in
theorem mul_ok {x y : TM} {X Y : ℝ} (hx : Good K z x X) (hy : Good K z y Y) (h : Eval.mul c x y k = true) :
    ∃ r, Good K z r (X * Y) ∧ k r = true := by
  have hz := g0.le; have hm := g0.mul
  obtain ⟨-, f, hf, ha, he⟩ := hx; obtain ⟨-, g, hg, ha', he'⟩ := hy
  unfold Eval.mul at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : x.a * y.a ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb; simp only [force_eq] at h; rw [hc.be, hc.be2, hc.C, hc.bd] at h
  have iabs : ∀ (A : Finset ℕ) (f : ℕ → ℤ), ∑ m ∈ A, |f m| = ((∑ m ∈ A, (f m).natAbs : ℕ) : ℤ) := by
    intro A f; push_cast; exact sum_congr rfl fun m _ => rfl
  have hs : (∑ m ∈ K, |f m|) * ∑ m ∈ K, |g m| < 2 ^ 159 := by
    rw [iabs, iabs, ha, ha']; norm_cast; omega
  have hr := rep_mul g0.add hf hg hs
  have hsum : ∑ m ∈ L, (cv K f g m).natAbs ≤ x.a * y.a := by
    have := sum_cv_le g0.add f g
    rw [iabs, iabs, iabs, ha, ha'] at this; exact_mod_cast this
  have hcut : ∑ m ∈ L \ K, (cv K f g m).natAbs ≤ x.a * y.a := (sum_le_sum_of_subset sdiff_subset).trans hsum
  have hsel := rep_select (sdiff_subset : L \ K ⊆ L) hr
  have h := (asum_ok hsel (by omega) _).symm.trans h
  beta_reduce at h
  refine fin_ok hc g0 g0.sub hz h hr (by omega) ?_
  rw [ev_mul g0.add hm, cast_natAbs]
  set P := ev K z f; set Q := ev K z g; set cut := ∑ m ∈ L \ K, (cv K f g m).natAbs
  have hP : |P| ≤ x.a := by
    have := abs_ev_le (fun m hm => hz m (g0.sub hm)) f; rwa [cast_natAbs, ha] at this
  have hQ : |Q| ≤ y.a := by
    have := abs_ev_le (fun m hm => hz m (g0.sub hm)) g; rwa [cast_natAbs, ha'] at this
  have key : |(X * 2 ^ 60) * (Y * 2 ^ 60) - P * Q| ≤ (x.a : ℝ) * y.e + y.a * x.e + x.e * y.e := by
    have e1 : (X * 2 ^ 60) * (Y * 2 ^ 60) - P * Q
        = P * (Y * 2 ^ 60 - Q) + Q * (X * 2 ^ 60 - P) + (X * 2 ^ 60 - P) * (Y * 2 ^ 60 - Q) := by ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]; gcongr
  have e2 : X * Y * 2 ^ 60 - P * Q / 2 ^ 60 = ((X * 2 ^ 60) * (Y * 2 ^ 60) - P * Q) / 2 ^ 60 := by field_simp
  rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60), ← add_div]
  exact div_up (N := cut + x.a * y.e + (y.a * x.e + x.e * y.e)) (by push_cast; linarith)

theorem neg_ok {x : TM} {X : ℝ} (hx : Good K z x X) (h : Eval.neg c x k = true) : ∃ r, Good K z r (-X) ∧ k r = true := by
  obtain ⟨hb, f, hf, ha, he⟩ := hx
  unfold Eval.neg at h; simp only [force_eq] at h; rw [hc.be] at h
  refine ⟨⟨2 * off K - x.U, x.e, x.a⟩, ⟨hb, fun m => -f m, ?_, by simpa using ha, ?_⟩, h⟩
  · refine sub_cast_of (P := 2 * off K) (fun m hm => ?_) ?_
    · have := single_le_sum (f := fun m => (f m).natAbs) (fun _ _ => Nat.zero_le _) hm
      beta_reduce at this; rw [Int.abs_eq_natAbs]; omega
    · push_cast; rw [hf.eq, off_cast, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun m _ => by ring
  · have e1 : ev K z (fun m => -f m) = -ev K z f := by
      unfold ev; rw [← sum_neg_distrib]; exact sum_congr rfl fun m _ => by push_cast; ring
    rw [e1, ← abs_neg]; convert he using 2; ring

/-- multiplying by a number that is within `d` units of `± m` units -/
def sg (n : Bool) (r : ℝ) : ℝ := match n with | true => -r | false => r

include g0 in
theorem scale_ok {x : TM} {X r : ℝ} {n : Bool} {m d : ℕ} (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (hx : Good K z x X)
    (h : Eval.scale c x n m d k = true) : ∃ t, Good K z t (X * sg n r) ∧ k t = true := by
  obtain ⟨-, f, hf, ha, he⟩ := hx
  unfold Eval.scale at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : x.a * m ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb; simp only [force_eq] at h; rw [hc.be] at h
  have hs : ∑ i ∈ K, (f i * m).natAbs = x.a * m := by
    rw [← ha, sum_mul]; exact sum_congr rfl fun i _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hR := rep_scale (k := m) hf fun i hi => by
    have := single_le_sum (f := fun i => (f i * (m : ℤ)).natAbs) (fun _ _ => Nat.zero_le _) hi
    beta_reduce at this; rw [Int.abs_eq_natAbs]; omega
  obtain ⟨t, ht, h⟩ := fin_ok hc g0 subset_rfl (fun i hi => g0.le i (g0.sub hi)) (X := X * r) h hR (by omega) (by
    have e1 : ev K z (fun i => f i * (m : ℤ)) = ev K z f * m := by
      unfold ev; rw [sum_mul]; exact sum_congr rfl fun i _ => by push_cast; ring
    rw [e1, Finset.sdiff_self, sum_empty, zero_div, add_zero]
    have hP : |ev K z f| ≤ x.a := by
      have := abs_ev_le (fun i hi => g0.le i (g0.sub hi)) f; rwa [cast_natAbs, ha] at this
    set P := ev K z f
    have hr' : |r * 2 ^ 60| ≤ (m : ℝ) + d := by
      have := abs_add_le (r * 2 ^ 60 - (m : ℝ)) (m : ℝ); rw [sub_add_cancel, Nat.abs_cast] at this; linarith
    have key : |(X * 2 ^ 60) * (r * 2 ^ 60) - P * m| ≤ (x.e : ℝ) * (m + d) + x.a * d := by
      have e2 : (X * 2 ^ 60) * (r * 2 ^ 60) - P * m = (X * 2 ^ 60 - P) * (r * 2 ^ 60) + P * (r * 2 ^ 60 - m) := by ring
      rw [e2]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul (X * 2 ^ 60 - P), abs_mul P]; gcongr
    have e2 : X * r * 2 ^ 60 - P * m / 2 ^ 60 = ((X * 2 ^ 60) * (r * 2 ^ 60) - P * m) / 2 ^ 60 := by field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
    exact div_up (N := x.e * (m + d) + x.a * d) (by push_cast; linarith))
  cases n
  · exact ⟨t, ht, h⟩
  · obtain ⟨t', ht', h⟩ := neg_ok hc ht h
    exact ⟨t', by simpa [sg] using ht', h⟩

/-- the constant polynomial `q` -/
def one0 (q : ℤ) (i : ℕ) : ℤ := if i = 0 then q else 0

include g0 in
omit hc in
theorem one0_sum (q : ℤ) : ∑ i ∈ K, (one0 q i).natAbs = q.natAbs := by
  rw [sum_eq_single 0 (fun i _ h => by simp [one0, h]) (fun h => absurd g0.zero h)]; simp [one0]
include g0 in
omit hc in
theorem one0_ev (q : ℤ) : ev K z (one0 q) = q := by
  unfold ev; rw [sum_eq_single 0 (fun i _ h => by simp [one0, h]) (fun h => absurd g0.zero h)]; simp [one0, g0.one]
include g0 in
omit hc in
theorem one0_pk (q : ℤ) : ∑ i ∈ K, one0 q i * 2 ^ (160 * i) = q := by
  rw [sum_eq_single 0 (fun i _ h => by simp [one0, h]) (fun h => absurd g0.zero h)]; simp [one0]

include g0 in
theorem addc_ok {x : TM} {X r : ℝ} {n : Bool} {m d : ℕ} (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (hx : Good K z x X)
    (h : Eval.addc c x n m d k = true) : ∃ t, Good K z t (X + sg n r) ∧ k t = true := by
  obtain ⟨-, f, hf, ha, he⟩ := hx
  unfold Eval.addc at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : x.a + m ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = if n then -(m : ℤ) else m := ⟨_, rfl⟩
  have hqa : q.natAbs = m := by rw [hq]; split_ifs <;> simp
  have hs : ∑ i ∈ K, (f i + one0 q i).natAbs ≤ x.a + m := by
    rw [← ha, ← hqa, ← one0_sum g0 q, ← sum_add_distrib]; exact sum_le_sum fun i _ => Int.natAbs_add_le _ _
  have hbd : ∀ i ∈ K, |f i + one0 q i| < 2 ^ 159 := fun i hi => by
    have := single_le_sum (f := fun i => (f i + one0 q i).natAbs) (fun _ _ => Nat.zero_le _) hi
    beta_reduce at this; rw [Int.abs_eq_natAbs]; omega
  have hsum : ∑ i ∈ K, ((f i + one0 q i) + 2 ^ 159) * 2 ^ (160 * i) = (x.U : ℤ) + q := by
    have e : ∀ i ∈ K, ((f i + one0 q i) + 2 ^ 159) * 2 ^ (160 * i) = (f i + 2 ^ 159) * 2 ^ (160 * i) + one0 q i * 2 ^ (160 * i) :=
      fun i _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, one0_pk g0 q, ← hf.eq]
  obtain ⟨V, hV, hR⟩ : ∃ V, pack c V (x.e + d) k = true ∧ Rep K V fun i => f i + one0 q i := by
    cases n
    · exact ⟨_, h, rep_of_int (U := x.U + m) (V := (x.U : ℤ) + q) (by simp [hq]) hbd hsum.symm⟩
    · exact ⟨_, h, sub_cast_of (P := x.U) (Q := m) hbd (by rw [hsum]; simp [hq]; ring)⟩
  refine pack_ok hc hV hR (by omega) ?_
  have e1 : ev K z (fun i => f i + one0 q i) = ev K z f + q := by
    rw [← one0_ev g0 q]; unfold ev; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring
  show _ ≤ ((x.e + d : ℕ) : ℝ)
  rw [e1]; push_cast; rw [abs_le] at *
  cases n <;> simp only [sg, hq] <;> push_cast <;> constructor <;> simp <;> linarith [he.1, he.2, hr.1, hr.2]

include g0 in
theorem con_ok {m : ℕ} (h : Eval.con c m k = true) : ∃ t, Good K z t ((m : ℝ) / 2 ^ 60) ∧ t.a = m ∧ k t = true := by
  unfold Eval.con at h; simp only [force_eq] at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : m ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb; rw [hc.be] at h
  have hs := one0_sum g0 (m : ℤ)
  refine ⟨_, ⟨?_, one0 m, ?_, by simpa using hs, ?_⟩, rfl, h⟩
  · show m < 2 ^ 159; omega
  · refine rep_of_int (V := (off K : ℤ) + m) (by simp) (fun i _ => ?_) ?_
    · unfold one0; split_ifs
      · rw [Int.abs_eq_natAbs, Int.natAbs_natCast]; omega
      · norm_num
    · have e : ∀ i ∈ K, (one0 (m : ℤ) i + 2 ^ 159) * 2 ^ (160 * i) = 2 ^ 159 * 2 ^ (160 * i) + one0 (m : ℤ) i * 2 ^ (160 * i) :=
        fun i _ => by ring
      rw [sum_congr rfl e, sum_add_distrib, one0_pk g0 (m : ℤ), ← off_cast]
  · rw [one0_ev g0]; simp

omit hc in
theorem memb_iff {s : ℕ} {l : List ℕ} (h : memb s l = true) : s ∈ l := by
  induction l with
  | nil => simp [memb] at h
  | cons x l ih =>
    unfold memb at h
    cases hx : Nat.beq x s
    · rw [hx] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [Nat.eq_of_beq_eq_true hx]; exact List.mem_cons_self

/-- the polynomial `q` times monomial `s` -/
def oneAt (s : ℕ) (q : ℤ) (i : ℕ) : ℤ := if i = s then q else 0

theorem addm_ok (hK : ∀ s ∈ slots, s ∈ K) {x : TM} {X : ℝ} {n : Bool} {s m : ℕ} (hx : Good K z x X)
    (h : Eval.addm c x s n m k = true) :
    ∃ t, Good K z t (X + sg n ((m : ℝ) / 2 ^ 60) * z s) ∧ t.e = x.e ∧ k t = true := by
  obtain ⟨-, f, hf, ha, he⟩ := hx
  unfold Eval.addm at h; obtain ⟨hmem, h⟩ := need_iff h; obtain ⟨hb, h⟩ := need_iff h
  have hsK := hK s (memb_iff hmem)
  have hb : x.a + m ≤ Eval.H - 1 := Nat.le_of_ble_eq_true hb
  rw [H_eq] at hb; simp only [force_eq] at h
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = if n then -(m : ℤ) else m := ⟨_, rfl⟩
  have hqa : q.natAbs = m := by rw [hq]; split_ifs <;> simp
  have e0 : ∑ i ∈ K, (oneAt s q i).natAbs = q.natAbs := by
    rw [sum_eq_single s (fun i _ h => by simp [oneAt, h]) (fun h => absurd hsK h)]; simp [oneAt]
  have e1 : ev K z (oneAt s q) = q * z s := by
    unfold ev; rw [sum_eq_single s (fun i _ h => by simp [oneAt, h]) (fun h => absurd hsK h)]; simp [oneAt]
  have e2 : ∑ i ∈ K, oneAt s q i * 2 ^ (160 * i) = q * 2 ^ (160 * s) := by
    rw [sum_eq_single s (fun i _ h => by simp [oneAt, h]) (fun h => absurd hsK h)]; simp [oneAt]
  have hs : ∑ i ∈ K, (f i + oneAt s q i).natAbs ≤ x.a + m := by
    rw [← ha, ← hqa, ← e0, ← sum_add_distrib]; exact sum_le_sum fun i _ => Int.natAbs_add_le _ _
  have hbd : ∀ i ∈ K, |f i + oneAt s q i| < 2 ^ 159 := fun i hi => by
    have := single_le_sum (f := fun i => (f i + oneAt s q i).natAbs) (fun _ _ => Nat.zero_le _) hi
    beta_reduce at this; rw [Int.abs_eq_natAbs]; omega
  have hsum : ∑ i ∈ K, ((f i + oneAt s q i) + 2 ^ 159) * 2 ^ (160 * i) = (x.U : ℤ) + q * 2 ^ (160 * s) := by
    have e : ∀ i ∈ K, ((f i + oneAt s q i) + 2 ^ 159) * 2 ^ (160 * i) = (f i + 2 ^ 159) * 2 ^ (160 * i) + oneAt s q i * 2 ^ (160 * i) :=
      fun i _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, e2, ← hf.eq]
  obtain ⟨V, hV, hR⟩ : ∃ V, pack c V x.e k = true ∧ Rep K V fun i => f i + oneAt s q i := by
    cases n
    · exact ⟨_, h, rep_of_int (U := x.U + m * 2 ^ (160 * s)) (V := (x.U : ℤ) + q * 2 ^ (160 * s)) (by simp [hq]) hbd hsum.symm⟩
    · exact ⟨_, h, sub_cast_of (P := x.U) (Q := m * 2 ^ (160 * s)) hbd (by rw [hsum]; simp [hq]; ring)⟩
  unfold pack at hV; simp only [force_eq] at hV; rw [hc.be, asum_ok hR (by omega)] at hV
  refine ⟨⟨V, x.e, ∑ i ∈ K, (f i + oneAt s q i).natAbs⟩, ⟨?_, _, hR, rfl, ?_⟩, rfl, hV⟩
  · show ∑ i ∈ K, (f i + oneAt s q i).natAbs < 2 ^ 159; omega
  have e3 : ev K z (fun i => f i + oneAt s q i) = ev K z f + q * z s := by
    rw [← e1]; unfold ev; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring
  rw [e3]
  have e4 : (X + sg n ((m : ℝ) / 2 ^ 60) * z s) * 2 ^ 60 - (ev K z f + q * z s) = X * 2 ^ 60 - ev K z f := by
    cases n <;> simp [sg, hq] <;> ring
  rw [e4]; exact he
end
end TCHSH
#print axioms TCHSH.mul_ok
#print axioms TCHSH.scale_ok
#print axioms TCHSH.addc_ok
#print axioms TCHSH.con_ok
#print axioms TCHSH.addm_ok
