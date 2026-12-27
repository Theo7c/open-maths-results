import TwoCapCell
import TwoCapSum
import TwoCapRhs
import TwoCapAngles

/-! A checker for one accepted cell of the two-cap search, and its soundness. -/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TwoCap
open TStar

/-- One accepted cell. `T` and the arrays are the integers used by the program; they are untrusted. -/
structure Cert where
  l0 : ℚ
  l1 : ℚ
  D0 : ℚ
  D1 : ℚ
  i0 : ℕ
  i1 : ℕ
  m : ℕ
  N : ℕ
  T : Tables
  /-- upper bounds for `S √(1-(cs/S)²)` -/
  qs : Array ℤ
  /-- upper bound for `S √(D0²-1)` -/
  s : ℤ
  /-- bounds for `S √(1-(i/N)²)` -/
  lo : Array ℤ
  hi : Array ℤ
  /-- bounds for `S cos(πj/(2N))` -/
  C : Array (ℤ × ℤ)

namespace Cert

def rad (c : Cert) (D : ℚ) (l : ℕ) : ℚ := 1 + (l : ℚ) / c.m * (D - 1)

def csCheck (c : Cert) (l : ℕ) : Option ℤ → Bool
  | none => true
  | some k => decide (1 / c.D0 ≤ (k : ℚ) / 1048576 ∧ 0 ≤ c.qs[l]! ∧
      1048576 ^ 2 - k ^ 2 ≤ c.qs[l]! ^ 2 ∧
      c.rad c.D1 (l + 1) * ((k : ℚ) * 1048576 + c.qs[l]! * c.s) ≤ c.D0 * 1048576 ^ 2)

def shellCheck (c : Cert) (l : ℕ) : Bool :=
  decide ((c.T.a[l]! : ℚ) / 1048576 ≤ c.l0 * c.D0 / c.rad c.D0 (l + 1)) &&
  decide (c.l1 / c.rad c.D0 l ≤ (c.T.b[l]! : ℚ) / 1048576) &&
  decide ((c.T.rl[l]! : ℚ) / 1048576 ≤ c.rad c.D0 l) &&
  decide ((c.T.r2l[l]! : ℚ) / 1048576 ≤ c.rad c.D0 l ^ 2) &&
  decide (c.rad c.D1 (l + 1) ^ 2 ≤ (c.T.r2h[l]! : ℚ) / 1048576) &&
  c.csCheck l c.T.cs[l]!

/-- `lo hi` enclose the cosine and `lo' hi'` the sine of `kπ/11520` -/
def arcCheck (k : ℕ) (lo hi lo' hi' : ℤ) : Bool :=
  let A := arc k
  decide (lo * 1099511627776 ≤ A.c - A.e ∧ A.c + A.e ≤ hi * 1099511627776 ∧
    lo' * 1099511627776 ≤ A.s - A.e ∧ A.s + A.e ≤ hi' * 1099511627776)

def cosCheck (k : ℕ) (p : ℤ × ℤ) : Bool :=
  let A := arc k
  decide (p.1 * 1099511627776 ≤ A.c - A.e ∧ A.c + A.e ≤ p.2 * 1099511627776)

def paramCheck (c : Cert) : Bool :=
  decide (0 < c.m ∧ 0 < c.l0 ∧ 1 < c.D0 ∧ c.i0 < c.i1 ∧ c.i1 ≤ 1440 ∧
    (c.T.A + c.T.B) % 3 = 0 ∧ 0 < c.N ∧ 1048576 % c.N = 0 ∧ 5760 % c.N = 0 ∧ 0 ≤ c.s ∧
    (c.D0 ^ 2 - 1) * 1048576 ^ 2 ≤ (c.s : ℚ) ^ 2 ∧
    1048576 * (((c.i1 - c.i0 : ℚ) / 2880 * 3.1416) ^ 2 / 8) ≤ c.T.ex) &&
  arcCheck (4 * c.i0) c.T.c00 c.T.c01 c.T.s00 c.T.s01 &&
  arcCheck (4 * c.i1) c.T.c10 c.T.c11 c.T.s10 c.T.s11

/-- `z`-edge `i` in units `1/S` -/
def edge (c : Cert) (i : ℕ) : ℤ := (1048576 / c.N : ℕ) * i

def edgeCheck (c : Cert) (i : ℕ) : Bool :=
  decide (0 ≤ c.lo[i]! ∧ 0 ≤ c.hi[i]! ∧ c.lo[i]! ^ 2 ≤ 1048576 ^ 2 - c.edge i ^ 2 ∧
    1048576 ^ 2 - c.edge i ^ 2 ≤ c.hi[i]! ^ 2)

/-- what the program adds to `tot` for sphere cell `(i,j)` -/
def cell (c : Cert) (i j : ℕ) : ℤ :=
  best c.T c.m (c.edge i) (c.edge (i + 1)) (lowMul c.lo[i + 1]! c.hi[i]! c.C[j + 1]!.1)
    (highMul c.lo[i + 1]! c.hi[i]! c.C[j]!.2)

/-- `f 0 + … + f (n-1)` -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

def row (c : Cert) (i : ℕ) : ℤ := sumTo (c.cell i) (2 * c.N)
def tot (c : Cert) : ℤ := sumTo c.row c.N

/-- one term of the program's `rhs` -/
def rt (c : Cert) (l : ℕ) : ℚ :=
  max 0 (min (c.l0 * (1 - (c.l0 * c.rad c.D1 (l + 1)) ^ 2))
    (c.l1 * (1 - (c.l1 * c.rad c.D1 (l + 1)) ^ 2)))

def rhs (c : Cert) : ℕ → ℚ
  | 0 => 0
  | l + 1 => c.rhs l + c.rt l

/-- everything except the size of `tot` -/
structure Checked (c : Cert) : Prop where
  param : c.paramCheck = true
  shell : ∀ l < c.m, c.shellCheck l = true
  edge : ∀ i < c.N + 1, c.edgeCheck i = true
  mesh : ∀ j < 2 * c.N + 1, cosCheck (j * (5760 / c.N)) c.C[j]! = true

lemma sumTo_step {f : ℕ → ℤ} {n : ℕ} {a b x : ℤ} (h : sumTo f n = a) (h' : f n = b)
    (e : a + b = x) : sumTo f (n + 1) = x := by rw [sumTo, h, h', e]

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

lemma rhs_eq (c : Cert) (n : ℕ) : c.rhs n = ∑ i ∈ Finset.range n, c.rt i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rhs, ih, Finset.sum_range_succ]

noncomputable section

/-- angle of the grid point `i` -/
def ang (i : ℕ) : ℝ := Real.pi * i / 2880

lemma ang_eq (i : ℕ) : ((4 * i : ℕ) : ℝ) * (Real.pi / 11520) = ang i := by
  unfold ang; push_cast; ring

lemma sqrt_le_of {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hy)

lemma tables_ok {c : Cert} (h : c.Checked) :
    c.T.Ok c.m c.l0 c.l1 c.D0 c.D1 (ang c.i0) (ang c.i1) := by
  have hp := h.param
  simp only [paramCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩, q0⟩, q1⟩ := hp
  simp only [arcCheck, decide_eq_true_eq] at q0 q1
  have hpi := Real.pi_pos
  have p4' : (c.i0 : ℝ) < c.i1 := by exact_mod_cast p4
  have p5' : (c.i1 : ℝ) ≤ 1440 := by exact_mod_cast p5
  have a0 := arc_bounds (by omega) q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
  have a1 := arc_bounds (by omega) q1.1 q1.2.1 q1.2.2.1 q1.2.2.2
  rw [ang_eq] at a0 a1
  have hs : ∀ l < c.m, _ := fun l hl => h.shell l hl
  simp only [shellCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [rad] at hs
  have D0g : (1 : ℝ) < c.D0 := by exact_mod_cast p3
  refine ⟨p1, by exact_mod_cast p2, D0g, by unfold ang; positivity, ?_, ?_,
    Int.dvd_of_emod_eq_zero p6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a0.1, a0.2, a1.1, a1.2⟩
  · unfold ang; gcongr
  · unfold ang; nlinarith
  · intro l hl
    have := (hs l hl).1.1.1.1.1
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  · intro l hl
    have := (hs l hl).1.1.1.1.2
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  · intro l hl
    have := (hs l hl).1.1.1.2
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  · intro l hl
    have := (hs l hl).1.1.2
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  · intro l hl
    have := (hs l hl).1.2
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  · intro l hl k hk
    have := (hs l hl).2
    rw [hk] at this
    simp only [csCheck, decide_eq_true_eq] at this
    simp only [rad] at this
    obtain ⟨b1, b2, b3, b4⟩ := this
    have b1' : 1 / (c.D0 : ℝ) ≤ (k : ℝ) / 1048576 := by
      have := (Rat.cast_le (K := ℝ)).2 b1
      push_cast at this; exact this
    refine ⟨b1', ?_⟩
    have b2' : (0 : ℝ) ≤ c.qs[l]! := by exact_mod_cast b2
    have b3' : (1048576 : ℝ) ^ 2 - (k : ℝ) ^ 2 ≤ (c.qs[l]! : ℝ) ^ 2 := by exact_mod_cast b3
    have b4' : (1 + ((l : ℝ) + 1) / c.m * (c.D1 - 1)) * ((k : ℝ) * 1048576 + c.qs[l]! * c.s) ≤
        c.D0 * 1048576 ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 b4
      push_cast at this; exact this
    have s0 : (0 : ℝ) ≤ c.s := by exact_mod_cast p10
    have s1 : ((c.D0 : ℝ) ^ 2 - 1) * 1048576 ^ 2 ≤ (c.s : ℝ) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 p11
      push_cast at this; exact this
    have r1 : √(1 - ((k : ℝ) / 1048576) ^ 2) ≤ c.qs[l]! / 1048576 :=
      sqrt_le_of (by positivity) (by rw [div_pow, div_pow]; linarith)
    have r2 : √((c.D0 : ℝ) ^ 2 - 1) ≤ c.s / 1048576 :=
      sqrt_le_of (by positivity) (by rw [div_pow]; linarith)
    have r3 := mul_le_mul r1 r2 (Real.sqrt_nonneg _) (by positivity)
    have kp : 0 < (k : ℝ) / 1048576 := lt_of_lt_of_le (by positivity) b1'
    have kp' : (0 : ℝ) < k := by
      rwa [div_pos_iff_of_pos_right (by norm_num)] at kp
    have r4 : 0 < (k : ℝ) / 1048576 + √(1 - ((k : ℝ) / 1048576) ^ 2) * √((c.D0 : ℝ) ^ 2 - 1) := by
      positivity
    have r5 : (k : ℝ) / 1048576 + √(1 - ((k : ℝ) / 1048576) ^ 2) * √((c.D0 : ℝ) ^ 2 - 1) ≤
        ((k : ℝ) * 1048576 + c.qs[l]! * c.s) / 1048576 ^ 2 := by
      refine (add_le_add le_rfl r3).trans_eq ?_
      ring
    rcases le_total 0 (1 + ((l : ℝ) + 1) / c.m * (c.D1 - 1)) with hR | hR
    · refine (mul_le_mul_of_nonneg_left r5 hR).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]; exact b4'
    · exact (mul_nonpos_of_nonpos_of_nonneg hR r4.le).trans (by linarith)
  · have p12' : 1048576 * ((((c.i1 : ℝ) - c.i0) / 2880 * 3.1416) ^ 2 / 8) ≤ c.T.ex := by
      have := (Rat.cast_le (K := ℝ)).2 p12
      push_cast at this; exact this
    refine le_trans ?_ p12'
    have e : ang c.i1 - ang c.i0 = ((c.i1 : ℝ) - c.i0) / 2880 * Real.pi := by unfold ang; ring
    rw [e]
    have h1 : 0 ≤ ((c.i1 : ℝ) - c.i0) / 2880 := div_nonneg (by linarith) (by norm_num)
    have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left Real.pi_lt_d4.le h1) 2
    linarith

lemma incell {c : Cert} (h : c.Checked) {i j : ℕ} (hi : i < c.N) (hj : j < 2 * c.N) {θ : E3}
    (hθ : ‖θ‖ = 1) (h1 : (i : ℝ) / c.N ≤ θ 2) (h2 : θ 2 ≤ (i + 1) / c.N)
    (h3 : Real.cos (Real.pi * ((j + 1) / (2 * c.N : ℕ))) * √(θ 0 ^ 2 + θ 1 ^ 2) ≤ θ 0)
    (h4 : θ 0 ≤ Real.cos (Real.pi * (j / (2 * c.N : ℕ))) * √(θ 0 ^ 2 + θ 1 ^ 2)) :
    InCell (c.edge i) (c.edge (i + 1)) (lowMul c.lo[i + 1]! c.hi[i]! c.C[j + 1]!.1)
      (highMul c.lo[i + 1]! c.hi[i]! c.C[j]!.2) (θ 0) (θ 2) := by
  have hp := h.param
  simp only [paramCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨-, -, -, -, -, -, p7, p8, p9, -, -, -⟩, -⟩, -⟩ := hp
  have hN : (0 : ℝ) < c.N := by exact_mod_cast p7
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero p8
  obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero p9
  have hed : ∀ i : ℕ, ((c.edge i : ℤ) : ℝ) = 1048576 * (i / c.N) := by
    intro i
    have : 1048576 / c.N = u := by rw [hu]; exact Nat.mul_div_cancel_left _ p7
    unfold edge
    rw [this]
    have hu' : (1048576 : ℝ) = c.N * u := by exact_mod_cast hu
    push_cast; rw [hu']; field_simp
  have hv' : (5760 : ℝ) = c.N * v := by exact_mod_cast hv
  have hvv : 5760 / c.N = v := by rw [hv]; exact Nat.mul_div_cancel_left _ p7
  have hcos : ∀ j < 2 * c.N + 1, ((c.C[j]!.1 : ℝ) ≤ 1048576 * Real.cos (Real.pi * (j / (2 * c.N : ℕ))) ∧
      1048576 * Real.cos (Real.pi * (j / (2 * c.N : ℕ))) ≤ c.C[j]!.2) := by
    intro j hj
    have hm := h.mesh j hj
    rw [hvv] at hm
    simp only [cosCheck, decide_eq_true_eq] at hm
    have hlt : j * v < 2 ^ 14 := by nlinarith
    have := arc_cos_bounds hlt hm.1 hm.2
    have e : ((j * v : ℕ) : ℝ) * (Real.pi / 11520) = Real.pi * (j / (2 * c.N : ℕ)) := by
      have h11 : (11520 : ℝ) = 2 * (c.N * v) := by rw [← hv']; norm_num
      have hv0 : (v : ℝ) ≠ 0 := by
        rintro h0; rw [h0] at hv'; norm_num at hv'
      rw [h11]; push_cast; field_simp
    rwa [e] at this
  have he : ∀ i < c.N + 1, _ := fun i hi => h.edge i hi
  simp only [edgeCheck, decide_eq_true_eq] at he
  set ρ := √(θ 0 ^ 2 + θ 1 ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 - θ 2 ^ 2 := by
    rw [hρ, Real.sq_sqrt (by positivity)]; linarith [sq_sum hθ]
  have z0 : 0 ≤ θ 2 := le_trans (by positivity) h1
  -- the two radii
  obtain ⟨a1, -, a2, -⟩ := he (i + 1) (by omega)
  obtain ⟨-, b1, -, b2⟩ := he i (by omega)
  have a1' : (0 : ℝ) ≤ c.lo[i + 1]! := by exact_mod_cast a1
  have b1' : (0 : ℝ) ≤ c.hi[i]! := by exact_mod_cast b1
  have a2' : (c.lo[i + 1]! : ℝ) ^ 2 ≤ 1048576 ^ 2 - (c.edge (i + 1) : ℝ) ^ 2 := by exact_mod_cast a2
  have b2' : (1048576 : ℝ) ^ 2 - (c.edge i : ℝ) ^ 2 ≤ (c.hi[i]! : ℝ) ^ 2 := by exact_mod_cast b2
  rw [hed] at a2' b2'
  push_cast at a2'
  have s1 : θ 2 ^ 2 ≤ (((i : ℝ) + 1) / c.N) ^ 2 := pow_le_pow_left₀ z0 h2 2
  have s2 : ((i : ℝ) / c.N) ^ 2 ≤ θ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have r1 : (c.lo[i + 1]! : ℝ) ≤ 1048576 * ρ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hρ2]; rw [mul_pow] at a2'; linarith
  have r2 : 1048576 * ρ ≤ (c.hi[i]! : ℝ) := by
    refine le_of_sq_le_sq ?_ b1'
    rw [mul_pow, hρ2]; rw [mul_pow] at b2'; linarith
  have c1 := (hcos (j + 1) (by omega)).1
  have c2 := (hcos j (by omega)).2
  push_cast at c1 c2 h3 h4
  have hR : 0 ≤ 1048576 * ρ := by positivity
  refine ⟨by unfold edge; positivity, by rw [hed]; linarith, by rw [hed]; push_cast; linarith, ?_, ?_⟩
  · refine (fl_le _).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have k : ((if 0 ≤ c.C[j + 1]!.1 then c.lo[i + 1]! else c.hi[i]! : ℤ) : ℝ) * c.C[j + 1]!.1 ≤
        1048576 * ρ * c.C[j + 1]!.1 := by
      split_ifs with hh
      · exact mul_le_mul_of_nonneg_right r1 (by exact_mod_cast hh)
      · exact mul_le_mul_of_nonpos_right r2 (by exact_mod_cast (not_le.1 hh).le)
    have := mul_le_mul_of_nonneg_left c1 hR
    rw [Int.cast_mul]
    linarith
  · refine le_trans ?_ (le_ce _)
    rw [le_div_iff₀ (by norm_num)]
    have k : 1048576 * ρ * c.C[j]!.2 ≤
        ((if 0 ≤ c.C[j]!.2 then c.hi[i]! else c.lo[i + 1]! : ℤ) : ℝ) * c.C[j]!.2 := by
      split_ifs with hh
      · exact mul_le_mul_of_nonneg_right r2 (by exact_mod_cast hh)
      · exact mul_le_mul_of_nonpos_right r1 (by exact_mod_cast (not_le.1 hh).le)
    have := mul_le_mul_of_nonneg_left c2 hR
    rw [Int.cast_mul]
    linarith

lemma rt_eq (c : Cert) (l : ℕ) : ((c.rt l : ℚ) : ℝ) =
    rterm c.l0 c.l1 (1 + ((l : ℝ) + 1) / c.m * (c.D1 - 1)) := by
  unfold rt rterm gR rad; push_cast; rfl

/-- **Soundness of the checker.** If the tables pass and `tot` is small enough, then for every
`lam ∈ [l0,l1]`, `D ∈ [D0,D1]` and angle in `[i0,i1]·π/2880` there is no body `K` with these data. -/
theorem sound {c : Cert} (h : c.Checked)
    (htot : (4 * c.tot : ℚ) / (c.N * (2 * c.N) * 1048576) < c.rhs c.m)
    {lam D t : ℝ} (hl0 : c.l0 ≤ lam) (hl1 : lam ≤ c.l1) (hD0 : c.D0 ≤ D) (hD1 : D ≤ c.D1)
    (ht0 : ang c.i0 ≤ t) (ht1 : t ≤ ang c.i1) :
    ¬ ∃ (K : Set E3) (v : ℝ), Setting K lam D v e3 (uu t) := by
  have hT := tables_ok h
  have hp := h.param
  simp only [paramCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  have p7 : 0 < c.N := hp.1.1.2.2.2.2.2.2.1
  have hN : (0 : ℝ) < c.N := by exact_mod_cast p7
  have hm : (0 : ℝ) < c.m := by exact_mod_cast hT.m_pos
  have hlam : 0 < lam := hT.l0_pos.trans_le hl0
  have hD : 1 < D := hT.D0_gt.trans_le hD0
  refine mesh_exclude (N := c.N) (n := 2 * c.N) hlam hD (form_trace c.T) p7 (by omega)
    (fun k => (D - 1) / c.m * (c.cell k.1 k.2 / 1048576)) ?_ ?_
  · intro k hk1 hk2 θ hθ h1 h2 h3 h4
    exact cell_bound hT hθ (incell h hk1 hk2 hθ h1 h2 h3 h4) hl0 hl1 hD0 hD1 ht0 ht1
  · have hr := rhs_sound hT.m_pos hT.l0_pos hl0 hl1 hD.le hD1
    have hsum : ∑ k ∈ Finset.range c.N ×ˢ Finset.range (2 * c.N),
        (D - 1) / c.m * ((c.cell k.1 k.2 : ℝ) / 1048576) = (D - 1) / c.m * (c.tot / 1048576) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_product, tot, sumTo_eq]
      simp only [row, sumTo_eq]
      push_cast; rfl
    have ht : (4 * c.tot : ℝ) / (c.N * (2 * c.N) * 1048576) <
        ∑ l ∈ Finset.range c.m, rterm c.l0 c.l1 (1 + ((l : ℝ) + 1) / c.m * (c.D1 - 1)) := by
      have := (Rat.cast_lt (K := ℝ)).2 htot
      rw [rhs_eq] at this
      push_cast [rt_eq] at this
      exact this
    have hw : 0 < (D - 1) / c.m := div_pos (by linarith) hm
    rw [hsum]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hr Real.pi_pos.le)
    calc 4 * Real.pi / (c.N * (2 * c.N : ℕ)) * ((D - 1) / c.m * (c.tot / 1048576)) =
        Real.pi * ((D - 1) / c.m * ((4 * c.tot : ℝ) / (c.N * (2 * c.N) * 1048576))) := by
          push_cast; field_simp
      _ < _ := by gcongr

end

end Cert
end TwoCap

#print axioms TwoCap.Cert.sound
