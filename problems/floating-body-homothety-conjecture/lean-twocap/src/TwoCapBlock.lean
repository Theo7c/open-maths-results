import TwoCapFast

/-! A whole block of parameters: a tree of boxes whose leaves are accepted cells or empty cells
(`D cos α > 1`). All tables are recomputed here, so a leaf only stores `N, m` and the form `Q`. -/

open Set
open scoped RealInnerProductSpace

namespace TwoCap
open TStar

structure Box where
  l0 : ℚ
  l1 : ℚ
  D0 : ℚ
  D1 : ℚ
  i0 : ℕ
  i1 : ℕ

/-- untrusted: least `c` between `lo` and `hi` that passes `good`, by bisection -/
def bisect (good : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, _, hi => hi
  | n + 1, lo, hi => if hi - lo ≤ 1 then hi else
      let h := (lo + hi) / 2
      if good h then bisect good n lo h else bisect good n h hi

def isq (x : ℤ) : ℤ := (Nat.sqrt x.toNat : ℕ)
def isqUp (x : ℤ) : ℤ := let r := isq x; if r * r = x then r else r + 1

/-- untrusted: the certificate that `twocap2.js` would build for this cell -/
def mkCert (b : Box) (N m : ℕ) (A B C : ℤ) : Cert :=
  let S : ℚ := 1048576
  let r (D : ℚ) (l : ℕ) : ℚ := 1 + (l : ℚ) / m * (D - 1)
  let s : ℤ := isq (⌈(b.D0 ^ 2 - 1) * S ^ 2⌉) + 1
  let q (c : ℤ) : ℤ := isq (1048576 ^ 2 - c ^ 2) + 1
  let cs : Array (Option ℤ) := Array.ofFn fun l : Fin m =>
    let good (c : ℤ) : Bool := decide (r b.D1 (l + 1) * ((c : ℚ) * S + q c * s) ≤ b.D0 * S ^ 2)
    let lo := ⌈S / b.D0⌉
    if !good 1048576 then none else if good lo then some lo else some (bisect good 21 lo 1048576)
  let dn (x : ℤ) : ℤ := x / 1099511627776
  let up (x : ℤ) : ℤ := -((-x) / 1099511627776)
  let a0 := arc (4 * b.i0)
  let a1 := arc (4 * b.i1)
  let e (i : ℕ) : ℤ := (1048576 / N : ℕ) * i
  { l0 := b.l0, l1 := b.l1, D0 := b.D0, D1 := b.D1, i0 := b.i0, i1 := b.i1, m := m, N := N
    T := {
      A := A, B := B, C := C
      a := Array.ofFn fun l : Fin m => ⌊S * (b.l0 * b.D0 / r b.D0 (l + 1))⌋
      b := Array.ofFn fun l : Fin m => ⌈S * (b.l1 / r b.D0 l)⌉
      rl := Array.ofFn fun l : Fin m => ⌊S * r b.D0 l⌋
      r2l := Array.ofFn fun l : Fin m => ⌊S * r b.D0 l ^ 2⌋
      r2h := Array.ofFn fun l : Fin m => ⌈S * r b.D1 (l + 1) ^ 2⌉
      cs := cs
      ex := ⌈S * (((b.i1 : ℚ) - b.i0) / 1440 * (1571 / 1000)) ^ 2 / 8⌉ + 2
      c00 := dn (a0.c - a0.e), c01 := up (a0.c + a0.e), s00 := dn (a0.s - a0.e), s01 := up (a0.s + a0.e)
      c10 := dn (a1.c - a1.e), c11 := up (a1.c + a1.e), s10 := dn (a1.s - a1.e), s11 := up (a1.s + a1.e) }
    qs := cs.map fun c => match c with | none => 0 | some c => q c
    s := s
    lo := Array.ofFn fun i : Fin (N + 1) => isq (1048576 ^ 2 - e i ^ 2)
    hi := Array.ofFn fun i : Fin (N + 1) => isqUp (1048576 ^ 2 - e i ^ 2)
    C := Array.ofFn fun j : Fin (2 * N + 1) =>
      let A := arc (j * (5760 / N)); (dn (A.c - A.e), up (A.c + A.e)) }

/-- the complete check of one certificate -/
def Cert.okB (c : Cert) : Bool :=
  c.paramCheck && decide (∀ l < c.m, c.shellCheck l = true) &&
  decide (∀ i < c.N + 1, c.edgeCheck i = true) &&
  decide (∀ j < 2 * c.N + 1, cosCheck (j * (5760 / c.N)) c.C[j]! = true) &&
  decide ((4 * c.tot : ℚ) / (c.N * (2 * c.N) * 1048576) < c.rhs c.m)

inductive Tree where
  | acc (N m : ℕ) (A B C : ℤ)
  | emp
  | cutL (x : ℚ) (s t : Tree)
  | cutD (x : ℚ) (s t : Tree)
  | cutA (i : ℕ) (s t : Tree)

def Tree.check : Tree → Box → Bool
  | acc N m A B C, b => decide (0 < b.i0) && (mkCert b N m A B C).okB
  | emp, b => decide (0 < b.D0 ∧ b.i1 ≤ 1440 ∧
      (P60 : ℚ) < b.D0 * ((arc (4 * b.i1)).c - (arc (4 * b.i1)).e : ℤ))
  | cutL x s t, b => s.check { b with l1 := x } && t.check { b with l0 := x }
  | cutD x s t, b => s.check { b with D1 := x } && t.check { b with D0 := x }
  | cutA x s t, b => s.check { b with i1 := x } && t.check { b with i0 := x }

/-- `D cos α ≤ 1`, from the definition of `Setting`. -/
lemma Setting_angle {K : Set E3} {lam D v : ℝ} {u0 u1 : E3} (h : Setting K lam D v u0 u1)
    (hD : 0 < D) : D * ⟪u0, u1⟫ ≤ 1 := by
  have hsub := subset_ball h.compact hD.le h.supp_max
  have h1 := le_supp h.compact u0 (apex_mem h.compact h.nonempty hD h.norm_u1 hsub h.supp_u1)
  rwa [h.supp_u0, real_inner_smul_left, real_inner_comm] at h1

theorem Tree.sound : ∀ (T : Tree) (b : Box), T.check b = true →
    ∀ {lam D t v : ℝ} {K : Set E3} {u0 u1 : E3}, (b.l0 : ℝ) ≤ lam → lam ≤ b.l1 → (b.D0 : ℝ) ≤ D →
      D ≤ b.D1 → Cert.ang b.i0 ≤ t → t ≤ Cert.ang b.i1 → ⟪u0, u1⟫ = Real.cos t →
      ¬ Setting K lam D v u0 u1 := by
  intro T
  induction T with
  | acc N m A B C =>
    intro b h lam D t v K u0 u1 h1 h2 h3 h4 h5 h6 hu hK
    simp only [Tree.check, Cert.okB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
    have hc : (mkCert b N m A B C).Checked := ⟨a1, a2, a3, a4⟩
    have ha := (Cert.tables_ok hc).t1_le
    have hpi := Real.pi_pos
    have h0 : 0 < Cert.ang b.i0 := by
      unfold Cert.ang
      have : (0 : ℝ) < b.i0 := by exact_mod_cast hi
      positivity
    exact no_setting_of_angle (h0.trans_le h5) (by
        have : t ≤ Real.pi / 2 := h6.trans ha
        linarith) hu
      (Cert.sound hc a5 h1 h2 h3 h4 h5 h6) ⟨K, v, hK⟩
  | emp =>
    intro b h lam D t v K u0 u1 h1 h2 h3 h4 h5 h6 hu hK
    simp only [Tree.check, decide_eq_true_eq] at h
    obtain ⟨d0, hi, hc⟩ := h
    have d0' : (0 : ℝ) < b.D0 := by exact_mod_cast d0
    have hA := Arc.pow_ok 14 (4 * b.i1) arc0 _ (by omega) arc0_ok
    change (arc (4 * b.i1)).Ok _ at hA
    rw [Cert.ang_eq] at hA
    generalize arc (4 * b.i1) = X at hA hc
    have k1 := (Complex.abs_re_le_norm _).trans hA
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, abs_le] at k1
    have hP : (0 : ℝ) < P60 := by rw [P60_real]; norm_num
    have k2 : ((X.c : ℝ) - X.e) / P60 ≤ Real.cos (Cert.ang b.i1) := by
      have := k1.2; simp only [Arc.z] at this; rw [sub_div]; linarith
    have k3 : (P60 : ℝ) < b.D0 * (X.c - X.e) := by
      have := (Rat.cast_lt (K := ℝ)).2 hc
      push_cast at this; exact this
    rw [div_le_iff₀ hP] at k2
    have h50 : 0 ≤ t := le_trans (by unfold Cert.ang; positivity) h5
    have hpi : Cert.ang b.i1 ≤ Real.pi := by
      unfold Cert.ang
      have : (b.i1 : ℝ) ≤ 1440 := by exact_mod_cast hi
      nlinarith [Real.pi_pos]
    have k4 := Real.cos_le_cos_of_nonneg_of_le_pi h50 hpi h6
    have k5 := Setting_angle hK (d0'.trans_le h3)
    rw [hu] at k5
    have k6 : (P60 : ℝ) < b.D0 * (Real.cos t * P60) :=
      k3.trans_le (mul_le_mul_of_nonneg_left
        (k2.trans (mul_le_mul_of_nonneg_right k4 hP.le)) d0'.le)
    have k7 : 1 < b.D0 * Real.cos t := by
      have : 1 * (P60 : ℝ) < b.D0 * Real.cos t * P60 := by linarith
      exact lt_of_mul_lt_mul_right this hP.le
    have k8 : 0 < Real.cos t := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos d0'.le (not_lt.1 hn)
      linarith
    have := mul_le_mul_of_nonneg_right h3 k8.le
    linarith
  | cutL x s t hs ht =>
    intro b h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [Tree.check, Bool.and_eq_true] at h
    rcases le_total lam x with hx | hx
    · exact hs _ h.1 h1 hx h3 h4 h5 h6 hu
    · exact ht _ h.2 hx h2 h3 h4 h5 h6 hu
  | cutD x s t hs ht =>
    intro b h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [Tree.check, Bool.and_eq_true] at h
    rcases le_total D x with hx | hx
    · exact hs _ h.1 h1 h2 h3 hx h5 h6 hu
    · exact ht _ h.2 h1 h2 hx h4 h5 h6 hu
  | cutA x s t hs ht =>
    intro b h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [Tree.check, Bool.and_eq_true] at h
    rcases le_total a (Cert.ang x) with hx | hx
    · exact hs _ h.1 h1 h2 h3 h4 h5 hx hu
    · exact ht _ h.2 h1 h2 h3 h4 hx h6 hu

/-- `K = -K`, so `u1` may be replaced by `-u1`. -/
lemma Setting_neg {K : Set E3} {lam D v : ℝ} {u0 u1 : E3} (h : Setting K lam D v u0 u1) :
    Setting K lam D v u0 (-u1) :=
  { h with
    norm_u1 := by simpa using h.norm_u1
    supp_u1 := by
      rw [← h.supp_u1]
      unfold supp
      congr 1
      ext x
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨-y, h.symm y hy, by simp⟩ }

/-- **Block theorem.** A checked tree over the full angle range excludes every `K` with `lam`, `D` in
the block, whatever the directions `u0`, `u1`. -/
theorem block {T : Tree} {l0 l1 D0 D1 : ℚ} (h : T.check ⟨l0, l1, D0, D1, 0, 1440⟩ = true)
    {lam D v : ℝ} {K : Set E3} {u0 u1 : E3} (h1 : (l0 : ℝ) ≤ lam) (h2 : lam ≤ l1)
    (h3 : (D0 : ℝ) ≤ D) (h4 : D ≤ D1) : ¬ Setting K lam D v u0 u1 := by
  have key : ∀ u1 : E3, 0 ≤ ⟪u0, u1⟫ → ¬ Setting K lam D v u0 u1 := by
    intro u1 hu hK
    have hle : ⟪u0, u1⟫ ≤ 1 := by
      simpa [hK.norm_u0, hK.norm_u1] using real_inner_le_norm u0 u1
    refine Tree.sound T _ h (t := Real.arccos ⟪u0, u1⟫) h1 h2 h3 h4 ?_ ?_
      (Real.cos_arccos (by linarith) hle).symm hK
    · simpa [Cert.ang] using Real.arccos_nonneg _
    · have := Real.arccos_le_pi_div_two.2 hu
      refine this.trans_eq ?_
      simp only [Cert.ang]; push_cast; ring
  intro hK
  rcases le_total 0 ⟪u0, u1⟫ with hu | hu
  · exact key u1 hu hK
  · exact key (-u1) (by rw [inner_neg_right]; linarith) (Setting_neg hK)

end TwoCap

#print axioms TwoCap.block
