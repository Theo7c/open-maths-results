import SSEBand.Basic

/-!
The river of section 3 of the note, without topographs.

A matrix with `b, c > 0` has one forward neighbour `nxt M`. In terms of the matrices `L` and `U` of the written
note it is `L⁻¹ M L` when `a + b < c + d`, `U⁻¹ M U` when `c + d < a + b`, and `M` itself at equality. Theorem `river`: if two such matrices are conjugate by an integer matrix of determinant 1,
then one is a forward iterate of the other. This replaces cited input 2 (Conway's topograph).
-/

namespace SSEBand

/-- The forward neighbour on the river. -/
def nxt (M : M2) : M2 :=
  if M.a + M.b < M.c + M.d then ⟨M.a+M.b, M.b, M.c+M.d-M.a-M.b, M.d-M.b⟩
  else if M.c + M.d < M.a + M.b then ⟨M.a-M.c, M.a+M.b-M.c-M.d, M.c, M.c+M.d⟩
  else M

theorem nxtL {a b c d : ℤ} (h : a + b < c + d) : nxt ⟨a, b, c, d⟩ = ⟨a+b, b, c+d-a-b, d-b⟩ := by
  simp [nxt, h]
theorem nxtU {a b c d : ℤ} (h : c + d < a + b) : nxt ⟨a, b, c, d⟩ = ⟨a-c, a+b-c-d, c, c+d⟩ := by
  simp [nxt, h, not_lt.2 h.le]
theorem nxt0 {a b c d : ℤ} (h : c + d = a + b) : nxt ⟨a, b, c, d⟩ = ⟨a, b, c, d⟩ := by
  simp [nxt, h]

theorem nxt_P (M : M2) : nxt M.P = (nxt M).P := by
  obtain ⟨a, b, c, d⟩ := M
  show nxt ⟨d, c, b, a⟩ = _
  rcases lt_trichotomy (a + b) (c + d) with h | h | h
  · rw [nxtL h, nxtU (by linarith)]
    show M2.mk _ _ _ _ = M2.mk _ _ _ _
    congr 1 <;> ring
  · rw [nxt0 h.symm, nxt0 (by linarith)]; rfl
  · rw [nxtU h, nxtL (by linarith)]
    show M2.mk _ _ _ _ = M2.mk _ _ _ _
    congr 1 <;> ring

theorem iter_P (n : ℕ) (M : M2) : nxt^[n] M.P = (nxt^[n] M).P := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nxt_P, ih]

/-- River matrices with trace `t` and determinant `-p`. -/
def Riv (t p : ℤ) (M : M2) : Prop := 0 < M.b ∧ 0 < M.c ∧ M.a + M.d = t ∧ M.b*M.c - M.a*M.d = p

theorem Riv.next {t p : ℤ} {M : M2} (h : Riv t p M) : Riv t p (nxt M) := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  rcases lt_trichotomy (a + b) (c + d) with h | h | h
  · rw [nxtL h]; exact ⟨h1, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  · rw [nxt0 h.symm]; exact ⟨h1, h2, h3, h4⟩
  · rw [nxtU h]; exact ⟨by simp only; linarith, h2, by simp only; linarith, by simp only; linarith⟩

theorem Riv.iter {t p : ℤ} {M : M2} (h : Riv t p M) (n : ℕ) : Riv t p (nxt^[n] M) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

theorem Riv.P {t p : ℤ} {M : M2} (h : Riv t p M) : Riv t p M.P :=
  ⟨h.2.1, h.1, by have := h.2.2.1; simp only [M2.P]; linarith, by have := h.2.2.2; simp only [M2.P]; linarith⟩

/-- `g⁻¹ M g` for `g = [[x, y], [z, w]]` of determinant 1. -/
def conj (x y z w : ℤ) (M : M2) : M2 :=
  ⟨w*(M.a*x+M.b*z) - y*(M.c*x+M.d*z), w*(M.a*y+M.b*w) - y*(M.c*y+M.d*w),
   -z*(M.a*x+M.b*z) + x*(M.c*x+M.d*z), -z*(M.a*y+M.b*w) + x*(M.c*y+M.d*w)⟩

/-- A nonnegative conjugator gives a forward walk. -/
theorem forward (s : ℕ) : ∀ (x y z w : ℤ) (M : M2), 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → x+y+z+w ≤ s →
    x*w - y*z = 1 → 0 < M.b → 0 < M.c → 0 < (conj x y z w M).b → 0 < (conj x y z w M).c →
    ∃ n, nxt^[n] M = conj x y z w M := by
  induction s with
  | zero =>
    intro x y z w M hx hy hz hw hs hd
    have : x = 0 := by push_cast at hs; omega
    have : y = 0 := by push_cast at hs; omega
    subst_vars; simp at hd
  | succ s ih =>
    intro x y z w M hx hy hz hw hs hd hb hc hb' hc'
    push_cast at hs
    obtain ⟨a, b, c, d⟩ := M
    simp only [conj] at hb hc hb' hc'
    have hxw : 1 ≤ x*w := by have := mul_nonneg hy hz; linarith
    have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h | h
      · exact h
      · rw [← h] at hxw; simp at hxw
    have hw0 : 0 < w := by
      rcases hw.lt_or_eq with h | h
      · exact h
      · rw [← h] at hxw; simp at hxw
    rcases le_or_gt x z with h1 | h1
    · -- first letter L
      have h2 : y ≤ w := by
        by_contra h; push Not at h
        have := mul_le_mul h1 h.le hw (hx.trans h1)
        linarith
      have hs1 : a + b < c + d := by
        by_contra h; push Not at h
        have e1 := mul_nonneg (mul_nonneg hx (hx.trans h1)) (show 0 ≤ a + b - c - d by linarith)
        have e2 := mul_nonneg (show 0 ≤ z - x by linarith)
          (show 0 ≤ c*x + b*z from add_nonneg (mul_nonneg hc.le hx) (mul_nonneg hb.le (hx.trans h1)))
        linarith
      have e : conj x y z w ⟨a, b, c, d⟩ = conj x y (z-x) (w-y) (nxt ⟨a, b, c, d⟩) := by
        rw [nxtL hs1]; simp only [conj, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      obtain ⟨n, hn⟩ := ih x y (z-x) (w-y) (nxt ⟨a, b, c, d⟩) hx hy (by linarith) (by linarith)
        (by linarith) (by linarith) (by rw [nxtL hs1]; exact hb) (by rw [nxtL hs1]; simp only; linarith)
        (by rw [← e]; exact hb') (by rw [← e]; exact hc')
      exact ⟨n+1, by rw [Function.iterate_succ_apply, hn, e]⟩
    · rcases le_or_gt w y with h2 | h2
      · -- first letter U
        have hs1 : c + d < a + b := by
          by_contra h; push Not at h
          have e1 := mul_nonneg (mul_nonneg hy hw) (show 0 ≤ c + d - a - b by linarith)
          have e2 := mul_nonneg (show 0 ≤ y - w by linarith)
            (show 0 ≤ c*y + b*w from add_nonneg (mul_nonneg hc.le hy) (mul_nonneg hb.le hw))
          linarith
        have e : conj x y z w ⟨a, b, c, d⟩ = conj (x-z) (y-w) z w (nxt ⟨a, b, c, d⟩) := by
          rw [nxtU hs1]; simp only [conj, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
        obtain ⟨n, hn⟩ := ih (x-z) (y-w) z w (nxt ⟨a, b, c, d⟩) (by linarith) (by linarith) hz hw
          (by linarith) (by linarith) (by rw [nxtU hs1]; simp only; linarith) (by rw [nxtU hs1]; exact hc)
          (by rw [← e]; exact hb') (by rw [← e]; exact hc')
        exact ⟨n+1, by rw [Function.iterate_succ_apply, hn, e]⟩
      · -- the identity
        have := mul_le_mul (show z + 1 ≤ x from h1) (show y + 1 ≤ w from h2) (by linarith) hx
        have hy0 : y = 0 := by linarith
        have hz0 : z = 0 := by linarith
        subst hy0 hz0
        have : x = 1 := by
          rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one w (by linarith : x*w = 1)) with h | h <;> linarith
        subst this
        have : w = 1 := by linarith
        subst this
        exact ⟨0, by simp [conj]⟩

/-- The sign pattern that never occurs. -/
theorem noturn {b c e x y z w : ℤ} (hb : 0 < b) (hc : 0 < c) (hx : 0 ≤ x) (hw : 0 ≤ w) (hy : 0 < y)
    (hz : 0 < z) (hd : y*z - x*w = 1) (h1 : 0 < c*x*x + e*x*z - b*z*z) (h2 : c*y*y + e*y*w - b*w*w < 0) :
    False := by
  have e1 := mul_nonneg h1.le (mul_nonneg hy.le hw)
  have e2 := mul_nonneg (show 0 ≤ -(c*y*y + e*y*w - b*w*w) by linarith) (mul_nonneg hx hz.le)
  have e3 : (c*x*x + e*x*z - b*z*z)*(y*w) + (-(c*y*y + e*y*w - b*w*w))*(x*z) = -(c*x*y + b*z*w) := by
    linear_combination -(c*x*y + b*z*w)*hd
  have e4 := mul_nonneg (mul_nonneg hc.le hx) hy.le
  have e5 := mul_nonneg (mul_nonneg hb.le hz.le) hw
  have e6 : c*x*y = 0 := by linarith
  have e7 : b*z*w = 0 := by linarith
  have hx0 : x = 0 := by
    rcases mul_eq_zero.1 e6 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hc.ne'
    · exact absurd h hy.ne'
  subst hx0
  have := mul_pos (mul_pos hb hz) hz
  linarith

theorem conj_neg (x y z w : ℤ) (M : M2) : conj (-x) (-y) (-z) (-w) M = conj x y z w M := by
  simp only [conj, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem conj_inv {x y z w : ℤ} (h : x*w - y*z = 1) (M : M2) : conj w (-y) (-z) x (conj x y z w M) = M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [conj, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (a*(x*w-y*z+1))*h
  · linear_combination (b*(x*w-y*z+1))*h
  · linear_combination (c*(x*w-y*z+1))*h
  · linear_combination (d*(x*w-y*z+1))*h

theorem river_aux {x y z w : ℤ} (h : x*w - y*z = 1) {M : M2} (hb : 0 < M.b) (hc : 0 < M.c)
    (hb' : 0 < (conj x y z w M).b) (hc' : 0 < (conj x y z w M).c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ n, nxt^[n] M = conj x y z w M) ∨ ∃ n, nxt^[n] (conj x y z w M) = M := by
  have f1 : (conj x y z w M).c = M.c*x*x + (M.d-M.a)*x*z - M.b*z*z := by simp only [conj]; ring
  have f2 : (conj x y z w M).b = -(M.c*y*y + (M.d-M.a)*y*w - M.b*w*w) := by simp only [conj]; ring
  rcases le_or_gt 0 z with hz | hz <;> rcases le_or_gt 0 w with hw | hw
  · exact .inl (forward (x+y+z+w).toNat x y z w M hx hy hz hw (Int.self_le_toNat _) h hb hc hb' hc')
  · have := mul_nonneg hx (show 0 ≤ -w by linarith)
    have := mul_nonneg hy hz
    linarith
  · rcases hy.lt_or_eq with hy | hy
    · rcases hx.lt_or_eq with hx | hx
      · -- `y > 0 > z`, `x > 0`, `w ≥ 0`
        have := mul_nonneg (show 0 ≤ y - 1 by linarith) (show 0 ≤ -z by linarith)
        rcases hw.lt_or_eq with hw | hw
        · have := mul_pos hx hw
          have := mul_pos hy (show 0 < -z by linarith)
          linarith
        · rw [f2, ← hw] at hb'
          have := mul_pos (mul_pos hc hy) hy
          linarith
      · rw [f1, ← hx] at hc'
        have := mul_pos (mul_pos hb (show 0 < -z by linarith)) (show 0 < -z by linarith)
        linarith
    · subst hy
      right
      have := conj_inv h M
      obtain ⟨n, hn⟩ := forward (w+(-0)+(-z)+x).toNat w (-0) (-z) x (conj x 0 z w M) hw (by simp)
        (by linarith) hx (Int.self_le_toNat _) (by linarith) hb' hc' (by rw [this]; exact hb)
        (by rw [this]; exact hc)
      exact ⟨n, by rw [hn, this]⟩
  · exfalso
    rcases hy.lt_or_eq with hy | hy
    · refine noturn (b := M.b) (c := M.c) (e := -(M.d-M.a)) hb hc hx (show 0 ≤ -w by linarith) hy
        (show 0 < -z by linarith) (by linarith) ?_ ?_
      · linarith
      · linarith
    · have := mul_nonneg hx (show 0 ≤ -w by linarith)
      rw [← hy] at h; linarith

theorem river_aux2 {x y z w : ℤ} (h : x*w - y*z = 1) {M : M2} (hb : 0 < M.b) (hc : 0 < M.c)
    (hb' : 0 < (conj x y z w M).b) (hc' : 0 < (conj x y z w M).c) (hx : 0 ≤ x) (hy : y < 0) :
    (∃ n, nxt^[n] M = conj x y z w M) ∨ ∃ n, nxt^[n] (conj x y z w M) = M := by
  have f1 : (conj x y z w M).c = M.c*x*x + (M.d-M.a)*x*z - M.b*z*z := by simp only [conj]; ring
  have f2 : (conj x y z w M).b = -(M.c*y*y + (M.d-M.a)*y*w - M.b*w*w) := by simp only [conj]; ring
  rcases le_or_gt 0 w with hw | hw
  · have e := conj_inv h M
    have := river_aux (x := w) (y := -y) (z := -z) (w := x) (by linarith) hb' hc'
      (by rw [e]; exact hb) (by rw [e]; exact hc) hw (by linarith)
    rw [e] at this
    exact this.symm
  · exfalso
    have hz : 0 < z := by
      by_contra hz
      have := mul_nonneg hx (show 0 ≤ -w by linarith)
      have := mul_nonneg (show 0 ≤ -y by linarith) (show 0 ≤ -z by linarith)
      linarith
    refine noturn (b := M.b) (c := M.c) (e := M.d-M.a) hb hc hx (show 0 ≤ -w by linarith)
      (show 0 < -y by linarith) hz (by linarith) ?_ ?_
    · linarith
    · linarith

/-- Two river matrices conjugate by a determinant 1 matrix: one is a forward iterate of the other. -/
theorem river {x y z w : ℤ} (h : x*w - y*z = 1) {M : M2} (hb : 0 < M.b) (hc : 0 < M.c)
    (hb' : 0 < (conj x y z w M).b) (hc' : 0 < (conj x y z w M).c) :
    (∃ n, nxt^[n] M = conj x y z w M) ∨ ∃ n, nxt^[n] (conj x y z w M) = M := by
  have e := conj_neg x y z w M
  have h' : (-x)*(-w) - (-y)*(-z) = 1 := by linarith
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · exact river_aux h hb hc hb' hc' hx hy
  · exact river_aux2 h hb hc hb' hc' hx hy
  · rcases hy.lt_or_eq with hy | hy
    · have := river_aux2 h' hb hc (by rw [e]; exact hb') (by rw [e]; exact hc') (by linarith) (by linarith)
      rwa [e] at this
    · have := river_aux h' hb hc (by rw [e]; exact hb') (by rw [e]; exact hc') (by linarith) (by linarith)
      rwa [e] at this
  · have := river_aux h' hb hc (by rw [e]; exact hb') (by rw [e]; exact hc') (by linarith) (by linarith)
    rwa [e] at this

/-- When both ends of a river step are nonnegative, the step is one move. -/
theorem SS.shear {t p : ℤ} (hp : 0 < p) {M : M2} (hR : Riv t p M) (hM : M.NN) (hN : (nxt M).NN) :
    SS M (nxt M) := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨h1, h2, h3, h4⟩ := hR
  obtain ⟨k1, k2, k3, k4⟩ := hM
  simp only at h1 h2 h3 h4 k1 k2 k3 k4
  rcases lt_trichotomy (a + b) (c + d) with h | h | h
  · rw [nxtL h] at hN ⊢
    obtain ⟨g1, g2, g3, g4⟩ := hN
    simp only at g1 g2 g3 g4
    have hca : 0 ≤ c - a := by
      by_contra hc
      have e1 := mul_nonneg h1.le (show 0 ≤ a - c by linarith)
      have e2 := mul_nonneg k1 g4
      linarith
    have := SS.fac 1 0 1 1 a b (c-a) (d-b) ⟨by simp, le_rfl, by simp, by simp, k1, k2, hca, g4⟩
    convert this using 2 <;> ring
  · rw [nxt0 h.symm]; exact SS.refl _
  · rw [nxtU h] at hN ⊢
    obtain ⟨g1, g2, g3, g4⟩ := hN
    simp only at g1 g2 g3 g4
    have hca : 0 ≤ b - d := by
      by_contra hc
      have e1 := mul_nonneg h2.le (show 0 ≤ d - b by linarith)
      have e2 := mul_nonneg k4 g1
      linarith
    have := SS.fac 1 1 0 1 (a-c) (b-d) c d ⟨by simp, by simp, le_rfl, by simp, g1, hca, k3, k4⟩
    convert this using 2 <;> ring

/-! ### Walking along the river -/

/-- From `G`, the first nonnegative matrix on the forward walk (if any) is equivalent to `M0`. -/
def Br (M0 G : M2) : Prop :=
  ∀ n, (nxt^[n] G).NN → ∃ i ≤ n, (nxt^[i] G).NN ∧ SS M0 (nxt^[i] G)

theorem Br.done {M0 G : M2} (h : G.NN) (hs : SS M0 G) : Br M0 G :=
  fun _ _ => ⟨0, Nat.zero_le _, h, hs⟩

theorem Br.step {M0 G : M2} (h : ¬ G.NN) (hs : Br M0 (nxt G)) : Br M0 G := by
  intro n hn
  cases n with
  | zero => exact absurd hn h
  | succ n =>
    obtain ⟨i, hi, h1, h2⟩ := hs n hn
    exact ⟨i+1, by omega, h1, h2⟩

theorem Br.stuck {M0 G : M2} (h : ¬ G.NN) (hs : nxt G = G) : Br M0 G := by
  intro n hn
  rw [Function.iterate_fixed hs] at hn
  exact absurd hn h

theorem Br.P {M0 G : M2} (hM : M0.NN) (h : Br M0 G) : Br M0.P G.P := by
  intro n hn
  rw [iter_P] at hn
  obtain ⟨i, hi, h1, h2⟩ := h n hn.P
  exact ⟨i, hi, by rw [iter_P]; exact h1.P, by rw [iter_P]; exact SS.PP hM h1 h2⟩

/-- If every nonnegative matrix met on the way is bridged to the next one, the ends are equivalent.
`X` marks exceptional starts, which the walk must avoid. -/
theorem walk {t p : ℤ} (X : M2 → Prop) (h : ∀ M, Riv t p M → M.NN → ¬ X M → Br M (nxt M)) (n : ℕ) :
    ∀ M, Riv t p M → M.NN → (nxt^[n] M).NN → (∀ i < n, ¬ X (nxt^[i] M)) → SS M (nxt^[n] M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM h0 hn hX
    cases n with
    | zero => exact SS.refl _
    | succ n =>
      obtain ⟨i, hi, h1, h2⟩ := h M hM h0 (hX 0 (by omega)) n hn
      have e : nxt^[n+1] M = nxt^[n-i] (nxt^[i+1] M) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have e' : ∀ j, nxt^[j] (nxt^[i+1] M) = nxt^[j+(i+1)] M := fun j => by
        rw [← Function.iterate_add_apply]
      rw [e] at hn ⊢
      refine h2.trans (ih (n-i) (by omega) (nxt^[i+1] M) (hM.iter _) h1 hn fun j hj => ?_)
      rw [e']; exact hX _ (by omega)

/-- All matrices of the class are equivalent once every nonnegative matrix is bridged. -/
theorem connect {t p : ℤ} (hn : ∀ n M, Riv t p M → M.NN → (nxt^[n] M).NN → SS M (nxt^[n] M))
    {x y z w : ℤ} (h : x*w - y*z = 1 ∨ x*w - y*z = -1) {M : M2} (hM : Riv t p M) (h0 : M.NN) {N : M2}
    (hN : Riv t p N) (h1 : N.NN)
    (e1 : x*N.a+y*N.c = M.a*x+M.b*z) (e2 : x*N.b+y*N.d = M.a*y+M.b*w)
    (e3 : z*N.a+w*N.c = M.c*x+M.d*z) (e4 : z*N.b+w*N.d = M.c*y+M.d*w) : SS M N := by
  rcases h with h | h
  · have e : conj x y z w M = N := by
      obtain ⟨a, b, c, d⟩ := N
      simp only at e1 e2 e3 e4
      simp only [conj, M2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination -w*e1 + y*e3 + a*h
      · linear_combination -w*e2 + y*e4 + b*h
      · linear_combination z*e1 - x*e3 + c*h
      · linear_combination z*e2 - x*e4 + d*h
    rcases river h hM.1 hM.2.1 (by rw [e]; exact hN.1) (by rw [e]; exact hN.2.1) with ⟨n, hn'⟩ | ⟨n, hn'⟩
    · rw [e] at hn'
      rw [← hn'] at h1 ⊢; exact hn n M hM h0 h1
    · rw [e] at hn'
      rw [← hn'] at h0 ⊢; exact (hn n N hN h1 h0).symm
  · -- determinant -1: compose with the swap
    refine SS.trans ?_ (SS.swap N h1).symm
    have h' : y*z - x*w = 1 := by linarith
    have e : conj y x w z M = N.P := by
      obtain ⟨a, b, c, d⟩ := N
      simp only at e1 e2 e3 e4
      simp only [conj, M2.P, M2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination -z*e2 + x*e4 + d*h'
      · linear_combination -z*e1 + x*e3 + c*h'
      · linear_combination w*e2 - y*e4 + b*h'
      · linear_combination w*e1 - y*e3 + a*h'
    have hN' := hN.P
    have h1' := h1.P
    rcases river h' hM.1 hM.2.1 (by rw [e]; exact hN'.1) (by rw [e]; exact hN'.2.1) with ⟨n, hn'⟩ | ⟨n, hn'⟩
    · rw [e] at hn'
      rw [← hn'] at h1' ⊢; exact hn n M hM h0 h1'
    · rw [e] at hn'
      rw [← hn'] at h0 ⊢; exact (hn n _ hN' h1' h0).symm

end SSEBand
