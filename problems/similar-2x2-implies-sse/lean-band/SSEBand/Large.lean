import SSEBand.Bridges
import SSEBand.Chains
import SSEBand.Jeandel
import SSEBand.River

/-!
Section 5 of the note: `t ≥ 22`. `br_large` bridges every run of the river except, at `p = 3t + 5`, the run that
starts at `R0 = [[1, 2], [2t+2, t-1]]` and its swap image; `large` deals with that one by periodicity.
-/

namespace SSEBand

/-- `neg` with the ends given up to rewriting, upside down (bottom right entry negative). -/
theorem neg' (α β γ η n B Q H : ℤ) (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hW : α*η - β*γ = 1) (hn : 0 ≤ n) (hB : 0 ≤ B) (hH : 0 ≤ H) {M N : M2} (hM : M.NN) (hN : N.NN)
    (e1 : N.P = ⟨-n*α+B*γ, -n*β+B*η, Q*α+H*γ, Q*β+H*η⟩)
    (e2 : M.P = ⟨α*(-n)+β*Q, α*B+β*H, γ*(-n)+η*Q, γ*B+η*H⟩) : SS M N := by
  have h1 := hN.P
  have h2 := hM.P
  rw [e1] at h1
  rw [e2] at h2
  have := neg α β γ η n B Q H hα hβ hγ hη hW hn hB hH h1.1 h1.2.1 h2.1
  rw [← e1, ← e2] at this
  exact (SS.PP hN.P hM.P this).symm

/-- Equality of explicit quadruples. -/
macro "m2" : tactic => `(tactic|
  (show M2.mk _ _ _ _ = M2.mk _ _ _ _; congr 1 <;> first | rfl | ring1 | linarith))
/-- Nonnegativity of an explicit quadruple. -/
macro "nn" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith))
/-- An explicit quadruple has a negative entry. -/
macro "bad" : tactic => `(tactic|
  (rintro ⟨h1, h2, h3, h4⟩; simp only at h1 h2 h3 h4; linarith))

/-- `K0 ~ K0ᵀ`, swapped. -/
theorem K0_transpose {t p : ℤ} (ht : 0 ≤ t) (hp : 0 ≤ p) : SS ⟨t, 1, p, 0⟩ ⟨t, p, 1, 0⟩ := by
  have := SS.fac t 1 1 0 1 0 0 p ⟨ht, by simp, by simp, le_rfl, by simp, le_rfl, le_rfl, hp⟩
  convert this.symm using 1 <;> m2

/-! ### Single gaps -/

/-- Runs of length one: `b = d + k`, and `c'` is the lower left entry of the bad matrix. -/
theorem single {a d k c' t p : ℤ} (ht : 22 ≤ t) (hp : p ≤ 4*t) (hp' : 3*t < p) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hk : 1 ≤ k) (hk3 : k ≤ 3) (had : a + d = t) (hdet : (d+k)*c' + k*(t+k) = p) (h1 : k ≤ c') (h2 : c' ≤ t+k) :
    SS ⟨a, d+k, c'+a+k, d⟩ ⟨a+d+k-c', a+2*d+3*k-c', c', c'-k⟩ := by
  by_cases h : k + c' ≤ a
  · exact neg' 2 1 1 1 k (c'+k) (d+2*k) (a-k-c') (by simp) (by simp) (by simp) (by simp) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by nn) (by nn) (by m2) (by m2)
  · have key : k = 1 ∧ 2 ≤ d+k ∧ 2 ≤ c' ∧ (2*(d+k+c'-t) ≤ d+k-1 ∨ 2*(d+k+c'-t) ≤ c'-1) := by
      by_cases hb : 4 ≤ d+k
      · by_cases hc : 4 ≤ c'
        · exfalso
          have e1 := mul_nonneg (show 0 ≤ d+k-4 by linarith) (show 0 ≤ c'-4 by linarith)
          have e2 : t + 1 ≤ k*(t+k) := by nlinarith
          linarith
        · have : c' = 1 ∨ c' = 2 ∨ c' = 3 := by omega
          have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> omega
      · obtain ⟨b, hb'⟩ : ∃ b, b = d+k := ⟨_, rfl⟩
        rw [← hb'] at hdet hb ⊢
        have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
        have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> omega
    obtain ⟨rfl, hb, hc, h3 | h3⟩ := key
    · have := thmF 1 (d+1+c'-t) 1 (d+2) (c'+1) 0 (d+1+c'-t) d 1 le_rfl le_rfl (by linarith) le_rfl
        (by linarith) (by ring) (by linarith) (by ring) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      convert this.symm using 1 <;> m2
    · have := thmF 1 (d+1+c'-t) 1 (c'+1) (d+2) 0 (d+1+c'-t) (c'-1) 1 le_rfl le_rfl (by linarith) le_rfl
        (by linarith) (by ring) (by linarith) (by ring) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      convert this.T using 1 <;> m2

/-! ### Bridges for the long runs -/

/-- `e = 1, …, 6`. At `e = 5` this uses Jeandel's chain. -/
theorem short {t e : ℤ} (ht : 22 ≤ t) (h1 : 1 ≤ e) (h6 : e ≤ 6) :
    SS ⟨6-e, t+e-4, 9-e, t+e-6⟩ ⟨t, 3*t+e, 1, 0⟩ := by
  by_cases h5 : e = 5
  · subst h5
    have j := (jeandel 0 (t-2) 1 le_rfl (by linarith) zero_le_one).T
    have k := SS.fac 1 0 1 1 0 1 (3*t+5) (t-1) ⟨by simp, le_rfl, by simp, by simp, le_rfl, by simp, by linarith,
      by linarith⟩
    have s := SS.swap ⟨t, 3*t+5, 1, 0⟩ (by nn)
    have j' : SS ⟨6-5, t+5-4, 9-5, t+5-6⟩ ⟨1, 1, 4*t+4, t-1⟩ := by convert j using 1 <;> m2
    have k' : SS (M2.P ⟨t, 3*t+5, 1, 0⟩) ⟨1, 1, 4*t+4, t-1⟩ := by convert k using 1 <;> m2
    exact j'.trans (s.trans k').symm
  · obtain ⟨q, h, hq, hq3, hh, hqh⟩ : ∃ q h : ℤ, 1 ≤ q ∧ q ≤ 3 ∧ 0 ≤ h ∧ 2*q = e + 3*h := by
      have : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      exacts [⟨2, 1, by norm_num⟩, ⟨1, 0, by norm_num⟩, ⟨3, 1, by norm_num⟩, ⟨2, 0, by norm_num⟩,
        ⟨3, 0, by norm_num⟩]
    obtain ⟨b1, b2, hb, hb2, hb1⟩ : ∃ b1 b2 : ℤ, 2*b1 + 3*b2 = t+e ∧ 2 ≤ b2 ∧ 5 ≤ b1 := by
      rcases Int.emod_two_eq_zero_or_one (t+e) with h | h
      · exact ⟨(t+e-6)/2, 2, by omega, by omega, by omega⟩
      · exact ⟨(t+e-9)/2, 3, by omega, by omega, by omega⟩
    have := thmF 2 e 2 (t+e) 3 h q b1 b2 (by norm_num) (by norm_num) (by norm_num) hh hq (by linarith) hq3
      (by linarith) hb2 (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    convert this.symm using 1 <;> m2

/-- `e ≥ 12`, from `K0`. -/
theorem long1 {t e : ℤ} (h1 : 12 ≤ e) (h2 : e ≤ t) :
    SS ⟨t, 1, 3*t+e, 0⟩ ⟨t+12-e, t+16-e, e-9, e-12⟩ :=
  neg' 4 3 1 1 3 e 4 (t-e) (by simp) (by simp) (by simp) (by simp) (by norm_num) (by simp)
    (by linarith) (by linarith) (by nn) (by nn) (by m2) (by m2)

/-- `e = 2 s + 1 ≥ 15`, from `R0`. -/
theorem long2 {t s : ℤ} (h1 : 7 ≤ s) (h2 : 2*s+1 ≤ t) :
    SS ⟨t-1, 2, 2*t+s, 1⟩ ⟨t+7-s, t+12-s, s-4, s-7⟩ :=
  neg' 3 2 1 1 3 (s+2) 5 (t-3-s) (by simp) (by simp) (by simp) (by simp) (by norm_num) (by simp)
    (by linarith) (by linarith) (by nn) (by nn) (by m2) (by m2)

/-! ### The long runs -/

/-- One step `L` of the walk from a bad matrix. -/
theorem Br.L {M0 : M2} {a b c d a' b' c' d' : ℤ} (hbad : a < 0 ∨ d < 0) (h : a + b < c + d)
    (e : a' = a+b ∧ b' = b ∧ c' = c+d-a-b ∧ d' = d-b) (hs : Br M0 ⟨a', b', c', d'⟩) : Br M0 ⟨a, b, c, d⟩ := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  refine Br.step ?_ (by rw [nxtL h]; exact hs)
  rintro ⟨h1, _, _, h4⟩
  simp only at h1 h4
  omega

/-- One step `U` of the walk from a bad matrix. -/
theorem Br.U {M0 : M2} {a b c d a' b' c' d' : ℤ} (hbad : a < 0 ∨ d < 0) (h : c + d < a + b)
    (e : a' = a-c ∧ b' = a+b-c-d ∧ c' = c ∧ d' = c+d) (hs : Br M0 ⟨a', b', c', d'⟩) : Br M0 ⟨a, b, c, d⟩ := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  refine Br.step ?_ (by rw [nxtU h]; exact hs)
  rintro ⟨h1, _, _, h4⟩
  simp only at h1 h4
  omega

/-- The walk is stuck at a bad matrix (a lake). -/
theorem Br.lake {M0 : M2} {a b c d : ℤ} (hbad : a < 0 ∨ d < 0) (h : c + d = a + b) : Br M0 ⟨a, b, c, d⟩ := by
  refine Br.stuck ?_ (nxt0 h)
  rintro ⟨h1, _, _, h4⟩
  simp only at h1 h4
  omega

theorem runK {t e : ℤ} (ht : 22 ≤ t) (h1 : 1 ≤ e) (h2 : e ≤ t) :
    Br ⟨t, 1, 3*t+e, 0⟩ ⟨t+1, 1, 2*t+e-1, -1⟩ := by
  have hM : M2.NN ⟨t, 1, 3*t+e, 0⟩ := by nn
  have hK := K0_transpose (t := t) (p := 3*t+e) (by linarith) (by linarith)
  have hKP : SS ⟨t, 1, 3*t+e, 0⟩ ⟨0, 1, 3*t+e, t⟩ := hK.trans (SS.swap _ (by nn))
  refine Br.L (a' := t+2) (b' := 1) (c' := t+e-4) (d' := -2) (by omega) (by omega) (by omega) ?_
  rcases lt_trichotomy e 9 with h | rfl | h
  · refine Br.U (a' := 6-e) (b' := 9-e) (c' := t+e-4) (d' := t+e-6) (by omega) (by omega) (by omega) ?_
    by_cases h6 : e ≤ 6
    · exact Br.done (by nn) (short ht h1 h6).T.symm
    · have : e = 7 ∨ e = 8 := by omega
      rcases this with rfl | rfl
      · refine Br.L (a' := 1) (b' := 2) (c' := 2*t+3) (d' := t-1) (by omega) (by omega) (by omega) ?_
        exact Br.done (by nn) (hKP.trans (thm1 t (by linarith)))
      · refine Br.L (a' := -1) (b' := 1) (c' := 2*t+7) (d' := t+1) (by omega) (by omega) (by omega) ?_
        refine Br.L (a' := 0) (b' := 1) (c' := 3*t+8) (d' := t) (by omega) (by omega) (by omega) ?_
        exact Br.done (by nn) hKP
  · exact Br.lake (by omega) (by omega)
  · refine Br.L (a' := t+3) (b' := 1) (c' := e-9) (d' := -3) (by omega) (by omega) (by omega) ?_
    refine Br.U (a' := t+12-e) (b' := t+16-e) (c' := e-9) (d' := e-12) (by omega) (by omega) (by omega) ?_
    by_cases h12 : 12 ≤ e
    · exact Br.done (by nn) (long1 h12 h2)
    · have : e = 10 ∨ e = 11 := by omega
      rcases this with rfl | rfl
      · refine Br.U (a' := t+1) (b' := 2*t+9) (c' := 1) (d' := -1) (by omega) (by omega) (by omega) ?_
        refine Br.U (a' := t) (b' := 3*t+10) (c' := 1) (d' := 0) (by omega) (by omega) (by omega) ?_
        exact Br.done (by nn) hK
      · refine Br.U (a' := t-1) (b' := 2*t+5) (c' := 2) (d' := 1) (by omega) (by omega) (by omega) ?_
        exact Br.done (by nn) (neg' 7 3 2 1 3 11 7 (t-22) (by simp) (by simp) (by simp) (by simp)
          (by norm_num) (by simp) (by simp) (by linarith) hM (by nn) (by m2) (by m2))

theorem runR {t s : ℤ} (ht : 22 ≤ t) (h1 : 3 ≤ s) (h2 : 2*s+1 ≤ t) :
    Br ⟨t-1, 2, 2*t+s, 1⟩ ⟨t+1, 2, t+s, -1⟩ := by
  have hM : M2.NN ⟨t-1, 2, 2*t+s, 1⟩ := by nn
  rcases lt_trichotomy s 4 with h | rfl | h
  · obtain rfl : s = 3 := by omega
    refine Br.U (a' := -2) (b' := 1) (c' := t+3) (d' := t+2) (by omega) (by omega) (by omega) ?_
    refine Br.L (a' := -1) (b' := 1) (c' := 2*t+6) (d' := t+1) (by omega) (by omega) (by omega) ?_
    refine Br.L (a' := 0) (b' := 1) (c' := 3*t+7) (d' := t) (by omega) (by omega) (by omega) ?_
    refine Br.done (by nn) ?_
    have a1 := SS.swap ⟨t-1, 2, 2*t+3, 1⟩ hM
    have a2 := (thm1 t (by linarith)).T.symm
    have a3 := (K0_transpose (t := t) (p := 3*t+7) (by linarith) (by linarith)).symm
    have a4 := SS.PP (by nn) (by nn) a3
    have a5 : SS ⟨0, 3*t+7, 1, t⟩ ⟨0, 1, 3*t+7, t⟩ :=
      (SS.swap ⟨0, 3*t+7, 1, t⟩ (by nn)).trans
        ((K0_transpose (t := t) (p := 3*t+7) (by linarith) (by linarith)).trans
          (SS.swap ⟨t, 3*t+7, 1, 0⟩ (by nn)))
    exact a1.trans (a2.trans a5)
  · exact Br.lake (by omega) (by omega)
  · refine Br.L (a' := t+3) (b' := 2) (c' := s-4) (d' := -3) (by omega) (by omega) (by omega) ?_
    refine Br.U (a' := t+7-s) (b' := t+12-s) (c' := s-4) (d' := s-7) (by omega) (by omega) (by omega) ?_
    by_cases h7 : 7 ≤ s
    · exact Br.done (by nn) (long2 h7 h2)
    · have : s = 5 ∨ s = 6 := by omega
      rcases this with rfl | rfl
      · refine Br.U (a' := t+1) (b' := 2*t+10) (c' := 1) (d' := -1) (by omega) (by omega) (by omega) ?_
        refine Br.U (a' := t) (b' := 3*t+11) (c' := 1) (d' := 0) (by omega) (by omega) (by omega) ?_
        exact Br.done (by nn) (neg' 7 2 3 1 3 7 11 (t-22) (by simp) (by simp) (by simp) (by simp)
          (by norm_num) (by simp) (by simp) (by linarith) hM (by nn) (by m2) (by m2))
      · refine Br.U (a' := t-1) (b' := 2*t+6) (c' := 2) (d' := 1) (by omega) (by omega) (by omega) ?_
        exact Br.done (by nn) (neg' 5 2 2 1 3 8 8 (t-17) (by simp) (by simp) (by simp) (by simp)
          (by norm_num) (by simp) (by simp) (by linarith) hM (by nn) (by m2) (by m2))

/-- `c' = 1`, `k = 2`. -/
theorem runC21 {t e : ℤ} (ht : 22 ≤ t) (h1 : 1 ≤ e) (h2 : e ≤ 6) :
    Br ⟨6-e, t+e-4, 9-e, t+e-6⟩ ⟨t+2, t+e-4, 1, -2⟩ := by
  refine Br.U (a' := t+1) (b' := 2*t+e-1) (c' := 1) (d' := -1) (by omega) (by omega) (by omega) ?_
  refine Br.U (a' := t) (b' := 3*t+e) (c' := 1) (d' := 0) (by omega) (by omega) (by omega) ?_
  exact Br.done (by nn) (short ht h1 h2)

/-- `c' = 1`, `k = 3`. -/
theorem runC31 {t e : ℤ} (h1 : 12 ≤ e) (h2 : e ≤ t) :
    Br ⟨t+12-e, e-9, t+16-e, e-12⟩ ⟨t+3, e-9, 1, -3⟩ := by
  refine Br.U (a' := t+2) (b' := t+e-4) (c' := 1) (d' := -2) (by omega) (by omega) (by omega) ?_
  refine Br.U (a' := t+1) (b' := 2*t+e-1) (c' := 1) (d' := -1) (by omega) (by omega) (by omega) ?_
  refine Br.U (a' := t) (b' := 3*t+e) (c' := 1) (d' := 0) (by omega) (by omega) (by omega) ?_
  exact Br.done (by nn) (long1 h1 h2).T.symm

/-- `c' = 2`, `k = 3`. -/
theorem runC32 {t s : ℤ} (h1 : 7 ≤ s) (h2 : 2*s+1 ≤ t) :
    Br ⟨t+7-s, s-4, t+12-s, s-7⟩ ⟨t+3, s-4, 2, -3⟩ := by
  refine Br.U (a' := t+1) (b' := t+s) (c' := 2) (d' := -1) (by omega) (by omega) (by omega) ?_
  refine Br.U (a' := t-1) (b' := 2*t+s) (c' := 2) (d' := 1) (by omega) (by omega) (by omega) ?_
  exact Br.done (by nn) (long2 h1 h2).T.symm

/-! ### All runs -/

/-- The exceptional start at `p = 3t + 5`. -/
def S0 (t : ℤ) : M2 := ⟨t-1, 2, 2*t+2, 1⟩

theorem br_L {t p : ℤ} (ht : 22 ≤ t) (hp1 : 3*t < p) (hp2 : p ≤ 4*t) {M : M2} (hR : Riv t p M) (hM : M.NN)
    (hL : M.a + M.b < M.c + M.d) (hX : p = 3*t+5 → M ≠ S0 t) : Br M (nxt M) := by
  by_cases hN : (nxt M).NN
  · exact Br.done hN (SS.shear (by linarith) hR hM hN)
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨h1, h2, h3, h4⟩ := hR
  obtain ⟨k1, k2, k3, k4⟩ := hM
  simp only at h1 h2 h3 h4 k1 k2 k3 k4 hL
  rw [nxtL hL] at hN ⊢
  have hdb : d < b := by
    by_contra h
    exact hN ⟨by simp only; linarith, k2, by simp only; linarith, by simp only; linarith⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = d + k := ⟨b-d, by ring⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + a + k := ⟨c-a-k, by ring⟩
  have hk : 1 ≤ k := by omega
  have hc : 1 ≤ c' := by omega
  have hdet : (d+k)*c' + k*(t+k) = p := by rw [← h3, ← h4]; ring
  have hbc : 1 ≤ (d+k)*c' := by have := mul_pos h1 (show 0 < c' by omega); omega
  have hk3 : k ≤ 3 := by
    by_contra h
    have := mul_le_mul (show 4 ≤ k by omega) (show t+4 ≤ t+k by omega) (by omega) (by omega)
    linarith
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have ea : a = t - d := by linarith
  rcases lt_or_ge c' k with h | h
  · -- the bad run starts next to its lower left corner
    have hcases : (c' = 1 ∧ k = 2) ∨ (c' = 1 ∧ k = 3) ∨ (c' = 2 ∧ k = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ed : d = t + (p-3*t) - 6 := by linarith
      convert runC21 (t := t) (e := p-3*t) ht (by omega) (by omega) using 1 <;>
        (rw [M2.mk.injEq]; omega)
    · have ed : d = (p-3*t) - 12 := by linarith
      convert runC31 (t := t) (e := p-3*t) (by omega) (by omega) using 1 <;>
        (rw [M2.mk.injEq]; omega)
    · convert runC32 (t := t) (s := d+7) (by omega) (by omega) using 1 <;>
        (rw [M2.mk.injEq]; omega)
  · rcases le_or_gt c' (t+k) with h' | h'
    · -- a single gap
      have := single ht hp2 hp1 k1 k4 hk hk3 h3 hdet h h'
      refine Br.U (a' := a+d+k-c') (b' := a+2*d+3*k-c') (c' := c') (d' := c'-k) (by omega) (by omega)
        (by omega) (Br.done ?_ this)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · -- the run starts at `K0` or `R0`
      have hb2 : k = 1 ∧ d + k ≤ 2 := by
        have e1 : (d+k)*(t+k+1) ≤ (d+k)*c' := mul_le_mul_of_nonneg_left (by omega) h1.le
        rcases hk' with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          by_contra hh
          have := mul_le_mul_of_nonneg_right (show 3 ≤ d+1 by omega) (show 0 ≤ t+1+1 by omega)
          linarith
        · have := mul_le_mul_of_nonneg_right (show 2 ≤ d+2 by omega) (show 0 ≤ t+2+1 by omega)
          linarith
        · have := mul_le_mul_of_nonneg_right (show 3 ≤ d+3 by omega) (show 0 ≤ t+3+1 by omega)
          linarith
      obtain ⟨rfl, hd2⟩ := hb2
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl
      · convert runK (t := t) (e := p-3*t) ht (by omega) (by omega) using 1 <;>
          (rw [M2.mk.injEq]; omega)
      · have hs : c' - t ≠ 2 := by
          intro hs
          refine hX (by omega) ?_
          rw [S0, M2.mk.injEq]; omega
        convert runR (t := t) (s := c'-t) ht (by omega) (by omega) using 1 <;>
          (rw [M2.mk.injEq]; omega)

theorem br_large {t p : ℤ} (ht : 22 ≤ t) (hp1 : 3*t < p) (hp2 : p ≤ 4*t) {M : M2} (hR : Riv t p M) (hM : M.NN)
    (hX : p = 3*t+5 → ¬ (M = S0 t ∨ M = (S0 t).P)) : Br M (nxt M) := by
  rcases lt_trichotomy (M.a + M.b) (M.c + M.d) with h | h | h
  · exact br_L ht hp1 hp2 hR hM h fun hp e => hX hp (.inl e)
  · have : nxt M = M := nxt0 h.symm
    rw [this]; exact Br.done hM (SS.refl _)
  · have := (br_L ht hp1 hp2 hR.P hM.P (by simp only [M2.P]; linarith) fun hp e => hX hp
      (.inr (by rw [← e, M2.P_P]))).P hM.P
    rw [nxt_P] at this
    exact this

/-! ### The exceptional run at `p = 3t + 5`, by periodicity (cited input 5 of the note) -/

theorem nxt_inj {t p : ℤ} {M N : M2} (hM : Riv t p M) (hN : Riv t p N) (h1 : M.a+M.b ≠ M.c+M.d)
    (h2 : N.a+N.b ≠ N.c+N.d) (h : nxt M = nxt N) : M = N := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨a', b', c', d'⟩ := N
  obtain ⟨m1, m2, _, _⟩ := hM
  obtain ⟨n1, n2, _, _⟩ := hN
  simp only at m1 m2 n1 n2 h1 h2
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
  · rw [nxtL h1, nxtL h2, M2.mk.injEq] at h; rw [M2.mk.injEq]; omega
  · rw [nxtL h1, nxtU h2, M2.mk.injEq] at h; omega
  · rw [nxtU h1, nxtL h2, M2.mk.injEq] at h; omega
  · rw [nxtU h1, nxtU h2, M2.mk.injEq] at h; rw [M2.mk.injEq]; omega

/-- There are finitely many river matrices of given trace and determinant. -/
theorem riv_finite {t p : ℤ} (ht : 0 ≤ t) (hp : 0 < p) : Finite {M : M2 // Riv t p M} := by
  have key : ∀ M : M2, Riv t p M → (-(t*t+p+t) ≤ M.a ∧ M.a ≤ t*t+p+t) ∧ (-(t*t+p+t) ≤ M.b ∧ M.b ≤ t*t+p+t) ∧
      (-(t*t+p+t) ≤ M.c ∧ M.c ≤ t*t+p+t) ∧ (-(t*t+p+t) ≤ M.d ∧ M.d ≤ t*t+p+t) := by
    rintro ⟨a, b, c, d⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    have htt := mul_nonneg ht ht
    have hbc := mul_pos h1 h2
    have e1 : b*c ≤ t*t + p := by
      have := mul_self_nonneg (a-d)
      have := mul_self_nonneg (a+d)
      have : t*t = (a+d)*(a+d) := by rw [h3]
      linarith
    have e2 : b ≤ b*c := le_mul_of_one_le_right h1.le h2
    have e3 : c ≤ b*c := le_mul_of_one_le_left h2.le h1
    have bd : ∀ x y : ℤ, x + y = t → -p < x*y → x < t + p := by
      intro x y hxy hlt
      by_contra h
      have hy : p ≤ -y := by linarith
      have := mul_le_mul (show 1 ≤ x by omega) hy hp.le (by omega)
      linarith
    have a1 := bd a d h3 (by linarith)
    have a2 := bd d a (by linarith) (by linarith)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  let K := t*t+p+t
  let f : {M : M2 // Riv t p M} → Set.Icc (-K) K × Set.Icc (-K) K × Set.Icc (-K) K × Set.Icc (-K) K := fun M =>
    (⟨M.1.a, (key _ M.2).1⟩, ⟨M.1.b, (key _ M.2).2.1⟩, ⟨M.1.c, (key _ M.2).2.2.1⟩, ⟨M.1.d, (key _ M.2).2.2.2⟩)
  refine Finite.of_injective f fun M N h => ?_
  obtain ⟨⟨a, b, c, d⟩, hM⟩ := M
  obtain ⟨⟨a', b', c', d'⟩, hN⟩ := N
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain rfl : a = a' := congrArg Subtype.val h1
  obtain rfl : b = b' := congrArg Subtype.val h2
  obtain rfl : c = c' := congrArg Subtype.val h3
  obtain rfl : d = d' := congrArg Subtype.val h4
  rfl

/-- At `p = 3t + 5` the discriminant is not a square, so the walk never gets stuck. -/
theorem not_stuck {t : ℤ} (ht : 22 ≤ t) {M : M2} (hR : Riv t (3*t+5) M) : M.a+M.b ≠ M.c+M.d := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨h1, h2, h3, h4⟩ := hR
  simp only at h1 h2 h3 h4 ⊢
  intro h
  have e : (b+c)*(b+c) = t*t + 12*t + 20 := by
    have : a - d = c - b := by linarith
    have e1 : (a-d)*(a-d) = (c-b)*(c-b) := by rw [this]
    have e2 : t*t = (a+d)*(a+d) := by rw [h3]
    linarith
  rcases le_or_gt (b+c) (t+5) with g | g
  · have := mul_le_mul g g (by linarith) (by linarith)
    linarith
  · have g' : t+6 ≤ b+c := by omega
    have := mul_le_mul g' g' (by linarith) (by linarith)
    linarith

theorem periodic {t : ℤ} (ht : 22 ≤ t) {M : M2} (hR : Riv t (3*t+5) M) : ∃ n, 0 < n ∧ nxt^[n] M = M := by
  have := riv_finite (t := t) (p := 3*t+5) (by linarith) (by linarith)
  let f : {M : M2 // Riv t (3*t+5) M} → {M : M2 // Riv t (3*t+5) M} := fun M => ⟨nxt M.1, M.2.next⟩
  have hf : Function.Injective f := fun M N h =>
    Subtype.ext (nxt_inj M.2 N.2 (not_stuck ht M.2) (not_stuck ht N.2) (Subtype.mk.inj h))
  obtain ⟨n, hn, h⟩ := hf.mem_periodicPts ⟨M, hR⟩
  refine ⟨n, hn, ?_⟩
  have hi : ∀ (n : ℕ) (x : {M : M2 // Riv t (3*t+5) M}), (f^[n] x).1 = nxt^[n] x.1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
  have := congrArg Subtype.val (show f^[n] ⟨M, hR⟩ = ⟨M, hR⟩ from h)
  rwa [hi] at this

/-- The far end of the exceptional run is equivalent to its start: walk on from it, round the period. -/
theorem S0_bridge {t : ℤ} (ht : 22 ≤ t) : SS (S0 t) ⟨1, 2, 2*t+2, t-1⟩ := by
  have hR : Riv t (3*t+5) (S0 t) := by
    refine ⟨by simp [S0], by simp only [S0]; linarith, by simp only [S0]; ring, by simp only [S0]; ring⟩
  have hS : (S0 t).NN := by unfold S0; nn
  have hE : nxt^[3] (S0 t) = ⟨1, 2, 2*t+2, t-1⟩ := by
    have e1 : nxt ⟨t-1, 2, 2*t+2, 1⟩ = ⟨t+1, 2, t+2, -1⟩ := by rw [nxtL (by linarith), M2.mk.injEq]; omega
    have e2 : nxt ⟨t+1, 2, t+2, -1⟩ = ⟨-1, 2, t+2, t+1⟩ := by rw [nxtU (by linarith), M2.mk.injEq]; omega
    have e3 : nxt ⟨-1, 2, t+2, t+1⟩ = ⟨1, 2, 2*t+2, t-1⟩ := by rw [nxtL (by linarith), M2.mk.injEq]; omega
    show nxt (nxt (nxt ⟨t-1, 2, 2*t+2, 1⟩)) = _
    rw [e1, e2, e3]
  obtain ⟨n, hn, hper⟩ := periodic ht hR
  have hper3 : nxt^[n*3] (S0 t) = S0 t := by
    rw [Function.iterate_mul]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hper]
  let X : M2 → Prop := fun M => M = S0 t ∨ M = (S0 t).P
  have ex : ∃ i, X (nxt^[i] ⟨1, 2, 2*t+2, t-1⟩) :=
    ⟨n*3-3, .inl (by rw [← hE, ← Function.iterate_add_apply, show n*3-3+3 = n*3 by omega, hper3])⟩
  classical
  have hi := Nat.find_spec ex
  have hmin : ∀ i < Nat.find ex, ¬ X (nxt^[i] ⟨1, 2, 2*t+2, t-1⟩) := fun i h => Nat.find_min ex h
  have hRE : Riv t (3*t+5) ⟨1, 2, 2*t+2, t-1⟩ := by rw [← hE]; exact hR.iter 3
  have := walk X (fun M h1 h2 h3 => br_large ht (by linarith) (by linarith) h1 h2 fun _ => h3) (Nat.find ex)
    ⟨1, 2, 2*t+2, t-1⟩ hRE (by nn) (by rcases hi with h | h <;> rw [h]; exacts [hS, hS.P]) hmin
  rcases hi with h | h
  · rw [h] at this; exact this.symm
  · rw [h] at this; exact (SS.swap _ hS).trans this.symm

/-- Every nonnegative matrix with `t ≥ 22` in the band is bridged to the next one on the river. -/
theorem large {t p : ℤ} (ht : 22 ≤ t) (hp1 : 3*t < p) (hp2 : p ≤ 4*t) (M : M2) (hR : Riv t p M) (hM : M.NN) :
    Br M (nxt M) := by
  by_cases hX : p = 3*t+5 ∧ (M = S0 t ∨ M = (S0 t).P)
  · have hS : (S0 t).NN := by unfold S0; nn
    have key : Br (S0 t) (nxt (S0 t)) := by
      have e : nxt (S0 t) = ⟨t+1, 2, t+2, -1⟩ := by
        rw [S0, nxtL (by linarith), M2.mk.injEq]; omega
      rw [e]
      refine Br.U (a' := -1) (b' := 2) (c' := t+2) (d' := t+1) (by omega) (by omega) (by omega) ?_
      refine Br.L (a' := 1) (b' := 2) (c' := 2*t+2) (d' := t-1) (by omega) (by omega) (by omega) ?_
      exact Br.done (by nn) (S0_bridge ht)
    rcases hX.2 with rfl | rfl
    · exact key
    · rw [nxt_P]; exact key.P hS
  · exact br_large ht hp1 hp2 hR hM fun hp h => hX ⟨hp, h⟩

end SSEBand
