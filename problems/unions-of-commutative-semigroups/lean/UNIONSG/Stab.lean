import UNIONSG.Dickson

/-! # Step 3: stability
`m = e m f` implies `m ∈ W e m`, and the mirror statement. -/

namespace UNIONSG
universe u

section
variable {W : Type u} [Monoid W]

/-- The two-sided sequence `m_k`: `m f^k` for `k ≥ 0`, `e^(-k) m` for `k < 0`. -/
def bi (e m f : W) : ℤ → W
  | Int.ofNat k => m * f ^ k
  | Int.negSucc k => e ^ (k + 1) * m

theorem bi_zero (e m f : W) : bi e m f 0 = m := by
  change m * f ^ 0 = m; simp

theorem bi_right {e m f : W} (h : m = e * m * f) (k : ℤ) :
    bi e m f k * f = bi e m f (k + 1) := by
  cases k with
  | ofNat k =>
    change m * f ^ k * f = m * f ^ (k + 1)
    rw [pow_succ, mul_assoc]
  | negSucc k =>
    cases k with
    | zero =>
      change e ^ (0 + 1) * m * f = m * f ^ 0
      simpa using h.symm
    | succ k =>
      have : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [this]
      change e ^ (k + 1 + 1) * m * f = e ^ (k + 1) * m
      rw [pow_succ, mul_assoc, mul_assoc, ← mul_assoc e m f, ← h]

theorem bi_left {e m f : W} (h : m = e * m * f) (k : ℤ) :
    e * bi e m f k = bi e m f (k - 1) := by
  cases k with
  | ofNat k =>
    cases k with
    | zero =>
      change e * (m * f ^ 0) = e ^ (0 + 1) * m
      simp
    | succ k =>
      have : Int.ofNat (k + 1) - 1 = Int.ofNat k := by simp
      rw [this]
      change e * (m * f ^ (k + 1)) = m * f ^ k
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← h]
  | negSucc k =>
    have : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
    rw [this]
    change e * (e ^ (k + 1) * m) = e ^ (k + 1 + 1) * m
    rw [pow_succ' e (k + 1), mul_assoc]

theorem bi_left_pow {e m f : W} (h : m = e * m * f) (j : ℕ) (k : ℤ) :
    e ^ j * bi e m f k = bi e m f (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, bi_left h, ih]
    congr 1; push_cast; ring

/-- Weak form of the hypotheses on `W`, symmetric under reversal. -/
structure Tame (W : Type u) [Monoid W] : Prop where
  col : ∃ (n : ℕ) (c : W → Fin n), ∀ a b, c a = c b → a * b = b * a
  seq : ∀ f : ℕ → W, ∃ i j, i < j ∧ ∃ d, f j = d * f i ∧ f j = f i * d

theorem stable_left (hW : Tame W) {e m f : W} (h : m = e * m * f) : ∃ p, m = p * (e * m) := by
  obtain ⟨n, c, hc⟩ := hW.col
  let K : ℤ → Prop := fun k => ∃ p, p * bi e m f k = bi e m f (k + 1)
  have up1 : ∀ p k, p * bi e m f k = bi e m f (k + 1) →
      ∀ i : ℕ, p * bi e m f (k + i) = bi e m f (k + i + 1) := by
    intro p k hp i
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      have e1 : k + ((i + 1 : ℕ) : ℤ) = k + i + 1 := by push_cast; ring
      rw [e1, ← bi_right h, ← mul_assoc, ih, bi_right h]
  have down : ∀ k, K (k + 1) → K k := by
    rintro j ⟨p, hp⟩
    have hp' : ∀ i : ℤ, j + 1 ≤ i → p * bi e m f i = bi e m f (i + 1) := by
      intro i hi
      obtain ⟨t, ht⟩ := Int.le.dest hi
      rw [← ht]; exact up1 p _ hp t
    have hd : ∀ (q : ℕ) (i : ℤ), j + 1 ≤ i → p ^ q * bi e m f i = bi e m f (i + q) := by
      intro q
      induction q with
      | zero => intro i _; simp
      | succ q ih =>
        intro i hi
        rw [pow_succ, mul_assoc, hp' i hi, ih _ (by omega)]
        congr 1; push_cast; ring
    obtain ⟨i, i', hii, hcol⟩ : ∃ i i' : ℕ, (i < i' ∧ i' ≤ n) ∧
        c (p ^ (n + 1) * e ^ i) = c (p ^ (n + 1) * e ^ i') := by
      obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (n + 1) => c (p ^ (n + 1) * e ^ (i : ℕ))) (by simp)
      have hv : (a : ℕ) ≠ b := fun hh => hab (Fin.ext hh)
      rcases lt_or_gt_of_ne hv with hlt | hlt
      · exact ⟨a, b, ⟨hlt, by omega⟩, he⟩
      · exact ⟨b, a, ⟨hlt, by omega⟩, he.symm⟩
    have hcm := congrArg (· * bi e m f (j + i')) (hc _ _ hcol)
    simp only [mul_assoc] at hcm
    rw [bi_left_pow h, bi_left_pow h, hd _ (j + i' - i) (by omega), bi_left_pow h,
      hd _ (j + i' - i + (n + 1 : ℕ) - i') (by omega)] at hcm
    refine ⟨e ^ (2 * (n + 1) - i - 1) * (p ^ (n + 1) * e ^ i * p ^ (n + 1)), ?_⟩
    have e2 : j + (i' : ℤ) - i' = j := by ring
    rw [e2] at hcm
    simp only [mul_assoc]
    rw [hcm, bi_left_pow h]
    congr 1
    omega
  have start : ∃ k : ℕ, K k := by
    obtain ⟨k, k', hk, d, hd, -⟩ := hW.seq fun k => bi e m f k
    refine ⟨k, e ^ (k' - k - 1) * d, ?_⟩
    rw [mul_assoc]
    change e ^ (k' - k - 1) * (d * bi e m f k) = _
    rw [← hd, bi_left_pow h]
    congr 1; omega
  obtain ⟨k, hk⟩ := start
  have hall : ∀ i : ℕ, K (k - i) := by
    intro i
    induction i with
    | zero => simpa using hk
    | succ i ih =>
      apply down
      have : (k : ℤ) - (i + 1 : ℕ) + 1 = k - i := by push_cast; ring
      rwa [this]
  obtain ⟨p, hp⟩ := hall (k + 1)
  have e3 : (k : ℤ) - (k + 1 : ℕ) = 0 - 1 := by push_cast; ring
  rw [e3, ← bi_left h] at hp
  refine ⟨p, ?_⟩
  have e4 : (0 : ℤ) - 1 + 1 = 0 := by ring
  rw [e4, bi_zero] at hp
  exact hp.symm

theorem Tame.op (hW : Tame W) : Tame Wᵐᵒᵖ where
  col := by
    obtain ⟨n, c, hc⟩ := hW.col
    refine ⟨n, fun a => c a.unop, fun a b h => ?_⟩
    apply MulOpposite.unop_injective
    exact hc _ _ h.symm
  seq f := by
    obtain ⟨i, j, hij, d, h1, h2⟩ := hW.seq fun k => (f k).unop
    exact ⟨i, j, hij, MulOpposite.op d, MulOpposite.unop_injective h2,
      MulOpposite.unop_injective h1⟩

theorem stable_right (hW : Tame W) {e m f : W} (h : m = e * m * f) : ∃ q, m = m * f * q := by
  obtain ⟨p, hp⟩ := stable_left hW.op (e := MulOpposite.op f) (m := MulOpposite.op m)
    (f := MulOpposite.op e) (MulOpposite.unop_injective (by simpa [mul_assoc] using h))
  exact ⟨p.unop, by simpa using congrArg MulOpposite.unop hp⟩

theorem Covered.tame (h : Covered W) : Tame W where
  col := by
    obtain ⟨n, A, -, hcomm, hcov⟩ := h
    choose c hc using hcov
    exact ⟨n, c, fun a b hab => hcomm _ _ (hc a) _ (hab ▸ hc b)⟩
  seq f := by
    obtain ⟨r, -, hr, hd⟩ := h.rel
    obtain ⟨i, j, hij, hh⟩ := hr f
    exact ⟨i, j, hij, hd _ _ hh⟩

end
end UNIONSG
