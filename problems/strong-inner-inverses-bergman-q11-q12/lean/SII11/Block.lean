import SII11.Defs

/-! # Section 1: the two-chain space, Lemmas 1, 2, 3 -/

namespace SII11

/-! ### Matrices of partial functions -/
section PF
variable {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]

/-- The matrix sending the basis vector `j` to the basis vector `f j`, or to `0`. -/
def pm (K : Type*) [Field K] (f : α → Option α) : Matrix α α K :=
  Matrix.of fun i j => if f j = some i then 1 else 0

omit [Fintype α] in
theorem pm_apply (f : α → Option α) (i j : α) :
    pm K f i j = if f j = some i then 1 else 0 := rfl

theorem mul_pm_some (w : Matrix α α K) (f : α → Option α) {i j k : α} (h : f j = some k) :
    (w * pm K f) i j = w i k := by
  simp [Matrix.mul_apply, pm_apply, h]

theorem mul_pm_none (w : Matrix α α K) (f : α → Option α) {i j : α} (h : f j = none) :
    (w * pm K f) i j = 0 := by
  simp [Matrix.mul_apply, pm_apply, h]

theorem pm_mul (f g : α → Option α) : pm K f * pm K g = pm K fun j => (g j).bind f := by
  ext i j
  rcases h : g j with _ | k
  · rw [mul_pm_none _ _ h]; simp [pm_apply, h]
  · rw [mul_pm_some _ _ h]; simp [pm_apply, h]

/-- Iterates of a partial function. -/
def iter (f : α → Option α) : ℕ → α → Option α
  | 0, j => some j
  | n + 1, j => (iter f n j).bind f

theorem pm_pow (f : α → Option α) (n : ℕ) : pm K f ^ n = pm K (iter f n) := by
  induction n with
  | zero => ext i j; simp [pm_apply, iter, Matrix.one_apply, eq_comm]
  | succ n ih => rw [pow_succ', ih, pm_mul]; rfl

omit [Fintype α] in
theorem pm_inj {f g : α → Option α} : pm K f = pm K g ↔ ∀ j, f j = g j := by
  constructor
  · intro h j
    ext i
    have := congrFun (congrFun h i) j
    simp only [pm_apply] at this
    by_cases h1 : f j = some i <;> by_cases h2 : g j = some i <;> simp_all
  · intro h; rw [funext h]

theorem relA_pm (f g : α → Option α) (j : ℕ) : RelA (pm K f) (pm K g) j ↔
    ∀ i, (iter f j i).bind (fun k => (iter g j k).bind f) = (iter f j i).bind (iter g (j - 1)) := by
  unfold RelA
  rw [pm_pow, pm_pow, pm_pow, pm_mul, pm_mul, pm_mul, pm_inj]

theorem relB_pm (f g : α → Option α) (j : ℕ) : RelB (pm K f) (pm K g) j ↔
    ∀ i, (g i).bind (fun k => (iter f j k).bind (iter g j))
      = (iter f (j - 1) i).bind (iter g j) := by
  unfold RelB
  rw [pm_pow, pm_pow, pm_pow, pm_mul, pm_mul, pm_mul, pm_inj]

end PF

/-! ### The space `V_{p,q}`: basis `a_1..a_p`, `b_1..b_q`, `b+` (indices shifted to start at 0) -/

/-- The basis of `V_{p,q}`. -/
abbrev Bas (p q : ℕ) := Fin p ⊕ Fin q ⊕ Unit

variable {p q : ℕ}

/-- `b+`. -/
def bp : Bas p q := .inr (.inr ())

/-- `a_{h+1}`, with `a_{p+1} = b+` and nothing after that. -/
def pA (p q h : ℕ) : Option (Bas p q) :=
  if hh : h < p then some (.inl ⟨h, hh⟩) else if h = p then some bp else none

/-- `b_{h+1}`, with `b_{q+1} = b+` and nothing after that. -/
def pB (p q h : ℕ) : Option (Bas p q) :=
  if hh : h < q then some (.inr (.inl ⟨h, hh⟩)) else if h = q then some bp else none

theorem pA_last : pA p q p = some bp := by simp [pA]
theorem pB_last : pB p q q = some bp := by simp [pB]
theorem pA_none {h : ℕ} (hh : p < h) : pA p q h = none := by
  rw [pA, dite_eq_right (by omega), ite_eq_right (by omega)]
theorem pB_none {h : ℕ} (hh : q < h) : pB p q h = none := by
  rw [pB, dite_eq_right (by omega), ite_eq_right (by omega)]
theorem pA_lt {h : ℕ} (hh : h < p) : pA p q h = some (.inl ⟨h, hh⟩) := by simp [pA, hh]
theorem pB_lt {h : ℕ} (hh : h < q) : pB p q h = some (.inr (.inl ⟨h, hh⟩)) := by simp [pB, hh]
theorem pA_ne {h : ℕ} (hh : h ≤ p) : pA p q h ≠ none := by
  rcases Nat.eq_or_lt_of_le hh with rfl | h1
  · simp [pA_last]
  · simp [pA_lt h1]

/-- `x`: one step up on both chains. -/
def xf (p q : ℕ) : Bas p q → Option (Bas p q)
  | .inl i => pA p q (i + 1)
  | .inr (.inl i) => pB p q (i + 1)
  | .inr (.inr _) => none

/-- `y`: one step down, `b+ ↦ a_p` (or `0` if `p = 0`). -/
def yf (p q : ℕ) : Bas p q → Option (Bas p q)
  | .inl i => if (i : ℕ) = 0 then none else pA p q (i - 1)
  | .inr (.inl i) => if (i : ℕ) = 0 then none else pB p q (i - 1)
  | .inr (.inr _) => if p = 0 then none else pA p q (p - 1)

theorem pA_x (h : ℕ) : (pA p q h).bind (xf p q) = pA p q (h + 1) := by
  rcases lt_trichotomy h p with h1 | rfl | h1
  · rw [pA_lt h1]; rfl
  · rw [pA_last, pA_none (by omega)]; rfl
  · rw [pA_none h1, pA_none (by omega)]; rfl

theorem pB_x (h : ℕ) : (pB p q h).bind (xf p q) = pB p q (h + 1) := by
  rcases lt_trichotomy h q with h1 | rfl | h1
  · rw [pB_lt h1]; rfl
  · rw [pB_last, pB_none (by omega)]; rfl
  · rw [pB_none h1, pB_none (by omega)]; rfl

theorem bind_iter_succ {α : Type*} (o : Option α) (f : α → Option α) (n : ℕ) :
    o.bind (iter f (n + 1)) = (o.bind (iter f n)).bind f := by
  rw [Option.bind_assoc]; rfl

theorem bind_iter_zero {α : Type*} (o : Option α) (f : α → Option α) :
    o.bind (iter f 0) = o := by cases o <;> rfl

theorem bind_iter_one {α : Type*} (o : Option α) (f : α → Option α) :
    o.bind (iter f 1) = o.bind f := by rw [bind_iter_succ, bind_iter_zero]

theorem pA_xj (h j : ℕ) : (pA p q h).bind (iter (xf p q) j) = pA p q (h + j) := by
  induction j with
  | zero => exact bind_iter_zero _ _
  | succ j ih => rw [bind_iter_succ, ih, pA_x]; rfl

theorem pB_xj (h j : ℕ) : (pB p q h).bind (iter (xf p q) j) = pB p q (h + j) := by
  induction j with
  | zero => exact bind_iter_zero _ _
  | succ j ih => rw [bind_iter_succ, ih, pB_x]; rfl

theorem x_a (i : Fin p) (j : ℕ) : iter (xf p q) j (.inl i) = pA p q (i + j) := by
  rw [← pA_xj, pA_lt i.2]; rfl

theorem x_b (i : Fin q) (j : ℕ) : iter (xf p q) j (.inr (.inl i)) = pB p q (i + j) := by
  rw [← pB_xj, pB_lt i.2]; rfl

theorem x_bp (j : ℕ) : iter (xf p q) j bp = if j = 0 then some bp else none := by
  rw [← pA_none (p := p) (q := q) (h := p + 1) (by omega)]
  have := pA_xj (p := p) (q := q) p j
  rw [pA_last] at this
  split_ifs with h
  · subst h; rfl
  · refine this.trans ?_
    rw [pA_none (by omega), pA_none (by omega)]

theorem pA_y (h : ℕ) :
    (pA p q h).bind (yf p q) = if h = 0 ∨ p < h then none else pA p q (h - 1) := by
  rcases lt_trichotomy h p with h1 | rfl | h1
  · rw [pA_lt h1]
    simp only [Option.bind_some, yf]
    by_cases h0 : h = 0 <;> simp [h0]; omega
  · rw [pA_last]
    simp [bp, yf]
  · rw [pA_none h1]; simp [h1]

theorem pB_y {h : ℕ} (hq : h ≠ q) :
    (pB p q h).bind (yf p q) = if h = 0 ∨ q < h then none else pB p q (h - 1) := by
  rcases lt_trichotomy h q with h1 | rfl | h1
  · rw [pB_lt h1]
    simp only [Option.bind_some, yf]
    by_cases h0 : h = 0 <;> simp [h0]; omega
  · exact absurd rfl hq
  · rw [pB_none h1]; simp [h1]

theorem pA_yj (h j : ℕ) :
    (pA p q h).bind (iter (yf p q) j) = if h < j ∨ p < h then none else pA p q (h - j) := by
  induction j with
  | zero =>
    rw [bind_iter_zero]
    split_ifs with h1
    · exact pA_none (by omega)
    · rfl
  | succ j ih =>
    rw [bind_iter_succ, ih]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · have : h - j = 0 := by omega
      rw [this, pA_y]; simp
    · rw [pA_y, ite_eq_right (by omega)]; congr 1

theorem pB_yj {h : ℕ} (hq : h ≠ q) (j : ℕ) :
    (pB p q h).bind (iter (yf p q) j) = if h < j ∨ q < h then none else pB p q (h - j) := by
  induction j with
  | zero =>
    rw [bind_iter_zero]
    split_ifs with h1
    · exact pB_none (by omega)
    · rfl
  | succ j ih =>
    rw [bind_iter_succ, ih]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · have : h - j = 0 := by omega
      rw [this, pB_y (by omega)]; simp
    · rw [pB_y (by omega), ite_eq_right (by omega)]; congr 1

theorem pB_yj_last (j : ℕ) :
    (pB p q q).bind (iter (yf p q) j) = if p < j then none else pA p q (p - j) := by
  rw [pB_last, ← pA_last, pA_yj]; simp

theorem bind2 {α : Type*} (o : Option α) (f g : α → Option α) :
    o.bind (fun k => (f k).bind g) = (o.bind f).bind g := by rw [Option.bind_assoc]

/-- Lemma 1, relations `A_j`. -/
theorem lemma1A (K : Type*) [Field K] {j : ℕ} (hj : 1 ≤ j) :
    RelA (pm K (xf p q)) (pm K (yf p q)) j ↔ ¬ (p < q ∧ j = p + 1) := by
  rw [relA_pm]
  have ha : ∀ i : Fin p, (pA p q (i + j)).bind (fun k => (iter (yf p q) j k).bind (xf p q))
      = (pA p q (i + j)).bind (iter (yf p q) (j - 1)) := by
    intro i
    rw [bind2, pA_yj, pA_yj]
    by_cases h : p < i + j
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), pA_x]; congr 1; omega
  have hb : ∀ i : Fin q, (i : ℕ) + j ≠ q →
      (pB p q (i + j)).bind (fun k => (iter (yf p q) j k).bind (xf p q))
      = (pB p q (i + j)).bind (iter (yf p q) (j - 1)) := by
    intro i hi
    rw [bind2, pB_yj hi, pB_yj hi]
    by_cases h : q < i + j
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), pB_x]; congr 1; omega
  have hl : (pB p q q).bind (fun k => (iter (yf p q) j k).bind (xf p q))
      = (pB p q q).bind (iter (yf p q) (j - 1)) ↔ j ≠ p + 1 := by
    rw [bind2, pB_yj_last, pB_yj_last]
    rcases lt_trichotomy j (p + 1) with h | rfl | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), pA_x]
      have : p - j + 1 = p - (j - 1) := by omega
      simp [this, h.ne]
    · simpa using (pA_ne (q := q) (Nat.zero_le p)).symm
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; simp [h.ne']
  constructor
  · rintro h ⟨h1, rfl⟩
    have := h (.inr (.inl ⟨q - (p + 1), by omega⟩))
    rw [x_b, show q - (p + 1) + (p + 1) = q by omega] at this
    exact hl.1 this rfl
  · intro h i
    rcases i with i | i | i
    · rw [x_a]; exact ha i
    · rw [x_b]
      by_cases hi : (i : ℕ) + j = q
      · rw [hi]; exact hl.2 (by omega)
      · exact hb i hi
    · change (iter (xf p q) j bp).bind _ = (iter (xf p q) j bp).bind _
      rw [x_bp, ite_eq_right (by omega)]; rfl

/-- Lemma 1, relations `B_j`. -/
theorem lemma1B (K : Type*) [Field K] (hq : 1 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    RelB (pm K (xf p q)) (pm K (yf p q)) j ↔ ¬ (q < p ∧ j = q + 1) := by
  rw [relB_pm]
  have hb0 : (yf p q (.inr (.inl ⟨0, hq⟩))).bind
        (fun k => (iter (xf p q) j k).bind (iter (yf p q) j))
      = (iter (xf p q) (j - 1) (.inr (.inl ⟨0, hq⟩))).bind (iter (yf p q) j) ↔
        ¬ (q < p ∧ j = q + 1) := by
    rw [x_b]
    simp only [yf, ite_true, Option.bind_none, Nat.zero_add]
    by_cases h : j - 1 = q
    · rw [h, pB_yj_last]
      by_cases h2 : p < j
      · simp [h2]; omega
      · rw [ite_eq_right h2]
        have := (pA_ne (p := p) (q := q) (h := p - j) (by omega)).symm
        simp only [this, false_iff, not_not]; omega
    · rw [pB_yj h, ite_eq_left (by omega)]; simp; omega
  constructor
  · intro h; exact hb0.1 (h _)
  · intro h i
    rcases i with i | i | i
    · rw [x_a, pA_yj]
      by_cases h0 : (i : ℕ) = 0
      · simp only [yf, h0, ite_true, Option.bind_none]
        rw [ite_eq_left (by omega)]
      · simp only [yf, h0, ite_false]
        rw [bind2, pA_xj, pA_yj, show (i : ℕ) - 1 + j = i + (j - 1) by omega]
    · by_cases h0 : (i : ℕ) = 0
      · have : i = ⟨0, hq⟩ := Fin.ext h0
        rw [this]; exact hb0.2 h
      · rw [x_b]
        simp only [yf, h0, ite_false]
        rw [bind2, pB_xj, show (i : ℕ) - 1 + j = i + (j - 1) by omega]
    · change (yf p q bp).bind _ = (iter (xf p q) (j - 1) bp).bind _
      have e : yf p q bp = if p = 0 then none else pA p q (p - 1) := rfl
      rw [x_bp, e]
      by_cases h0 : p = 0
      · subst h0
        by_cases h1 : j - 1 = 0
        · rw [ite_eq_left h1, ite_eq_left rfl, ← pA_last, pA_yj, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right h1, ite_eq_left rfl]; rfl
      · rw [ite_eq_right h0, bind2, pA_xj, pA_yj]
        by_cases h1 : j - 1 = 0
        · rw [ite_eq_left h1, ← pA_last, pA_yj, show p - 1 + j = p by omega]
        · rw [ite_eq_right h1, ite_eq_left (by omega)]; rfl

/-! ### Lemma 2 -/

/-- For `p ≤ q`: the down shift along the chains `a_h - b_{q-p+h}` and `b_1, .., b_q, b+`,
written in the original basis. -/
def yg (p q : ℕ) : Bas p q → Option (Bas p q)
  | .inl i => if (i : ℕ) = 0 then (if p = q then none else pB p q (q - p - 1)) else pA p q (i - 1)
  | .inr (.inl i) => if (i : ℕ) = 0 then none else pB p q (i - 1)
  | .inr (.inr _) => if q = 0 then none else pB p q (q - 1)

theorem pB_yg (h : ℕ) :
    (pB p q h).bind (yg p q) = if h = 0 ∨ q < h then none else pB p q (h - 1) := by
  rcases lt_trichotomy h q with h1 | rfl | h1
  · rw [pB_lt h1]
    simp only [Option.bind_some, yg]
    by_cases h0 : h = 0 <;> simp [h0]; omega
  · rw [pB_last]; simp [bp, yg]
  · rw [pB_none h1]; simp [h1]

theorem pB_ygj (h j : ℕ) :
    (pB p q h).bind (iter (yg p q) j) = if h < j ∨ q < h then none else pB p q (h - j) := by
  induction j with
  | zero =>
    rw [bind_iter_zero]
    split_ifs with h1
    · exact pB_none (by omega)
    · rfl
  | succ j ih =>
    rw [bind_iter_succ, ih]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · have : h - j = 0 := by omega
      rw [this, pB_yg]; simp
    · rw [pB_yg, ite_eq_right (by omega)]; congr 1

theorem pA_ygj (hpq : p ≤ q) {h : ℕ} (hh : h < p) (j : ℕ) :
    (pA p q h).bind (iter (yg p q) j) = if j ≤ h then pA p q (h - j) else
      if h + (q - p) < j then none else pB p q (h + (q - p) - j) := by
  induction j with
  | zero => rw [bind_iter_zero]; simp
  | succ j ih =>
    rw [bind_iter_succ, ih]
    by_cases h1 : j + 1 ≤ h
    · rw [ite_eq_left (by omega), ite_eq_left h1, pA_lt (by omega)]
      simp only [Option.bind_some, yg]
      rw [ite_eq_right (by omega)]; congr 1
    · rw [ite_eq_right h1]
      by_cases h2 : j ≤ h
      · have : h - j = 0 := by omega
        rw [ite_eq_left h2, this, pA_lt (by omega)]
        simp only [Option.bind_some, yg, ite_true]
        by_cases h3 : p = q
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]; congr 1; omega
      · rw [ite_eq_right h2]
        by_cases h3 : h + (q - p) < j
        · rw [ite_eq_left h3, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right h3, pB_yg]
          by_cases h4 : h + (q - p) < j + 1
          · rw [ite_eq_left h4, ite_eq_left (by omega)]
          · rw [ite_eq_right h4, ite_eq_right (by omega)]; congr 1

theorem pA_ygj_last (j : ℕ) :
    (pA p q p).bind (iter (yg p q) j) = if q < j then none else pB p q (q - j) := by
  rw [pA_last, ← pB_last, pB_ygj]; simp

/-- Lemma 2 for `p ≤ q`. -/
theorem lemma2_le (K : Type*) [Field K] (hpq : p ≤ q) :
    IsStrongInnerInverse (pm K (xf p q)) (pm K (yg p q)) := by
  intro j hj
  rw [relA_pm, relB_pm]
  constructor
  · intro i
    rcases i with i | i | i
    · rw [x_a, bind2]
      have := i.2
      rcases lt_trichotomy ((i : ℕ) + j) p with h | h | h
      · rw [pA_ygj hpq h, pA_ygj hpq h, ite_eq_left (by omega), ite_eq_left (by omega), pA_x]
        congr 1; omega
      · rw [h, pA_ygj_last, pA_ygj_last, ite_eq_right (by omega), ite_eq_right (by omega), pB_x]
        congr 1; omega
      · rw [pA_none h]; rfl
    · rw [x_b, bind2, pB_ygj, pB_ygj]
      by_cases h : q < i + j
      · simp [h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), pB_x]; congr 1; omega
    · change (iter (xf p q) j bp).bind _ = (iter (xf p q) j bp).bind _
      rw [x_bp, ite_eq_right (by omega)]; rfl
  · intro i
    rcases i with i | i | i
    · rw [x_a]
      have := i.2
      by_cases h0 : (i : ℕ) = 0
      · simp only [yg, h0, ite_true, Nat.zero_add]
        have e : (if p = q then none else pB p q (q - p - 1)).bind
            (fun k => (iter (xf p q) j k).bind (iter (yg p q) j))
            = if p = q ∨ p + 1 < j then none else pB p q (q - p - 1) := by
          by_cases h1 : p = q
          · simp [h1]
          · rw [ite_eq_right h1, bind2, pB_xj, pB_ygj]
            by_cases h2 : p + 1 < j
            · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
        rw [e]
        rcases lt_trichotomy (j - 1) p with h | h | h
        · rw [pA_ygj hpq h, ite_eq_right (by omega : ¬ j ≤ j - 1)]
          by_cases h1 : p = q
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
        · rw [h, pA_ygj_last]
          by_cases h1 : p = q
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
        · rw [pA_none h, ite_eq_left (by omega)]; rfl
      · simp only [yg, h0, ite_false]
        rw [bind2, pA_xj, show (i : ℕ) - 1 + j = i + (j - 1) by omega]
    · rw [x_b]
      by_cases h0 : (i : ℕ) = 0
      · simp only [yg, h0, ite_true, Option.bind_none]
        rw [pB_ygj, ite_eq_left (by omega)]
      · simp only [yg, h0, ite_false]
        rw [bind2, pB_xj, show (i : ℕ) - 1 + j = i + (j - 1) by omega]
    · change (yg p q bp).bind _ = (iter (xf p q) (j - 1) bp).bind _
      have e : yg p q bp = if q = 0 then none else pB p q (q - 1) := rfl
      rw [x_bp, e]
      by_cases h0 : q = 0
      · rw [ite_eq_left h0]
        by_cases h1 : j - 1 = 0
        · rw [ite_eq_left h1, ← pB_last, pB_ygj, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right h1]; rfl
      · rw [ite_eq_right h0, bind2, pB_xj]
        by_cases h1 : j - 1 = 0
        · rw [ite_eq_left h1, ← pB_last, show q - 1 + j = q by omega]
        · rw [ite_eq_right h1, pB_none (by omega)]

theorem IsStrongInnerInverse.map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {x y : R}
    (h : IsStrongInnerInverse x y) : IsStrongInnerInverse (f x) (f y) := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  constructor
  · simpa [RelA] using congrArg f h1
  · simpa [RelB] using congrArg f h2

/-- Exchange of the two chains. -/
def sw (p q : ℕ) : Bas p q ≃ Bas q p where
  toFun | .inl i => .inr (.inl i) | .inr (.inl i) => .inl i | .inr (.inr u) => .inr (.inr u)
  invFun | .inl i => .inr (.inl i) | .inr (.inl i) => .inl i | .inr (.inr u) => .inr (.inr u)
  left_inv := by rintro (i | i | i) <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl

theorem pA_sw (h : ℕ) : (pA p q h).map (sw p q) = pB q p h := by
  unfold pA pB; split_ifs <;> rfl
theorem pB_sw (h : ℕ) : (pB p q h).map (sw p q) = pA q p h := by
  unfold pA pB; split_ifs <;> rfl

theorem xf_sw (i : Bas p q) : xf q p (sw p q i) = (xf p q i).map (sw p q) := by
  rcases i with i | i | i
  · exact (pA_sw _).symm
  · exact (pB_sw _).symm
  · rfl

/-- Lemma 2. -/
theorem lemma2 (K : Type*) [Field K] (p q : ℕ) :
    ∃ y, IsStrongInnerInverse (pm K (xf p q)) y := by
  rcases le_total p q with h | h
  · exact ⟨_, lemma2_le K h⟩
  · refine ⟨Matrix.reindexRingEquiv K (sw q p) (pm K (yg q p)), ?_⟩
    · convert (lemma2_le K h).map (Matrix.reindexRingEquiv K (sw q p)).toRingHom using 1
      swap; · rfl
      ext i j
      obtain ⟨i, rfl⟩ := (sw q p).surjective i
      obtain ⟨j, rfl⟩ := (sw q p).surjective j
      have e : (Matrix.reindexRingEquiv K (sw q p)).toRingHom (pm K (xf q p)) (sw q p i) (sw q p j)
          = pm K (xf q p) i j := by
        change pm K (xf q p) ((sw q p).symm (sw q p i)) ((sw q p).symm (sw q p j)) = _
        simp
      rw [e, pm_apply, pm_apply, xf_sw]
      simp

/-! ### Lemma 3 -/

theorem pA_eq_a {h : ℕ} {i : Fin p} : pA p q h = some (.inl i) ↔ h = i := by
  unfold pA
  split_ifs with h1 h2
  · simp [Fin.ext_iff]
  · simp [bp]; have := i.2; omega
  · simp; have := i.2; omega
theorem pA_ne_b {h : ℕ} {i : Fin q} : pA p q h ≠ some (.inr (.inl i)) := by
  unfold pA; split_ifs <;> simp [bp]
theorem pB_eq_b {h : ℕ} {i : Fin q} : pB p q h = some (.inr (.inl i)) ↔ h = i := by
  unfold pB
  split_ifs with h1 h2
  · simp [Fin.ext_iff]
  · simp [bp]; have := i.2; omega
  · simp; have := i.2; omega
theorem pB_ne_a {h : ℕ} {i : Fin p} : pB p q h ≠ some (.inl i) := by
  unfold pB; split_ifs <;> simp [bp]
theorem pA_eq_bp {h : ℕ} : pA p q h = some bp ↔ h = p := by
  unfold pA; split_ifs with h1 h2
  · simp [bp]; omega
  · simp [h2]
  · simp [h2]
theorem pB_eq_bp {h : ℕ} : pB p q h = some bp ↔ h = q := by
  unfold pB; split_ifs with h1 h2
  · simp [bp]; omega
  · simp [h2]
  · simp [h2]

section L3
variable {K : Type*} [Field K] {m n : ℕ} {w : Matrix (Bas (m + 1) (n + 1)) (Bas (m + 1) (n + 1)) K}

theorem lemma3_lt (hmn : m < n)
    (h2 : pm K (xf (m + 1) (n + 1)) ^ n * w ^ (n + 1) * pm K (xf (m + 1) (n + 1)) ^ (n + 1)
      = w * pm K (xf (m + 1) (n + 1)) ^ (n + 1)) :
    w (.inl (Fin.last m)) bp = 0 := by
  have h := congrFun (congrFun h2 (.inl (Fin.last m))) (.inr (.inl 0))
  have e : iter (xf (m + 1) (n + 1)) (n + 1) (.inr (.inl 0)) = some bp := by
    rw [x_b, pB_eq_bp]; simp
  rw [pm_pow (n := n + 1), mul_pm_some _ _ e, mul_pm_some _ _ e] at h
  rw [← h, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [pm_pow, pm_apply, ite_eq_right, zero_mul]
  rcases k with i | i | i
  · rw [x_a, pA_eq_a]; simp; omega
  · rw [x_b]; exact pB_ne_a
  · change iter _ n bp ≠ _
    rw [x_bp, ite_eq_right (by omega)]; simp

theorem lemma3_gt (hmn : n < m)
    (h2 : pm K (xf (m + 1) (n + 1)) ^ m * w ^ (m + 1) * pm K (xf (m + 1) (n + 1)) ^ (m + 1)
      = w * pm K (xf (m + 1) (n + 1)) ^ (m + 1)) :
    w (.inr (.inl (Fin.last n))) bp = 0 := by
  have h := congrFun (congrFun h2 (.inr (.inl (Fin.last n)))) (.inl 0)
  have e : iter (xf (m + 1) (n + 1)) (m + 1) (.inl 0) = some bp := by
    rw [x_a, pA_eq_bp]; simp
  rw [pm_pow (n := m + 1), mul_pm_some _ _ e, mul_pm_some _ _ e] at h
  rw [← h, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [pm_pow, pm_apply, ite_eq_right, zero_mul]
  rcases k with i | i | i
  · rw [x_a]; exact pA_ne_b
  · rw [x_b, pB_eq_b]; simp; omega
  · change iter _ m bp ≠ _
    rw [x_bp, ite_eq_right (by omega)]; simp

theorem lemma3_sum (h1 : pm K (xf (m + 1) (n + 1)) * w * pm K (xf (m + 1) (n + 1))
      = pm K (xf (m + 1) (n + 1))) :
    w (.inl (Fin.last m)) bp + w (.inr (.inl (Fin.last n))) bp = 1 := by
  have h := congrFun (congrFun h1 bp) (.inr (.inl (Fin.last n)))
  have e : xf (m + 1) (n + 1) (.inr (.inl (Fin.last n))) = some bp := by
    simp only [xf]; rw [pB_eq_bp]; simp
  rw [mul_pm_some _ _ e, pm_apply, ite_eq_left e, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type] at h
  have ea : ∀ i : Fin (m + 1), pm K (xf (m + 1) (n + 1)) bp (.inl i)
      = if i = Fin.last m then 1 else 0 := by
    intro i; rw [pm_apply]; simp only [xf]; congr 1; rw [pA_eq_bp]; simp [Fin.ext_iff]
  have eb : ∀ i : Fin (n + 1), pm K (xf (m + 1) (n + 1)) bp (.inr (.inl i))
      = if i = Fin.last n then 1 else 0 := by
    intro i; rw [pm_apply]; simp only [xf]; congr 1; rw [pB_eq_bp]; simp [Fin.ext_iff]
  have ec : ∀ u : Unit, pm K (xf (m + 1) (n + 1)) bp (.inr (.inr u)) = 0 := by
    intro u; rw [pm_apply]; simp [xf]
  simpa [ea, eb, ec] using h

end L3

end SII11
