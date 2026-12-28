import CSUBDIR.Defs

/-! Powers, idempotents and simple finite semigroups. Powers are taken in `WithOne S`. -/
namespace CSUBDIR

universe v

section monoid
variable {W : Type v} [Monoid W]

/-- One exponent makes every power idempotent. -/
theorem exists_pow_idem [Finite W] : ∃ n, 0 < n ∧ ∀ w : W, w ^ n * w ^ n = w ^ n := by
  have h1 : ∀ w : W, ∃ n, 0 < n ∧ w ^ n * w ^ n = w ^ n := by
    intro w
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => w ^ k)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm h.symm (by omega)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h' : w ^ a = w ^ (a + (p + 1)) := by simpa [add_assoc] using h
    have step : ∀ k j, w ^ (a + j) = w ^ (a + j + k * (p + 1)) := by
      intro k
      induction k with
      | zero => intro j; simp
      | succ k ih =>
        intro j
        rw [ih j]
        have e1 : a + j + k * (p + 1) = a + (j + k * (p + 1)) := by ring
        have e2 : a + j + (k + 1) * (p + 1) = a + (p + 1) + (j + k * (p + 1)) := by ring
        rw [e1, e2, pow_add w a, h', ← pow_add]
    refine ⟨(a + 1) * (p + 1), by positivity, ?_⟩
    have hj : (a + 1) * (p + 1) = a + (a * p + p + 1) := by ring
    have := step (a + 1) (a * p + p + 1)
    rw [← hj] at this
    rw [← pow_add]; exact this.symm
  choose f hf0 hf using h1
  have := Fintype.ofFinite W
  classical
  refine ⟨∏ w : W, f w, Finset.prod_pos fun w _ => hf0 w, fun w => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ w)
  have hidem : ∀ m, 0 < m → (w ^ f w) ^ m = w ^ f w := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => rw [pow_succ, ih, hf]
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : 0 < ∏ w : W, f w := Finset.prod_pos fun w _ => hf0 w
      rw [hm, h] at this; simp at this
    · exact h
  rw [hm, pow_mul, hidem m hpos, hf]

theorem absorb_right {x u g : W} (h : x = u * x * g) {n : ℕ} (hn : g ^ n * g ^ n = g ^ n) :
    x = x * g ^ n := by
  have key : ∀ k, x = u ^ k * x * g ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x = u ^ k * x * g ^ k := ih
        _ = u ^ k * (u * x * g) * g ^ k := by rw [← h]
        _ = _ := by rw [pow_succ u, pow_succ' g]; simp only [mul_assoc]
  calc x = u ^ n * x * g ^ n := key n
    _ = u ^ n * x * g ^ n * g ^ n := by rw [mul_assoc _ (g ^ n), hn]
    _ = x * g ^ n := by rw [← key n]

theorem absorb_left {x u g : W} (h : x = g * x * u) {n : ℕ} (hn : g ^ n * g ^ n = g ^ n) :
    x = g ^ n * x := by
  have key : ∀ k, x = g ^ k * x * u ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x = g ^ k * x * u ^ k := ih
        _ = g ^ k * (g * x * u) * u ^ k := by rw [← h]
        _ = _ := by rw [pow_succ g, pow_succ' u]; simp only [mul_assoc]
  calc x = g ^ n * x * u ^ n := key n
    _ = g ^ n * (g ^ n * x * u ^ n) := by simp only [← mul_assoc]; rw [hn]
    _ = g ^ n * x := by rw [← key n]

theorem regular_of_factor [Finite W] {x p q r : W} (h : x = p * x * q * x * r) :
    ∃ z, x = x * z * x := by
  obtain ⟨n, hn, hid⟩ := exists_pow_idem (W := W)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := absorb_right (x := x) (u := p) (g := q * x * r)
    (by simpa only [mul_assoc] using h) (hid _)
  have h2 := absorb_left (x := x) (u := r) (g := p * x * q)
    (by simpa only [mul_assoc] using h) (hid _)
  rw [pow_succ'] at h1
  rw [pow_succ] at h2
  set R := (q * x * r) ^ m
  set L := (p * x * q) ^ m
  refine ⟨q * L * p, ?_⟩
  calc x = x * (q * x * r * R) := h1
    _ = x * q * x * (r * R) := by simp only [mul_assoc]
    _ = x * q * (L * (p * x * q) * x) * (r * R) := by rw [← h2]
    _ = x * (q * L * p) * (x * (q * x * r * R)) := by simp only [mul_assoc]
    _ = x * (q * L * p) * x := by rw [← h1]

end monoid

variable {S : Type v} [Semigroup S]

instance finiteWithOne [Finite S] : Finite (WithOne S) := inferInstanceAs (Finite (Option S))

theorem wcases (z : WithOne S) : z = 1 ∨ ∃ a : S, z = a := by
  induction z with
  | one => exact Or.inl rfl
  | coe a => exact Or.inr ⟨a, rfl⟩

theorem coe_mul_any (v : S) (z : WithOne S) : ∃ w : S, (v : WithOne S) * z = w := by
  rcases wcases z with rfl | ⟨a, rfl⟩
  · exact ⟨v, by simp⟩
  · exact ⟨v * a, by simp⟩

theorem pow_coe (s : S) (k : ℕ) : ∃ t : S, (s : WithOne S) ^ (k + 1) = t := by
  rw [pow_succ']; exact coe_mul_any _ _

theorem pow_coe' (s : S) {n : ℕ} (hn : 0 < n) : ∃ t : S, (s : WithOne S) ^ n = t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact pow_coe s m

/-- An ideal of a finite semigroup contains an idempotent. -/
theorem exists_idem_mem [Finite S] {I : Set S} (hI : IsIdeal I) (hne : I.Nonempty) :
    ∃ e ∈ I, e * e = e := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn, hid⟩ := exists_pow_idem (W := WithOne S)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmem : ∀ z : WithOne S, ∃ w ∈ I, (x : WithOne S) * z = w := by
    intro z
    rcases wcases z with rfl | ⟨a, rfl⟩
    · exact ⟨x, hx, by simp⟩
    · exact ⟨x * a, (hI x hx a).2, by simp⟩
  obtain ⟨e, he, h⟩ := hmem ((x : WithOne S) ^ m)
  refine ⟨e, he, ?_⟩
  have := hid (x : WithOne S)
  rw [pow_succ', h] at this
  exact_mod_cast this

/-- In a finite simple semigroup `s t S` contains `s`. -/
theorem Simple.right [Finite S] (h : Simple S) (s t : S) : ∃ w, s * t * w = s := by
  have h1 := h {z | ∃ u v : S, z = u * (s * t) * v} ⟨_, s, s, rfl⟩ (by
    rintro _ ⟨u, v, rfl⟩ a
    exact ⟨⟨a * u, v, by simp only [mul_assoc]⟩, ⟨u, v * a, by simp only [mul_assoc]⟩⟩)
  obtain ⟨u, v, huv⟩ : s ∈ {z | ∃ u v : S, z = u * (s * t) * v} := h1 ▸ Set.mem_univ s
  obtain ⟨n, hn, hid⟩ := exists_pow_idem (W := WithOne S)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := absorb_right (x := (s : WithOne S)) (u := u) (g := ((t * v : S) : WithOne S))
    (by have := congrArg (fun z : S => (z : WithOne S)) huv
        simpa only [WithOne.coe_mul, mul_assoc] using this) (hid _)
  obtain ⟨w, hw⟩ := coe_mul_any v (((t * v : S) : WithOne S) ^ m)
  refine ⟨w, ?_⟩
  have : ((s * t * w : S) : WithOne S) = s := by
    conv_rhs => rw [h2, pow_succ']
    simp only [WithOne.coe_mul, ← hw, mul_assoc]
  exact_mod_cast this

theorem Simple.op (h : Simple S) : Simple Sᵐᵒᵖ := by
  intro I hne hI
  have := h (MulOpposite.op ⁻¹' I) (by obtain ⟨x, hx⟩ := hne; exact ⟨x.unop, by simpa using hx⟩)
    (by intro x hx s
        have := hI _ hx (MulOpposite.op s)
        exact ⟨this.2, this.1⟩)
  ext x
  have hx : x.unop ∈ MulOpposite.op ⁻¹' I := this ▸ Set.mem_univ _
  simpa using hx

theorem Simple.left [Finite S] (h : Simple S) (s t : S) : ∃ w, w * t * s = s := by
  have : Finite Sᵐᵒᵖ := Finite.of_equiv S MulOpposite.opEquiv
  obtain ⟨w, hw⟩ := h.op.right (MulOpposite.op s) (MulOpposite.op t)
  refine ⟨w.unop, ?_⟩
  have := congrArg MulOpposite.unop hw
  simpa [mul_assoc] using this

/-- The ideals used for a non-regular semigroup. -/
theorem exists_ideals_of_not_regular [Finite S] (h : ¬ Regular S) :
    ∃ I J : Set S, IsIdeal I ∧ IsIdeal J ∧ I.Nonempty ∧ (∃ k ∈ J, k ∉ I) ∧
      ∀ a ∈ J, ∀ b ∈ J, a * b ∈ I := by
  unfold Regular at h; push Not at h
  obtain ⟨x, hx⟩ := h
  set J : Set S := {y | ∃ u v : WithOne S, (y : WithOne S) = u * x * v} with hJ
  set I : Set S := {y | y ∈ J ∧ ¬ ∃ u v : WithOne S, (x : WithOne S) = u * y * v} with hI
  have hJi : IsIdeal J := by
    rintro y ⟨u, v, huv⟩ s
    exact ⟨⟨s * u, v, by rw [WithOne.coe_mul, huv]; simp only [mul_assoc]⟩,
      ⟨u, v * s, by rw [WithOne.coe_mul, huv]; simp only [mul_assoc]⟩⟩
  have hIi : IsIdeal I := by
    rintro y ⟨hy, hn⟩ s
    refine ⟨⟨(hJi y hy s).1, ?_⟩, ⟨(hJi y hy s).2, ?_⟩⟩
    · rintro ⟨u, v, huv⟩
      exact hn ⟨u * s, v, by rw [huv, WithOne.coe_mul]; simp only [mul_assoc]⟩
    · rintro ⟨u, v, huv⟩
      exact hn ⟨u, s * v, by rw [huv, WithOne.coe_mul]; simp only [mul_assoc]⟩
  have hxJ : x ∈ J := ⟨1, 1, by simp⟩
  have hprod : ∀ a ∈ J, ∀ b ∈ J, a * b ∈ I := by
    rintro a ⟨p, q, ha⟩ b ⟨r, t, hb⟩
    refine ⟨(hJi a ⟨p, q, ha⟩ b).2, ?_⟩
    rintro ⟨u, v, huv⟩
    obtain ⟨z, hz⟩ := regular_of_factor (x := (x : WithOne S)) (p := u * p) (q := q * r)
      (r := t * v) (by
        conv_lhs => rw [huv, WithOne.coe_mul, ha, hb]
        simp only [mul_assoc])
    rcases wcases z with rfl | ⟨a, rfl⟩
    · have h1 : x = x * x := by rw [mul_one] at hz; exact_mod_cast hz
      exact hx x (by rw [← h1, ← h1])
    · exact hx a (by exact_mod_cast hz.symm)
  exact ⟨I, J, hIi, hJi, ⟨_, hprod x hxJ x hxJ⟩, ⟨x, hxJ, fun hh => hh.2 ⟨1, 1, by simp⟩⟩, hprod⟩

end CSUBDIR
