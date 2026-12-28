import UNION2F.Basic

/-! # Lemma A: the case `x * y = x` with `x`, `y` in different pieces -/

namespace UNION2F

open scoped Pointwise

universe u
variable {S : Type u} [Semigroup S] {F G : Set S} {ℓ : S → ℕ}

/-- The largest ideal of `S` inside `F`. -/
def J (F : Set S) (j : S) : Prop :=
  j ∈ F ∧ (∀ s, s * j ∈ F) ∧ (∀ t, j * t ∈ F) ∧ ∀ s t, s * j * t ∈ F

lemma J.left {j : S} (h : J F j) (s : S) : J F (s * j) :=
  ⟨h.2.1 s, fun s' => by rw [← mul_assoc]; exact h.2.1 _, fun t => h.2.2.2 s t,
    fun s' t => by rw [← mul_assoc]; exact h.2.2.2 _ t⟩

lemma J.right {j : S} (h : J F j) (t : S) : J F (j * t) :=
  ⟨h.2.2.1 t, fun s => by rw [← mul_assoc]; exact h.2.2.2 s t,
    fun t' => by rw [mul_assoc]; exact h.2.2.1 _,
    fun s t' => by rw [← mul_assoc, mul_assoc]; exact h.2.2.2 s _⟩

/-- Step (1). -/
lemma J_of_fix (h : Dec F G ℓ) {x y : S} (hx : x ∈ F) (hy : y ∈ G) (e : x * y = x) : J F x := by
  have k1 : ∀ z, z * y = z → z ∈ F := fun z hz => (h.cover z).resolve_right fun hc => by
    have := h.G.len hc hy
    have := h.G.pos hy
    rw [hz] at *; omega
  have k2 : ∀ z, y * z = z → z ∈ F := fun z hz => (h.cover z).resolve_right fun hc => by
    have := h.G.len hy hc
    have := h.G.pos hy
    rw [hz] at *; omega
  have sx : ∀ s, s * x ∈ F := fun s => k1 _ (by rw [mul_assoc, e])
  have step : ∀ z ∈ F, z * y = z → y * z ∈ F → ∀ t, z * t ∈ F := by
    intro z hz hzy hyz t
    have : z * (y * z) = z * z := by rw [← mul_assoc, hzy]
    have := (h.F.levi hz hyz hz hz this rfl).2
    exact k2 _ (by rw [← mul_assoc, this])
  exact ⟨hx, sx, step x hx e (sx y), fun s => step _ (sx s) (by rw [mul_assoc, e])
    (by rw [← mul_assoc]; exact sx _)⟩

/-- Step (2): the length of the retraction, and what elements of retraction length 0 do. -/
lemma retraction (h : Dec F G ℓ) {x : S} (hx : J F x) :
    ∃ μ : S → ℕ, (∀ s t, μ (s * t) = μ s + μ t) ∧ (∀ f ∈ F, μ f = ℓ f) ∧
      (∀ c, μ c = 0 → ∀ p ∈ F, p * c ∈ F → p * c = p) ∧
      (∀ c, μ c = 0 → ∀ q ∈ F, c * q ∈ F → c * q = q) := by
  obtain ⟨c, hc, d, hd, hcd, lc, ld, -⟩ := h.F.two
  have link : ∀ {j k : S}, J F j → J F k → ∀ s, ℓ (j * s) + ℓ k = ℓ j + ℓ (s * k) := by
    intro j k hj hk s
    rw [← h.F.len (hj.2.2.1 s) hk.1, ← h.F.len hj.1 (hk.2.1 s), mul_assoc]
  have ge : ∀ {j : S}, J F j → ∀ s, ℓ j ≤ ℓ (j * s) := by
    intro j hj s
    by_contra hlt
    obtain ⟨a, ha, b, hb, e, la⟩ := h.F.split hj.1 (h.F.pos (hj.2.2.1 s)) (not_le.1 hlt)
    have hk : ∀ k, J F k → k = b * (s * k) := by
      intro k hk
      have : a * (b * (s * k)) = j * s * k := by rw [← mul_assoc, e, mul_assoc]
      exact (h.F.levi ha (h.F.mul hb (hk.2.1 s)) (hj.2.2.1 s) hk.1 this la).2.symm
    have first : ∃ b₁ ∈ F, ℓ b₁ = 1 ∧ ∀ k, J F k → ∃ m ∈ F, k = b₁ * m := by
      rcases Nat.lt_or_ge 1 (ℓ b) with hb1 | hb1
      · obtain ⟨b₁, h1, b₂, h2, e2, l2⟩ := h.F.split hb Nat.one_pos hb1
        exact ⟨b₁, h1, l2, fun k hkJ => ⟨b₂ * (s * k), h.F.mul h2 (hkJ.2.1 s), by
          rw [← mul_assoc, e2]; exact hk k hkJ⟩⟩
      · exact ⟨b, hb, le_antisymm hb1 (h.F.pos hb), fun k hkJ => ⟨s * k, hkJ.2.1 s, hk k hkJ⟩⟩
    obtain ⟨b₁, h1, l1, hf⟩ := first
    obtain ⟨m, hm, e1⟩ := hf _ (hx.left c)
    obtain ⟨n, hn, e2⟩ := hf _ (hx.left d)
    exact hcd ((h.F.levi hc hx.1 h1 hm e1 (by omega)).1.trans
      (h.F.levi hd hx.1 h1 hn e2 (by omega)).1.symm)
  have key : ∀ {j : S}, J F j → ∀ s, ℓ (j * s) = ℓ j + (ℓ (x * s) - ℓ x) := by
    intro j hj s
    have := link hj hx s
    have := link hx hx s
    have := ge hx s
    omega
  have fix : ∀ s, ℓ (x * s) - ℓ x = 0 → ∀ j k, J F j → J F k → j * s = j ∧ s * k = k := by
    intro s hs j k hj hk
    have := h.F.levi (hj.2.2.1 s) hk.1 hj.1 (hk.2.1 s) (mul_assoc _ _ _) (by rw [key hj, hs]; rfl)
    exact ⟨this.1, this.2.symm⟩
  refine ⟨fun s => ℓ (x * s) - ℓ x, fun s t => ?_, fun f hf => ?_, fun c hc p hp hpc => ?_,
    fun c hc q hq hcq => ?_⟩
  · have h1 := key hx s
    have := key (hx.right s) t
    rw [mul_assoc] at this
    change ℓ (x * (s * t)) - ℓ x = (ℓ (x * s) - ℓ x) + (ℓ (x * t) - ℓ x)
    omega
  · have := h.F.len hx.1 hf
    change ℓ (x * f) - ℓ x = _
    omega
  · have : x * (p * c) = x * p := by rw [← mul_assoc]; exact (fix c hc _ x (hx.right p) hx).1
    exact (h.F.levi hx.1 hpc hx.1 hp this rfl).2
  · have e : c * q * x = q * x := by rw [mul_assoc]; exact (fix c hc x _ hx (hx.left q)).2
    have l1 := h.F.len hcq hx.1
    have l2 := h.F.len hq hx.1
    rw [e] at l1
    exact (h.F.levi hcq hx.1 hq hx.1 e (by omega)).1

/-- `c ^ (n+1)`. -/
def cp (c : S) : ℕ → S
  | 0 => c
  | n + 1 => cp c n * c

lemma cp_comm (c : S) : ∀ n, c * cp c n = cp c n * c
  | 0 => rfl
  | n + 1 => by rw [cp, ← mul_assoc, cp_comm c n]

/-- Step (3), the mixed case: one letter `c` of `G` retracts to the empty word, `d` does not. -/
lemma mixed (h : Dec F G ℓ) {μ : S → ℕ} (hm : ∀ s t, μ (s * t) = μ s + μ t)
    (hF : ∀ f ∈ F, μ f = ℓ f) (hR : ∀ c, μ c = 0 → ∀ p ∈ F, p * c ∈ F → p * c = p)
    (hL : ∀ c, μ c = 0 → ∀ q ∈ F, c * q ∈ F → c * q = q)
    {c d : S} (hc : c ∈ G) (hcd : ∀ x ∈ G, ℓ x = 1 → x = c ∨ x = d)
    (h0 : μ c = 0) (hd : 0 < μ d) : ResiduallyFinite S := by
  intro r s hrs
  let m := ℓ r
  let I : Set S := {x | μ r < μ x}
  let B : Set S := I ∪ {x | ∃ a ∈ G, ∃ b ∈ G, x = a * cp c m * b}
  have hcp : ∀ n, cp c n ∈ G ∧ n < ℓ (cp c n) := by
    intro n
    induction n with
    | zero => exact ⟨hc, h.G.pos hc⟩
    | succ n ih =>
      have h1 := h.G.len ih.1 hc
      have h2 := h.G.pos hc
      exact ⟨h.G.mul ih.1 hc, by change _ < ℓ (cp c n * c); omega⟩
  have hI : IsIdeal I := by
    intro x (hx : μ r < μ x) t
    constructor
    · change μ r < μ (t * x); rw [hm]; omega
    · change μ r < μ (x * t); rw [hm]; omega
  have hrB : r ∉ B := by
    rintro (hr | ⟨a, ha, b, hb, e⟩)
    · exact lt_irrefl (μ r) hr
    · have h1 := h.G.len (h.G.mul ha (hcp m).1) hb
      have h2 := h.G.len ha (hcp m).1
      have h3 := (hcp m).2
      rw [← e] at h1
      change ℓ r < _ at h3
      omega
  have pr : ∀ p : WithOne S, p * ↑c = p ∨ ∃ a ∈ G, p * ↑c = (a : WithOne S) := by
    intro p
    induction p using w1_cases with
    | one => exact .inr ⟨c, hc, one_mul _⟩
    | coe p =>
      rcases h.cover (p * c) with h1 | h1
      · left
        have hp : p ∈ F := (h.cover p).resolve_right fun hp => h.disj h1 (h.G.mul hp hc)
        rw [← WithOne.coe_mul, hR c h0 p hp h1]
      · exact .inr ⟨_, h1, rfl⟩
  have ql : ∀ q : WithOne S, ↑c * q = q ∨ ∃ a ∈ G, ↑c * q = (a : WithOne S) := by
    intro q
    induction q using w1_cases with
    | one => exact .inr ⟨c, hc, mul_one _⟩
    | coe q =>
      rcases h.cover (c * q) with h1 | h1
      · left
        have hq : q ∈ F := (h.cover q).resolve_right fun hq => h.disj h1 (h.G.mul hc hq)
        rw [← WithOne.coe_mul, hL c h0 q hq h1]
      · exact .inr ⟨_, h1, rfl⟩
  have hT : syn B (cp c (m + 2)) (cp c (m + 3)) := by
    have e1 : cp c (m + 2) = c * cp c m * c := by rw [cp_comm]; rfl
    have e2 : cp c (m + 3) = c * c * cp c m * c := by
      rw [mul_assoc c c, cp_comm, ← mul_assoc, cp_comm]; rfl
    have e3 : cp c (m + 3) = c * cp c m * c * c := by rw [cp_comm]; rfl
    intro p q
    rcases pr p with hp | ⟨a, ha, hp⟩
    · left
      have h1 : p * ↑(cp c (m + 2)) * q = p * ↑c * (↑(cp c m) * ↑c * q) := by
        rw [e1]; simp only [WithOne.coe_mul, mul_assoc]
      have h2 : p * ↑(cp c (m + 3)) * q = p * ↑c * ↑c * (↑(cp c m) * ↑c * q) := by
        rw [e2]; simp only [WithOne.coe_mul, mul_assoc]
      rw [h1, h2, hp, hp]
    · rcases ql q with hq | ⟨b, hb, hq⟩
      · left
        have h2 : p * ↑(cp c (m + 3)) * q = p * ↑(cp c (m + 2)) * (↑c * q) := by
          rw [e1, e3]; simp only [WithOne.coe_mul, mul_assoc]
        rw [h2, hq]
      · right
        refine ⟨a * cp c m * b, .inr ⟨a, ha, b, hb, rfl⟩, a * c * cp c m * b,
          .inr ⟨a * c, h.G.mul ha hc, b, hb, rfl⟩, ?_, ?_⟩
        · rw [WithOne.coe_mul, WithOne.coe_mul, ← hp, ← hq, e1]
          simp only [WithOne.coe_mul, mul_assoc]
        · rw [WithOne.coe_mul, WithOne.coe_mul, WithOne.coe_mul, ← hp, ← hq, e2]
          simp only [WithOne.coe_mul, mul_assoc]
  let Q := (syn B).Quotient
  let π : S → Q := fun x => (x : (syn B).Quotient)
  have hπ : ∀ x y, π (x * y) = π x * π y := fun x y => Con.coe_mul x y
  have hstab : ∀ j, π (cp c (m + 2 + j)) = π (cp c (m + 2)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change π (cp c (m + 2 + j) * c) = _
      rw [hπ, ih, ← hπ]
      exact ((Con.eq (syn B)).2 hT).symm
  have hC : (Set.range fun i => π (cp c i)).Finite := by
    refine ((Set.finite_Iic (m + 2)).image fun i => π (cp c i)).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ m + 2
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hi).le
      exact ⟨m + 2, le_refl (m + 2), (hstab j).symm⟩
  have hU : ∀ k, (π '' {g | g ∈ G ∧ μ g < k}).Finite := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let C : Set Q := Set.range fun i => π (cp c i)
      let U : Set Q := π '' {g | g ∈ G ∧ μ g < k}
      let D : Set Q := {π d}
      have hDf : D.Finite := Set.finite_singleton _
      have hfin : (C ∪ (D ∪ D * U) ∪ C * (D ∪ D * U)).Finite :=
        (hC.union (hDf.union (hDf.mul ih))).union (hC.mul (hDf.union (hDf.mul ih)))
      refine hfin.subset ?_
      rintro _ ⟨g, ⟨hg, hgk⟩, rfl⟩
      refine h.G.ind (Q := fun g => μ g < k + 1 → π g ∈ C ∪ (D ∪ D * U) ∪ C * (D ∪ D * U))
        ?_ ?_ g hg hgk
      · intro a ha hl _
        rcases hcd a ha hl with rfl | rfl
        · exact .inl (.inl ⟨0, rfl⟩)
        · exact .inl (.inr (.inl rfl))
      · intro a ha hl x hx ih' hlt
        rw [hm] at hlt
        rw [hπ]
        rcases hcd a ha hl with rfl | rfl
        · rcases ih' (by omega) with (⟨i, hi⟩ | hx') | ⟨_, ⟨i, rfl⟩, w, hw, hx'⟩
          · refine .inl (.inl ⟨i + 1, ?_⟩)
            change π (cp a i * a) = _
            rw [← cp_comm, hπ]; exact congrArg _ hi
          · exact .inr (Set.mul_mem_mul ⟨0, rfl⟩ hx')
          · refine .inr ⟨π (cp a (i + 1)), ⟨i + 1, rfl⟩, w, hw, ?_⟩
            change π (cp a i * a) * w = _
            rw [← cp_comm, hπ, mul_assoc]; exact congrArg _ hx'
        · exact .inl (.inr (.inr (Set.mul_mem_mul rfl ⟨x, ⟨hx, by omega⟩, rfl⟩)))
  refine separated_of_syn B (finite_quot _ _ (((one_class (syn B) I
    (syn_ideal hI Set.subset_union_left)).union ((h.F.fin (μ r)).image π)).union
      (hU (μ r + 1))) fun x => ?_) hrB hrs
  by_cases hx : μ r < μ x
  · exact .inl (.inl ⟨x, hx, rfl⟩)
  · rcases h.cover x with hxF | hxG
    · exact .inl (.inr ⟨x, ⟨hxF, by rw [← hF x hxF]; omega⟩, rfl⟩)
    · exact .inr ⟨x, ⟨hxG, by omega⟩, rfl⟩

/-- Lemma A. -/
theorem residuallyFinite_of_fix (h : Dec F G ℓ) {x y : S} (hx : x ∈ F) (hy : y ∈ G)
    (e : x * y = x) : ResiduallyFinite S := by
  obtain ⟨μ, hm, hF, hR, hL⟩ := retraction h (J_of_fix h hx hy e)
  obtain ⟨c, hc, d, hd, -, -, -, hcd⟩ := h.G.two
  rcases Nat.eq_zero_or_pos (μ c) with c0 | c0 <;> rcases Nat.eq_zero_or_pos (μ d) with d0 | d0
  · -- both letters of `G` retract to the empty word
    have hG0 : ∀ g ∈ G, μ g = 0 := h.G.ind
      (fun a ha hl => by rcases hcd a ha hl with rfl | rfl <;> assumption)
      (fun a ha hl x _ hx => by
        rw [hm, hx]; rcases hcd a ha hl with rfl | rfl <;> simpa)
    have inF : ∀ z, 0 < μ z → z ∈ F := fun z hz => (h.cover z).resolve_right fun hc => by
      have := hG0 z hc; omega
    have posF : ∀ f ∈ F, 0 < μ f := fun f hf => by rw [hF f hf]; exact h.F.pos hf
    intro r s hrs
    rcases h.cover r with hr | hr
    · let I : Set S := {x | ℓ r < μ x}
      have hI : IsIdeal I := by
        intro x (hx : ℓ r < μ x) t
        constructor
        · change ℓ r < μ (t * x); rw [hm]; omega
        · change ℓ r < μ (x * t); rw [hm]; omega
      let B : Set S := I ∪ G
      have hrB : r ∉ B := by
        rintro (h1 | h1)
        · have h1' : ℓ r < μ r := h1
          rw [hF r hr] at h1'; exact lt_irrefl _ h1'
        · exact h.disj hr h1
      have pl : ∀ p : WithOne S, (∀ g ∈ G, p * ↑g = p) ∨
          ∀ g ∈ G, ∃ a ∈ G, p * ↑g = (a : WithOne S) := by
        intro p
        induction p using w1_cases with
        | one => exact .inr fun g hg => ⟨g, hg, one_mul _⟩
        | coe p =>
          rcases h.cover p with hp | hp
          · exact .inl fun g hg => by
              rw [← WithOne.coe_mul, hR g (hG0 g hg) p hp (inF _ (by
                rw [hm]; have := posF p hp; omega))]
          · exact .inr fun g hg => ⟨p * g, h.G.mul hp hg, rfl⟩
      have qr : ∀ q : WithOne S, (∀ g ∈ G, ↑g * q = q) ∨
          ∀ g ∈ G, ∃ a ∈ G, ↑g * q = (a : WithOne S) := by
        intro q
        induction q using w1_cases with
        | one => exact .inr fun g hg => ⟨g, hg, mul_one _⟩
        | coe q =>
          rcases h.cover q with hq | hq
          · exact .inl fun g hg => by
              rw [← WithOne.coe_mul, hL g (hG0 g hg) q hq (inF _ (by
                rw [hm]; have := posF q hq; omega))]
          · exact .inr fun g hg => ⟨g * q, h.G.mul hg hq, rfl⟩
      have hGc : ∀ g ∈ G, ∀ g' ∈ G, syn B g g' := by
        intro g hg g' hg' p q
        rcases pl p with hp | hp
        · left; rw [hp g hg, hp g' hg']
        · obtain ⟨a, ha, ea⟩ := hp g hg
          obtain ⟨a', ha', ea'⟩ := hp g' hg'
          rw [ea, ea']
          rcases qr q with hq | hq
          · left; rw [hq a ha, hq a' ha']
          · obtain ⟨b, hb, eb⟩ := hq a ha
            obtain ⟨b', hb', eb'⟩ := hq a' ha'
            exact .inr ⟨b, .inr hb, b', .inr hb', eb, eb'⟩
      refine separated_of_syn B (finite_quot _ _ (((one_class (syn B) I
        (syn_ideal hI Set.subset_union_left)).union (one_class (syn B) G hGc)).union
          ((h.F.fin (ℓ r)).image fun x : S => (x : (syn B).Quotient))) fun x => ?_) hrB hrs
      by_cases hx : ℓ r < μ x
      · exact .inl (.inl ⟨x, hx, rfl⟩)
      · rcases h.cover x with hxF | hxG
        · exact .inr ⟨x, ⟨hxF, by rw [← hF x hxF]; omega⟩, rfl⟩
        · exact .inl (.inr ⟨x, hxG, rfl⟩)
    · refine separated_of_ideal {x | x ∈ F ∨ ℓ r < ℓ x} ?_ ?_ ?_ hrs
      · intro x hx t
        by_cases hxF : x ∈ F
        · exact ⟨.inl (inF _ (by rw [hm]; have := posF x hxF; omega)),
            .inl (inF _ (by rw [hm]; have := posF x hxF; omega))⟩
        · have hl : ℓ r < ℓ x := hx.resolve_left hxF
          have hxG := (h.cover x).resolve_left hxF
          rcases h.cover t with ht | ht
          · exact ⟨.inl (inF _ (by rw [hm]; have := posF t ht; omega)),
              .inl (inF _ (by rw [hm]; have := posF t ht; omega))⟩
          · have l1 := h.G.len ht hxG
            have l2 := h.G.len hxG ht
            exact ⟨.inr (by omega), .inr (by omega)⟩
      · refine (h.G.fin (ℓ r)).subset fun x hx => ?_
        have hx' : ¬ (x ∈ F ∨ ℓ r < ℓ x) := hx
        push Not at hx'
        exact ⟨(h.cover x).resolve_left hx'.1, hx'.2⟩
      · rintro (h1 | h1)
        · exact h.disj h1 hr
        · exact lt_irrefl _ h1
  · exact mixed h hm hF hR hL hc hcd c0 d0
  · exact mixed h hm hF hR hL hd (fun x hx hl => (hcd x hx hl).symm) d0 c0
  · -- no letter of `G` retracts to the empty word
    have hG1 : ∀ g ∈ G, ℓ g ≤ μ g := h.G.ind
      (fun a ha hl => by rcases hcd a ha hl with rfl | rfl <;> omega)
      (fun a ha hl x hx ih => by
        have := h.G.len ha hx
        rw [hm]; rcases hcd a ha hl with rfl | rfl <;> omega)
    intro r s hrs
    refine separated_of_ideal {x | μ r < μ x} ?_ ?_ (lt_irrefl (μ r)) hrs
    · intro x (hx : μ r < μ x) t
      constructor
      · change μ r < μ (t * x); rw [hm]; omega
      · change μ r < μ (x * t); rw [hm]; omega
    · refine ((h.F.fin (μ r)).union (h.G.fin (μ r))).subset fun x hx => ?_
      have hx' : μ x ≤ μ r := not_lt.1 hx
      rcases h.cover x with hc | hc
      · exact .inl ⟨hc, by rw [← hF x hc]; exact hx'⟩
      · exact .inr ⟨hc, (hG1 x hc).trans hx'⟩

end UNION2F
