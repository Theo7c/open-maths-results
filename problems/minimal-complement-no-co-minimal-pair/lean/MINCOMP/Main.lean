import MINCOMP.Defs

/-! Proofs of the three parts and of the source question. -/

open scoped Pointwise

namespace MINCOMP

lemma isComplement_iff (A B : Set ℤ) :
    IsComplement A B ↔ ∀ z : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  simp only [IsComplement, Set.eq_univ_iff_forall, Set.mem_add]

/-- A complement is minimal iff every element `a` has a dependent integer `z`: every
representation of `z` uses `a`. -/
lemma isMinimal_iff (A B : Set ℤ) :
    IsMinimalComplement A B ↔ (∀ z : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = z) ∧
      ∀ a ∈ A, ∃ z : ℤ, ∀ a' ∈ A, ∀ b ∈ B, a' + b = z → a' = a := by
  rw [IsMinimalComplement, isComplement_iff]
  refine and_congr_right fun _ => ⟨fun h a ha => ?_, fun h A' hA' hc => ?_⟩
  · have h1 := h (A \ {a}) (Set.sdiff_singleton_ssubset.2 ha)
    rw [isComplement_iff] at h1
    push Not at h1
    obtain ⟨z, hz⟩ := h1
    refine ⟨z, fun a' ha' b hb hab => ?_⟩
    by_contra hne
    exact hz a' ⟨ha', hne⟩ b hb hab
  · obtain ⟨a, ha, hna⟩ := Set.exists_of_ssubset hA'
    obtain ⟨z, hz⟩ := h a ha
    obtain ⟨a', ha', b, hb, hab⟩ := (isComplement_iff _ _).1 hc z
    exact hna (hz a' (hA'.1 ha') b hb hab ▸ ha')

lemma mem_C (z : ℤ) : z ∈ C ↔ (0 ≤ z ∧ z % 2 = 0) ∨ (z < 0 ∧ z % 4 = 3) := by
  constructor
  · rintro (⟨n, h⟩ | ⟨n, h⟩) <;> omega
  · rintro (h | h)
    · exact .inl ⟨(z / 2).toNat, by omega⟩
    · exact .inr ⟨((-1 - z) / 4).toNat, by omega⟩

lemma mem_W0 (z : ℤ) : z ∈ W0 ↔ z = 0 ∨ z = 1 ∨ (z < 0 ∧ z % 4 = 2) := by
  constructor
  · rintro ((h | h) | ⟨n, h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · omega
  · rintro (h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr ⟨((-2 - z) / 4).toNat, by omega⟩

theorem part1 : Part1 := by
  have m4 (z : ℤ) : z ∈ ({0, 1, 2, 3} : Set ℤ) ↔ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by simp
  rw [Part1, isMinimal_iff]
  simp only [m4, mem_C]
  constructor
  · intro z
    have key (a : ℤ) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3)
        (h : (0 ≤ z - a ∧ (z - a) % 2 = 0) ∨ (z - a < 0 ∧ (z - a) % 4 = 3)) :
        ∃ a, (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧
          ∃ b, ((0 ≤ b ∧ b % 2 = 0) ∨ (b < 0 ∧ b % 4 = 3)) ∧ a + b = z :=
      ⟨a, ha, z - a, h, by ring⟩
    by_cases h0 : 0 ≤ z
    · by_cases h2 : z % 2 = 0
      · exact key 0 (by omega) (by omega)
      · by_cases h1 : 1 ≤ z
        · exact key 1 (by omega) (by omega)
        · omega
    · have : z % 4 = 3 ∨ z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 := by omega
      rcases this with h | h | h | h
      · exact key 0 (by omega) (by omega)
      · exact key 1 (by omega) (by omega)
      · exact key 2 (by omega) (by omega)
      · exact key 3 (by omega) (by omega)
  · rintro a (rfl | rfl | rfl | rfl)
    · exact ⟨-1, fun a' ha' b hb h => by omega⟩
    · exact ⟨-4, fun a' ha' b hb h => by omega⟩
    · exact ⟨-3, fun a' ha' b hb h => by omega⟩
    · exact ⟨-2, fun a' ha' b hb h => by omega⟩

theorem part2 : Part2 := by
  rw [Part2, isMinimal_iff]
  simp only [mem_W0, mem_C]
  constructor
  · intro z
    have key (w : ℤ) (hw : w = 0 ∨ w = 1 ∨ (w < 0 ∧ w % 4 = 2))
        (h : (0 ≤ z - w ∧ (z - w) % 2 = 0) ∨ (z - w < 0 ∧ (z - w) % 4 = 3)) :
        ∃ a, ((0 ≤ a ∧ a % 2 = 0) ∨ (a < 0 ∧ a % 4 = 3)) ∧
          ∃ b, (b = 0 ∨ b = 1 ∨ (b < 0 ∧ b % 4 = 2)) ∧ a + b = z :=
      ⟨z - w, h, w, hw, by ring⟩
    by_cases h2 : z % 2 = 0
    · by_cases h0 : 0 ≤ z
      · exact key 0 (by omega) (by omega)
      · exact key (4 * z - 2) (by omega) (by omega)
    · by_cases h0 : 1 ≤ z
      · exact key 1 (by omega) (by omega)
      · by_cases h4 : z % 4 = 3
        · exact key 0 (by omega) (by omega)
        · exact key (-2) (by omega) (by omega)
  · rintro c (hc | hc)
    · exact ⟨c + 1, fun a' ha' b hb h => by omega⟩
    · exact ⟨c, fun a' ha' b hb h => by omega⟩

section Part3

variable {W : Set ℤ}

/-- If the elements of `W` of parity `r` are bounded below, then `W` has two elements of the other
parity `s` that differ mod 4. -/
lemma two_classes (hcov : ∀ z : ℤ, ∃ c ∈ C, ∃ w ∈ W, c + w = z) {r s b : ℤ}
    (hrs : r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0) (hb : ∀ w ∈ W, w % 2 = r → b ≤ w) :
    ∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ % 2 = s ∧ w₂ % 2 = s ∧ w₁ < w₂ := by
  obtain ⟨c, hc, w, hw, h⟩ := hcov (2 * b - 4 * |b| - 2 + r)
  obtain ⟨c', hc', w', hw', h'⟩ := hcov (2 * b - 4 * |b| - 4 + r)
  rw [mem_C] at hc hc'
  have h1 := hb w hw
  have h2 := hb w' hw'
  have h3 := neg_abs_le b
  have h4 := le_abs_self b
  have e1 : w % 2 = s := by omega
  have e2 : w' % 2 = s := by omega
  rcases lt_trichotomy w w' with h5 | h5 | h5
  · exact ⟨w, hw, w', hw', e1, e2, h5⟩
  · omega
  · exact ⟨w', hw', w, hw, e2, e1, h5⟩

/-- Fact (*): if `q` is least in `W` of its parity and `z` of that parity depends on `m`
(even, at least 0), then `z = m + q`. -/
lemma star (hcov : ∀ z : ℤ, ∃ c ∈ C, ∃ w ∈ W, c + w = z) {m q z : ℤ} (hm : 0 ≤ m ∧ m % 2 = 0)
    (hq : q ∈ W) (hmin : ∀ w ∈ W, w % 2 = q % 2 → q ≤ w) (hz : z % 2 = q % 2)
    (hdep : ∀ c ∈ C, ∀ w ∈ W, c + w = z → c = m) : z = m + q := by
  obtain ⟨c, hc, w, hw, h⟩ := hcov z
  have h1 := hdep c hc w hw h
  have h2 := hmin w hw (by omega)
  have h3 := hdep (z - q) ((mem_C _).2 (by omega)) q hq (by ring)
  omega

/-- Case A. -/
lemma caseA (hcov : ∀ z : ℤ, ∃ c ∈ C, ∃ w ∈ W, c + w = z)
    (hdepC : ∀ c ∈ C, ∃ z : ℤ, ∀ c' ∈ C, ∀ w ∈ W, c' + w = z → c' = c) {b₀ b₁ : ℤ}
    (h0 : ∀ w ∈ W, w % 2 = 0 → b₀ ≤ w) (h1 : ∀ w ∈ W, w % 2 = 1 → b₁ ≤ w) : False := by
  have main (r s b b' : ℤ) (hrs : r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0)
      (hb : ∀ w ∈ W, w % 2 = r → b ≤ w) (hb' : ∀ w ∈ W, w % 2 = s → b' ≤ w) :
      ∃ N : ℤ, ∀ m, N ≤ m → 0 ≤ m → m % 2 = 0 → ∀ z, z % 2 = s →
        ¬ ∀ c ∈ C, ∀ w ∈ W, c + w = z → c = m := by
    obtain ⟨w₁, hw₁, w₂, hw₂, p₁, p₂, hlt⟩ := two_classes hcov hrs hb
    obtain ⟨q, ⟨hq, hqs⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun w => w ∈ W ∧ w % 2 = s)
      ⟨b', fun w hw => hb' w hw.1 hw.2⟩ ⟨w₁, hw₁, p₁⟩
    have hq2 : q < w₂ := lt_of_le_of_lt (hmin w₁ ⟨hw₁, p₁⟩) hlt
    refine ⟨w₂ - q, fun m hN hm hm2 z hz hdep => ?_⟩
    have e := star hcov ⟨hm, hm2⟩ hq (fun w hw h => hmin w ⟨hw, by omega⟩) (by omega) hdep
    have := hdep (z - w₂) ((mem_C _).2 (by omega)) w₂ hw₂ (by ring)
    omega
  obtain ⟨N, hN⟩ := main 0 1 b₀ b₁ (by omega) h0 h1
  obtain ⟨N', hN'⟩ := main 1 0 b₁ b₀ (by omega) h1 h0
  have a1 := le_abs_self N
  have a2 := le_abs_self N'
  have a3 := abs_nonneg N
  have a4 := abs_nonneg N'
  obtain ⟨z, hz⟩ := hdepC (2 * (|N| + |N'|)) ((mem_C _).2 (by omega))
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · exact hN' _ (by omega) (by omega) (by omega) z h hz
  · exact hN _ (by omega) (by omega) (by omega) z h hz

/-- Case B. -/
lemma caseB (hdepC : ∀ c ∈ C, ∃ z : ℤ, ∀ c' ∈ C, ∀ w ∈ W, c' + w = z → c' = c)
    (h0 : ∀ b : ℤ, ∃ w ∈ W, w % 2 = 0 ∧ w < b) (h1 : ∀ b : ℤ, ∃ w ∈ W, w % 2 = 1 ∧ w < b) :
    False := by
  obtain ⟨z, hz⟩ := hdepC (-1) ((mem_C _).2 (by omega))
  obtain ⟨w, hw, hp, hlt⟩ : ∃ w ∈ W, w % 2 = z % 2 ∧ w < z := by
    rcases Int.emod_two_eq_zero_or_one z with h | h <;> rw [h]
    · exact h0 z
    · exact h1 z
  have := hz (z - w) ((mem_C _).2 (by omega)) w hw (by ring)
  omega

/-- Case C: parity `r` unbounded below, the other parity `s` bounded below. -/
lemma caseC (hcov : ∀ z : ℤ, ∃ c ∈ C, ∃ w ∈ W, c + w = z)
    (hdepC : ∀ c ∈ C, ∃ z : ℤ, ∀ c' ∈ C, ∀ w ∈ W, c' + w = z → c' = c)
    (hdepW : ∀ w ∈ W, ∃ z : ℤ, ∀ w' ∈ W, ∀ c ∈ C, w' + c = z → w' = w) {r s b : ℤ}
    (hrs : r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0)
    (hr : ∀ b : ℤ, ∃ w ∈ W, w % 2 = r ∧ w < b) (hs : ∀ w ∈ W, w % 2 = s → b ≤ w) : False := by
  -- a dependent of an even element of `C` has parity `s`
  have par (m z : ℤ) (hdep : ∀ c ∈ C, ∀ w ∈ W, c + w = z → c = m) : z % 2 = s := by
    by_contra hne
    obtain ⟨w, hw, hp, hlt⟩ := hr (min z (z - m))
    have h1 := min_le_left z (z - m)
    have h2 := min_le_right z (z - m)
    have := hdep (z - w) ((mem_C _).2 (by omega)) w hw (by ring)
    omega
  -- the least element `q` of parity `s`
  obtain ⟨w₁, hw₁, p₁⟩ : ∃ w ∈ W, w % 2 = s := by
    obtain ⟨z, hz⟩ := hdepC 0 ((mem_C _).2 (by omega))
    obtain ⟨c, hc, w, hw, h⟩ := hcov z
    have h1 := hz c hc w hw h
    have h2 := par 0 z hz
    exact ⟨w, hw, by omega⟩
  obtain ⟨q, ⟨hq, hqs⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun w => w ∈ W ∧ w % 2 = s)
    ⟨b, fun w hw => hs w hw.1 hw.2⟩ ⟨w₁, hw₁, p₁⟩
  -- `m + q` depends on `m`
  have dep (m : ℤ) (hm : 0 ≤ m ∧ m % 2 = 0) : ∀ c ∈ C, ∀ w ∈ W, c + w = m + q → c = m := by
    obtain ⟨z, hz⟩ := hdepC m ((mem_C _).2 (.inl hm))
    have h1 := par m z hz
    have h2 := star hcov hm hq (fun w hw h => hmin w ⟨hw, by omega⟩) (by omega) hz
    rwa [h2] at hz
  -- elements of parity `r` are at most `q - 1`
  have top (w : ℤ) (hw : w ∈ W) (hp : w % 2 = r) : w ≤ q - 1 := by
    by_contra hlt
    have := dep (w - 1 - q) (by omega) (-1) ((mem_C _).2 (by omega)) w hw (by ring)
    omega
  have hq1 : q - 1 ∈ W := by
    obtain ⟨c, hc, w, hw, h⟩ := hcov (q - 2)
    rw [mem_C] at hc
    have h1 := top w hw
    have h2 : w % 2 = s → q ≤ w := fun h => hmin w ⟨hw, h⟩
    have : w = q - 1 := by omega
    exact this ▸ hw
  have hq3 : q - 3 ∈ W := by
    obtain ⟨c, hc, w, hw, h⟩ := hcov (q - 4)
    rw [mem_C] at hc
    have h1 := top w hw
    have h2 : w % 2 = s → q ≤ w := fun h => hmin w ⟨hw, h⟩
    have : w = q - 3 := by omega
    exact this ▸ hw
  -- any other element of parity `r` has no dependent
  obtain ⟨w, hw, hp, hlt⟩ := hr (q - 3)
  obtain ⟨z, hz⟩ := hdepW w hw
  have use (w' : ℤ) (hw' : w' ∈ W) (hc : (0 ≤ z - w' ∧ (z - w') % 2 = 0) ∨
      (z - w' < 0 ∧ (z - w') % 4 = 3)) : w' = w :=
    hz w' hw' (z - w') ((mem_C _).2 hc) (by ring)
  by_cases hzr : z % 2 = r
  · obtain ⟨w', hw', hp', hlt'⟩ := hr (min z w)
    have h1 := min_le_left z w
    have h2 := min_le_right z w
    have := use w' hw' (by omega)
    omega
  · by_cases hzq : q ≤ z
    · have := use q hq (by omega)
      omega
    · by_cases h4 : (z - q) % 4 = 2
      · have := use (q - 1) hq1 (by omega)
        omega
      · have := use (q - 3) hq3 (by omega)
        omega

end Part3

theorem part3 : Part3 := by
  rintro ⟨W, h1, h2⟩
  obtain ⟨hcov, hdepC⟩ := (isMinimal_iff _ _).1 h1
  obtain ⟨-, hdepW⟩ := (isMinimal_iff _ _).1 h2
  by_cases h0 : ∃ b : ℤ, ∀ w ∈ W, w % 2 = 0 → b ≤ w <;>
  by_cases h1 : ∃ b : ℤ, ∀ w ∈ W, w % 2 = 1 → b ≤ w
  · obtain ⟨b₀, h0⟩ := h0
    obtain ⟨b₁, h1⟩ := h1
    exact caseA hcov hdepC h0 h1
  · obtain ⟨b₀, h0⟩ := h0
    push Not at h1
    exact caseC hcov hdepC hdepW (r := 1) (s := 0) (by omega) h1 h0
  · obtain ⟨b₁, h1⟩ := h1
    push Not at h0
    exact caseC hcov hdepC hdepW (r := 0) (s := 1) (by omega) h0 h1
  · push Not at h0 h1
    exact caseB hdepC h0 h1

/-- The Theorem of the paper proof, all three parts. -/
theorem statement : Statement := ⟨part1, part2, part3⟩

/-- The source's question has the answer yes. -/
theorem sourceQuestion : SourceQuestion := ⟨C, ⟨W0, part2⟩, ⟨_, part1⟩, part3⟩

end MINCOMP

#print axioms MINCOMP.statement
#print axioms MINCOMP.sourceQuestion
