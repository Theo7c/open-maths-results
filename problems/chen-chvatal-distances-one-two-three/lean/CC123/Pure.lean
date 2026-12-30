import CC123.Growth

/-! Averaging, and lines all of whose generators have the same length 2 or 3. -/

set_option linter.unusedSectionVars false
namespace CC123
open Finset
variable {V : Type*} [DecidableEq V]

/-- With fewer than `n` lines some line has at least `n` ordered generators. -/
theorem exists_rich {d : V → V → ℕ} {S : Finset V} (h2 : 2 ≤ S.card) (hfew : L d S < S.card) :
    ∃ M, S.card ≤ (S.offDiag.filter fun p => ln d S p.1 p.2 = M).card := by
  by_contra hcon
  push Not at hcon
  have h := card_le_mul_card_image (f := fun p : V × V => ln d S p.1 p.2) S.offDiag (S.card - 1)
    (fun M _ => by have := hcon M; omega)
  rw [offDiag_card] at h
  have h3 : (S.offDiag.image fun p => ln d S p.1 p.2).card ≤ S.card - 1 := by
    have : L d S = (S.offDiag.image fun p => ln d S p.1 p.2).card := rfl
    omega
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 2 := ⟨S.card - 2, by omega⟩
  have h4 := h.trans (Nat.mul_le_mul_left _ h3)
  rw [hk] at h4
  have e1 : (k + 2) * (k + 2) - (k + 2) = (k + 1) * (k + 2) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  have e2 : k + 2 - 1 = k + 1 := rfl
  rw [e1, e2] at h4
  have := Nat.le_of_mul_le_mul_left h4 (by omega)
  omega

theorem aux1 : ∀ e ∈ [1, 2, 3], ∀ p ∈ [1, 2, 3], ∀ a ∈ [1, 2, 3], ∀ a' ∈ [1, 2, 3], ∀ b ∈ [1, 2, 3], ∀ b' ∈ [1, 2, 3],
    (e = 2 → p ≠ 2) → (e ≠ 2 → p = 2) → (e + a = a' ∨ e + a' = a ∨ a + a' = e) →
    (e + b = b' ∨ e + b' = b ∨ b + b' = e) → (p + a = b ∨ p + b = a ∨ a + b = p) →
    ¬ (p + a' = b' ∨ p + b' = a' ∨ a' + b' = p) := by decide +kernel

theorem par : ∀ ex ∈ [1, 2, 3], ∀ ez ∈ [1, 2, 3], ∀ a ∈ [1, 2, 3], ∀ a' ∈ [1, 2, 3], ∀ c ∈ [1, 2, 3], ∀ c' ∈ [1, 2, 3],
    (ez + a = a' ∨ ez + a' = a ∨ a + a' = ez) → (ez + c = c' ∨ ez + c' = c ∨ c + c' = ez) →
    (ex + a = c ∨ ex + c = a ∨ a + c = ex) → (ex + a' = c' ∨ ex + c' = a' ∨ a' + c' = ex) →
    (ex = 2 ↔ ez = 2) := by decide +kernel

theorem aux2 {p e q : ℕ} (h : e + p = q ∨ e + q = p ∨ p + q = e) : p + e = q ∨ p + q = e ∨ e + q = p := by omega
theorem aux3 {p e q : ℕ} (h : e + p = q ∨ e + q = p ∨ p + q = e) : p + q = e ∨ p + e = q ∨ q + e = p := by omega
theorem aux4 {p q : ℕ} (h : 2 + p = q ∨ 2 + q = p ∨ p + q = 2) (hq : q = 1 ∨ q = 2 ∨ q = 3)
    (hp : p = 1 ∨ p = 2 ∨ p = 3) : p ≠ 2 := by omega

theorem pure_case {d : V → V → ℕ} {S M : Finset V} (c : Ctx d S M)
    (uq : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → ln d S x y = M → ln d S x z = M → y = z) : False := by
  have h := c.isD
  let P := S.offDiag.filter fun p => ln d S p.1 p.2 = M
  have memPair : ∀ {p}, p ∈ P ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ln d S p.1 p.2 = M := by
    intro p; simp only [P, mem_filter, mem_offDiag]; tauto
  have uniq : ∀ {x y z}, (x, y) ∈ P → (x, z) ∈ P → y = z := by
    intro x y z hy hz
    obtain ⟨hx, hyS, hxy, hl⟩ := memPair.1 hy
    obtain ⟨_, hzS, hxz, hl'⟩ := memPair.1 hz
    simp only at hx hyS hxy hl hzS hxz hl'
    exact uq x hx y hyS z hzS hxy hxz hl hl'
  have himg : P.image Prod.fst = S := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp', rfl⟩ := mem_image.1 hx
      exact (memPair.1 hp').1
    · rw [card_image_of_injOn]
      · exact c.many
      · rintro ⟨x, y⟩ hy ⟨x', z⟩ hz (rfl : x = x')
        rw [uniq hy hz]
  have ex : ∀ x : V, ∃ y, x ∈ S → (x, y) ∈ P := by
    intro x
    by_cases hx : x ∈ S
    · rw [← himg] at hx
      obtain ⟨⟨a, b⟩, hp', rfl⟩ := mem_image.1 hx
      exact ⟨b, fun _ => hp'⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose s hs using ex
  have sS : ∀ x ∈ S, s x ∈ S := fun x hx => (memPair.1 (hs x hx)).2.1
  have sne : ∀ x ∈ S, x ≠ s x := fun x hx => (memPair.1 (hs x hx)).2.2.1
  have sl : ∀ x ∈ S, ln d S x (s x) = M := fun x hx => (memPair.1 (hs x hx)).2.2.2
  have ss : ∀ x ∈ S, s (s x) = x := by
    intro x hx
    refine uniq (hs _ (sS x hx)) (memPair.2 ⟨sS x hx, hx, (sne x hx).symm, ?_⟩)
    show ln d S (s x) x = M
    rw [ln_symm h]; exact sl x hx
  have allM : ∀ x ∈ S, x ∈ M := fun x hx => by rw [← sl x hx]; exact left_mem_ln h hx
  -- distances from a point `w` to a pair `z, s z`
  have hpair : ∀ z ∈ S, ∀ w ∈ S, d z (s z) + d w z = d w (s z) ∨ d z (s z) + d w (s z) = d w z ∨
      d w z + d w (s z) = d z (s z) := by
    intro z hz w hw
    have := allM w hw
    rw [← sl z hz, mem_ln, h.symm z w, h.symm (s z) w] at this
    exact this.2
  -- generators of length 2 do not occur together with odd ones
  have hpar : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → x ≠ s z → (d x (s x) = 2 ↔ d z (s z) = 2) := by
    intro x hx z hz hxz hxsz
    have n1 : s x ≠ z := fun hh => hxsz (by rw [← hh, ss x hx])
    have n2 : s x ≠ s z := fun hh => hxz (by rw [← ss x hx, hh, ss z hz])
    have k1 := hpair x hx z hz
    have k2 := hpair x hx (s z) (sS z hz)
    rw [h.symm z x, h.symm z (s x)] at k1
    rw [h.symm (s z) x, h.symm (s z) (s x)] at k2
    exact par _ (mem123 h (sne x hx)) _ (mem123 h (sne z hz)) _ (mem123 h hxz) _ (mem123 h hxsz)
      _ (mem123 h n1) _ (mem123 h n2) (hpair z hz x hx) (hpair z hz (s x) (sS x hx)) k1 k2
  have even : Even S.card := by
    have : ∑ x ∈ S, (1 : ZMod 2) = 0 :=
      sum_involution (fun x _ => s x) (fun _ _ => by decide) (fun x hx _ => (sne x hx).symm)
        (fun x hx => sS x hx) (fun x hx => ss x hx)
    rw [sum_const, nsmul_eq_mul, mul_one] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this
  -- a line for every pair of pairs
  let F : Finset V → Finset V := fun N => S.filter fun z => z ∈ N ∧ s z ∈ N
  let Q := S.offDiag.filter fun p => p.2 ≠ s p.1
  have memQ : ∀ {p}, p ∈ Q ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ p.2 ≠ s p.1 := by
    intro p; simp only [Q, mem_filter, mem_offDiag]; tauto
  have exN : ∀ p : V × V, ∃ N, p ∈ Q → N ∈ lines d S ∧ F N = {p.1, s p.1, p.2, s p.2} := by
    rintro ⟨x, y⟩
    by_cases hq : (x, y) ∈ Q
    swap
    · exact ⟨∅, fun h => absurd h hq⟩
    obtain ⟨hx, hy, hxy, hys⟩ := memQ.1 hq
    simp only at hx hy hxy hys
    have hxsy : x ≠ s y := fun hh => hys (by rw [hh, ss y hy])
    -- choose y' in the pair of y
    obtain ⟨y', hy', hxy', hysx, hset, hd2⟩ : ∃ y' ∈ S, x ≠ y' ∧ y' ≠ s x ∧
        (({x, s x, y', s y'} : Finset V) = {x, s x, y, s y}) ∧ (d x (s x) ≠ 2 → d x y' = 2) := by
      by_cases hc : d x (s x) ≠ 2 → d x y = 2
      · exact ⟨y, hy, hxy, hys, rfl, hc⟩
      · push Not at hc
        refine ⟨s y, sS y hy, hxsy, fun hh => hxy ?_, ?_, fun _ => ?_⟩
        · rw [← ss x hx, ← hh, ss y hy]
        · rw [ss y hy]; ext z; simp only [mem_insert, mem_singleton]; tauto
        · have h1 := hpair y hy x hx
          have h2 := h.rng x y hxy
          have h3 := h.rng x (s y) hxsy
          have h4 := hpar x hx y hy hxy hxsy
          have h5 := h.rng y (s y) (sne y hy)
          obtain ⟨hc1, hc2⟩ := hc
          have h6 : d y (s y) ≠ 2 := fun hh => hc1 (h4.2 hh)
          clear hpair hpar
          omega
    refine ⟨ln d S x y', fun _ => ⟨ln_mem_lines hx hy' hxy', ?_⟩⟩
    simp only
    rw [← hset]
    have a1 := hpair x hx y' hy'
    have a2 := hpair y' hy' x hx
    have r1 := h.rng x y' hxy'
    have r2 := h.rng y' (s x) hysx
    have hx's : x ≠ s y' := fun hh => hysx (by rw [hh, ss y' hy'])
    have r3 := h.rng x (s y') hx's
    have b3 := h.symm x y'
    ext z
    simp only [F, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, h1, h2⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2, c3, c4⟩ := hcon
      rw [mem_ln] at h1 h2
      have g1 := hpair z hz x hx
      have g2 := hpair z hz y' hy'
      have t1 := mem123 h (Ne.symm c1)
      have t2 := mem123 h (Ne.symm c3)
      have t3 := mem123 h (x := x) (y := s z) (fun hh => c2 (by rw [hh, ss z hz]))
      have t4 := mem123 h (x := y') (y := s z) (fun hh => c4 (by rw [hh, ss z hz]))
      have q1 := hpar x hx z hz (Ne.symm c1) (fun hh => c2 (by rw [hh, ss z hz]))
      have q2 := hpar x hx y' hy' hxy' hx's
      refine aux1 _ (mem123 h (sne z hz)) _ (mem123 h hxy') _ t1 _ t3 _ t2 _ t4 ?_ (fun hh => hd2 fun h' => hh (q1.1 h'))
        g1 g2 h1.2 h2.2
      intro hh
      rw [q2.1 (q1.2 hh)] at a2
      exact aux4 a2 r3 r1
    · have m1 : x ∈ ln d S x y' := left_mem_ln h hx
      have m2 : y' ∈ ln d S x y' := right_mem_ln h hy'
      have m3 : s x ∈ ln d S x y' := by rw [mem_ln]; rw [← b3] at a1; exact ⟨sS x hx, aux2 a1⟩
      have m4 : s y' ∈ ln d S x y' := by rw [mem_ln]; exact ⟨sS y' hy', aux3 a2⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hx, m1, m3⟩
      · exact ⟨sS x hx, m3, by rw [ss x hx]; exact m1⟩
      · exact ⟨hy', m2, m4⟩
      · exact ⟨sS y' hy', m4, by rw [ss y' hy']; exact m2⟩
  choose N hN using exN
  have hfib : Q.card ≤ 8 * (Q.image N).card := by
    refine card_le_mul_card_image Q 8 fun X hX => ?_
    obtain ⟨p0, hp0, rfl⟩ := mem_image.1 hX
    have hF := (hN p0 hp0).2
    have hF4 : (F (N p0)).card ≤ 4 := by rw [hF]; exact card_le_four
    have hsub : (Q.filter fun p => N p = N p0) ⊆
        ((F (N p0)).sigma fun x => F (N p0) \ {x, s x}).image fun q => (q.1, q.2) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hq, hNe⟩ := mem_filter.1 hxy
      have hF' := (hN _ hq).2
      rw [hNe] at hF'
      obtain ⟨_, _, hne, hns⟩ := memQ.1 hq
      refine mem_image.2 ⟨⟨x, y⟩, mem_sigma.2 ⟨by rw [hF']; simp, mem_sdiff.2 ⟨by rw [hF']; simp, ?_⟩⟩, rfl⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne.symm, hns⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ 2 fun x hx => ?_).trans (by rw [smul_eq_mul]; omega)
    obtain ⟨hxS, hx1, hx2⟩ := mem_filter.1 hx
    have hsF : ({x, s x} : Finset V) ⊆ F (N p0) := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [mem_singleton.1 hz]; exact mem_filter.2 ⟨sS x hxS, hx2, by rw [ss x hxS]; exact hx1⟩
    have := card_sdiff_of_subset hsF
    rw [card_pair (sne x hxS)] at this
    omega
  have hQ : S.card * (S.card - 2) ≤ Q.card := by
    have : S.card * (S.card - 2) ≤ (S.sigma fun x => S \ {x, s x}).card := by
      rw [card_sigma, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      have := card_sdiff_of_subset (show ({x, s x} : Finset V) ⊆ S by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [mem_singleton.1 hz]; exact sS x hx)
      rw [card_pair (sne x hx)] at this
      omega
    refine this.trans ?_
    refine card_le_card_of_injOn (fun q => (q.1, q.2)) ?_ ?_
    · rintro ⟨x, y⟩ hq
      obtain ⟨hx, hy⟩ := mem_sigma.1 hq
      obtain ⟨hy, hy'⟩ := mem_sdiff.1 hy
      simp only [mem_insert, mem_singleton, not_or] at hy'
      exact memQ.2 ⟨hx, hy, Ne.symm hy'.1, hy'.2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ hh
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh; rfl
  have hL : (Q.image N).card ≤ L d S := card_le_card fun X hX => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hX
    exact (hN p hp).1
  have h9 := c.nine
  have hfew := c.few
  obtain ⟨k, hk⟩ := even
  obtain ⟨j, hj⟩ : ∃ j, S.card = j + 10 := ⟨S.card - 10, by omega⟩
  rw [hj] at hQ hfew
  have e1 : j + 10 - 2 = j + 8 := rfl
  rw [e1] at hQ
  nlinarith

end CC123
