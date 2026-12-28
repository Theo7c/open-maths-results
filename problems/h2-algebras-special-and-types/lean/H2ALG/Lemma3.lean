import H2ALG.Cross

/-! # Lemma 3: the algebra of a nondegenerate form in dimension at least 6 is not a
homomorphic image of any `H_2(A,*)` -/

namespace H2ALG
universe u v w

section lemma3
variable {F : Type u} {A : Type v} {V : Type w} [Field F] [NeZero (2 : F)] [Ring A]
  [Algebra F A] {σ : Involution F A} [AddCommGroup V] [Module F V]
  {f : LinearMap.BilinForm F V}

open Herm

omit [NeZero (2 : F)] in
theorem bmul_fst (x y : BilAlg f) : (x * y).1 = x.1 * y.1 + f x.2 y.2 := rfl
omit [NeZero (2 : F)] in
theorem bmul_snd (x y : BilAlg f) : (x * y).2 = x.1 • y.2 + y.1 • x.2 := rfl

/-- If `u² = v² = 1` and `u.v = 0` then `u` has no scalar part. -/
theorem fst_zero {u v : BilAlg f} (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = 0) :
    u.1 = 0 := by
  by_contra h
  have a1 : (u * u).2 = 0 := by rw [hu]; rfl
  rw [bmul_snd, ← two_smul F, smul_smul] at a1
  have u2 : u.2 = 0 := (smul_eq_zero.1 a1).resolve_left (mul_ne_zero (NeZero.ne _) h)
  have b1 : (u * v).1 = 0 := by rw [huv]; rfl
  have b2 : (u * v).2 = 0 := by rw [huv]; rfl
  rw [bmul_fst, u2, map_zero, LinearMap.zero_apply, add_zero] at b1
  rw [bmul_snd, u2, smul_zero, add_zero] at b2
  have v1 := (mul_eq_zero.1 b1).resolve_left h
  have v2 := (smul_eq_zero.1 b2).resolve_left h
  have c1 : (v * v).1 = 1 := by rw [hv]; rfl
  rw [bmul_fst, v1, v2] at c1
  simp at c1

set_option maxHeartbeats 1000000 in
/-- **Lemma 3.** -/
theorem lemma3 (hs : ∀ x y, f x y = f y x) (nd : ∀ x, (∀ y, f x y = 0) → x = 0)
    (hd : 6 ≤ Module.rank F V) (φ : Herm σ →ₗ[F] BilAlg f)
    (hm : ∀ x y, φ (x * y) = φ x * φ y) : ¬ Function.Surjective φ := by
  intro hsurj
  have h1 : φ 1 = 1 := by
    obtain ⟨X, hX⟩ := hsurj 1
    have h := hm 1 X
    rw [one_mul, hX] at h
    apply Prod.ext
    · have := congrArg Prod.fst h
      change (1 : F) = (φ 1).1 * 1 + f (φ 1).2 0 at this
      rw [map_zero, add_zero, mul_one] at this
      exact this.symm
    · have := congrArg Prod.snd h
      change (0 : V) = (φ 1).1 • (0 : V) + (1 : F) • (φ 1).2 at this
      rw [smul_zero, zero_add, one_smul] at this
      exact this.symm
  obtain ⟨u, hu⟩ : ∃ u, u = φ (U σ 1 (s1 σ)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = φ (H σ 1 (s1 σ)) := ⟨_, rfl⟩
  have uu : u * u = 1 := by rw [hu, ← hm, U1_sq, h1]
  have vv : v * v = 1 := by rw [hv, ← hm, H1_sq, h1]
  have uv : u * v = 0 := by rw [hu, hv, ← hm, U1_H1, map_zero]
  have vu : v * u = 0 := by
    rw [hu, hv, ← hm, mul_comm, U1_H1, map_zero]
  have u1 := fst_zero uu vv uv
  have v1 := fst_zero vv uu vu
  have fuu : f u.2 u.2 = 1 := by
    have : (u * u).1 = 1 := by rw [uu]; rfl
    rwa [bmul_fst, u1, mul_zero, zero_add] at this
  have fvv : f v.2 v.2 = 1 := by
    have : (v * v).1 = 1 := by rw [vv]; rfl
    rwa [bmul_fst, v1, mul_zero, zero_add] at this
  have fuv : f u.2 v.2 = 0 := by
    have : (u * v).1 = 0 := by rw [uv]; rfl
    rwa [bmul_fst, u1, zero_mul, zero_add] at this
  -- elements killed by u or v
  have kill : ∀ (t y : BilAlg f), t.1 = 0 → f t.2 t.2 = 1 → t * y = 0 →
      y.1 = 0 ∧ f t.2 y.2 = 0 := by
    intro t y t1 t2 h
    have a : (t * y).1 = 0 := by rw [h]; rfl
    have b : (t * y).2 = 0 := by rw [h]; rfl
    rw [bmul_fst, t1, zero_mul, zero_add] at a
    rw [bmul_snd, t1, zero_smul, zero_add] at b
    refine ⟨(smul_eq_zero.1 b).resolve_right fun h0 => ?_, a⟩
    rw [h0, map_zero] at t2; exact zero_ne_one t2
  -- even elements go to scalars
  have fix : ∀ (t y : BilAlg f), t.1 = 0 → (y * t) * t = y → y.2 = f y.2 t.2 • t.2 := by
    intro t y t1 h
    have a : ((y * t) * t).2 = y.2 := by rw [h]
    rw [bmul_snd, bmul_fst, bmul_snd, t1, mul_zero, zero_add, zero_smul, add_zero] at a
    exact a.symm
  have even : ∀ z hz, (φ (Z σ z hz)).2 = 0 := by
    intro z hz
    have a := fix u (φ (Z σ z hz)) u1 (by rw [hu, ← hm, ← hm, Z_U_U])
    have b := fix v (φ (Z σ z hz)) v1 (by rw [hv, ← hm, ← hm, Z_H_H])
    have c : f (φ (Z σ z hz)).2 u.2 = 0 := by
      rw [b, map_smul, LinearMap.smul_apply, hs v.2 u.2, fuv, smul_zero]
    rw [a, c, zero_smul]
  have odd : ∀ n hn, (φ (K σ n hn)).1 = 0 ∧ f u.2 (φ (K σ n hn)).2 = 0 ∧
      f v.2 (φ (K σ n hn)).2 = 0 := by
    intro n hn
    have a := kill u (φ (K σ n hn)) u1 fuu (by rw [hu, ← hm, U1_K, map_zero])
    have b := kill v (φ (K σ n hn)) v1 fvv (by rw [hv, ← hm, H1_K, map_zero])
    exact ⟨a.1, a.2, b.2⟩
  have onto : ∀ x : V, f u.2 x = 0 → f v.2 x = 0 → ∃ n hn, (φ (K σ n hn)).2 = x := by
    intro x hx1 hx2
    obtain ⟨X, hX⟩ := hsurj ((0 : F), x)
    obtain ⟨z₁, z₂, z₃, n, h₁, h₂, h₃, hn, rfl⟩ := decomp X
    refine ⟨n, hn, ?_⟩
    rw [map_add, map_add, map_add, hm, hm, ← hu, ← hv] at hX
    have h := congrArg Prod.snd hX
    change (φ (Z σ z₁ h₁)).2 + (u * φ (Z σ z₂ h₂)).2 + (v * φ (Z σ z₃ h₃)).2
      + (φ (K σ n hn)).2 = x at h
    simp only [bmul_snd, even, u1, v1, zero_smul, smul_zero, zero_add] at h
    have hu' := congrArg (f u.2) h
    have hv' := congrArg (f v.2) h
    rw [map_add, map_add, map_smul, map_smul, fuu, fuv, (odd n hn).2.1, hx1] at hu'
    rw [map_add, map_add, map_smul, map_smul, fvv, hs, fuv, (odd n hn).2.2, hx2] at hv'
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hu' hv'
    rw [hu', hv', zero_smul, zero_smul, zero_add, zero_add] at h
    exact h
  -- the trilinear form `f(ν[n,m], ν l)` is alternating
  have alt : ∀ n m l hn hm' hl, f (φ (K σ _ (skew_comm (n := n) (m := m) hn hm'))).2
      (φ (K σ l hl)).2 = - f (φ (K σ m hm')).2 (φ (K σ _ (skew_comm (n := n) (m := l) hn hl))).2 := by
    intro n m l hn hm' hl
    have h := congrArg φ (K_alt (F := F) hn hm' hl)
    rw [map_add, map_smul, hm, hm, hm, hm, hm, hm, ← hu, ← hv] at h
    have h' := congrArg Prod.fst h
    change (_ * _ : BilAlg f).1 + (_ * _ : BilAlg f).1 = (-2 : F) * (_ * _ : BilAlg f).1 at h'
    have o1 := odd _ (skew_comm hn hm')
    have o2 := odd _ (skew_comm hn hl)
    have on := odd n hn
    have om := odd m hm'
    have ol := odd l hl
    simp only [bmul_fst, bmul_snd, o1.1, on.1, om.1, ol.1, u1, v1, zero_mul, mul_zero, zero_add,
      add_zero, zero_smul, smul_zero, map_zero, map_smul, LinearMap.smul_apply,
      LinearMap.zero_apply, on.2.2, on.2.1, map_add] at h'
    exact eq_neg_of_add_eq_zero_left h'
  -- equation (1)
  have eq1 : ∀ n m l hn hm' hl,
      (φ (K σ _ (skew_comm (n := m) (m := n * l - l * n) hm' (skew_comm hn hl)))).2 =
        (4 : F) • (f (φ (K σ m hm')).2 (φ (K σ l hl)).2 • (φ (K σ n hn)).2
          - f (φ (K σ n hn)).2 (φ (K σ m hm')).2 • (φ (K σ l hl)).2) := by
    intro n m l hn hm' hl
    have h := congrArg φ (K_assoc (F := F) hn hm' hl)
    rw [map_neg, map_smul, map_sub, hm, hm, hm, hm] at h
    have h' := congrArg Prod.snd h
    change (4 : F) • ((_ * _ : BilAlg f).2 - (_ * _ : BilAlg f).2) = -_ at h'
    have on := odd n hn
    have om := odd m hm'
    have ol := odd l hl
    simp only [bmul_fst, bmul_snd, on.1, om.1, ol.1, zero_mul, zero_add, add_zero,
      zero_smul, smul_zero] at h'
    rw [← neg_eq_iff_eq_neg] at h'
    rw [← h', ← smul_neg, neg_sub]
  have hbr : ∀ n m : {n : A // σ.toFun n = -n},
      σ.toFun (n.1 * m.1 - m.1 * n.1) = -(n.1 * m.1 - m.1 * n.1) := fun n m =>
    skew_comm n.2 m.2
  exact no_cross hs nd hd (S := {n : A // σ.toFun n = -n})
    (fun n => (φ (K σ n.1 n.2)).2) (fun n m => ⟨_, hbr n m⟩) fuu fvv fuv
    (fun x h1 h2 => by obtain ⟨n, hn, h⟩ := onto x h1 h2; exact ⟨⟨n, hn⟩, h⟩)
    (fun n m l => alt n.1 m.1 l.1 n.2 m.2 l.2)
    (fun n m => by
      change (φ (K σ _ (skew_comm n.2 m.2))).2 = _
      rw [K_neg n.2 m.2, map_neg]; rfl)
    (fun n m l => eq1 n.1 m.1 l.1 n.2 m.2 l.2)
end lemma3
end H2ALG
