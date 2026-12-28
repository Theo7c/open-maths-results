import H2ALG.HermId

/-! # The linear algebra at the end of Lemma 3

`S` stands for the skew elements of `A`, `ν` for the map to `W = {u,v}^⊥`, `br` for the
commutator. The bracket would induce a vector product on `W`, which cannot exist when
`dim W ≥ 4`. -/

namespace H2ALG
universe u v w

theorem no_cross {F : Type u} {V : Type w} [Field F] [NeZero (2 : F)] [AddCommGroup V]
    [Module F V] {f : LinearMap.BilinForm F V}
    (hs : ∀ x y, f x y = f y x) (nd : ∀ x, (∀ y, f x y = 0) → x = 0)
    (hd : 6 ≤ Module.rank F V) {S : Type v} (ν : S → V) (br : S → S → S) {u v : V}
    (fuu : f u u = 1) (fvv : f v v = 1) (fuv : f u v = 0)
    (onto : ∀ x, f u x = 0 → f v x = 0 → ∃ n, ν n = x)
    (alt : ∀ n m l, f (ν (br n m)) (ν l) = - f (ν m) (ν (br n l)))
    (neg : ∀ n m, ν (br n m) = - ν (br m n))
    (eq1 : ∀ n m l, ν (br m (br n l)) =
      (4 : F) • (f (ν m) (ν l) • ν n - f (ν n) (ν m) • ν l)) : False := by
  have cyc : ∀ n m l, f (ν (br n m)) (ν l) = f (ν (br l n)) (ν m) := by
    intro n m l
    rw [alt n m l, neg n l, map_neg, neg_neg, hs]
  have h4 : (4 : F) ≠ 0 := by
    have := mul_ne_zero (NeZero.ne (2 : F)) (NeZero.ne (2 : F))
    norm_num at this; exact this
  have lt : ∀ k : ℕ, k < 6 → (k : Cardinal) < Module.rank F V := fun k hk =>
    lt_of_lt_of_le (by exact_mod_cast hk) hd
  have fvu : f v u = 0 := by rw [hs, fuv]
  obtain ⟨n', hn', nn⟩ := exists_aniso hs nd ![u, v] (lt 2 (by norm_num))
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)
    (by intro i; fin_cases i <;> simp [fuu, fvv])
  have n1 : f u n' = 0 := hn' 0
  have n2 : f v n' = 0 := hn' 1
  have n1' : f n' u = 0 := by rw [hs, n1]
  have n2' : f n' v = 0 := by rw [hs, n2]
  obtain ⟨l', hl', ll⟩ := exists_aniso hs nd ![u, v, n'] (lt 3 (by norm_num))
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)
    (by intro i; fin_cases i <;> simp [fuu, fvv, nn])
  have l1 : f u l' = 0 := hl' 0
  have l2 : f v l' = 0 := hl' 1
  have l3 : f n' l' = 0 := hl' 2
  obtain ⟨n, rfl⟩ := onto n' n1 n2
  obtain ⟨l, rfl⟩ := onto l' l1 l2
  obtain ⟨m', hm0, hm'⟩ := exists_orth (f := f)
    ![u, v, ν n, ν l, ν (br n l)] (lt 5 (by norm_num))
  have m1 : f u m' = 0 := hm' 0
  have m2 : f v m' = 0 := hm' 1
  have m3 : f (ν n) m' = 0 := hm' 2
  have m4 : f (ν l) m' = 0 := hm' 3
  have m5 : f (ν (br n l)) m' = 0 := hm' 4
  obtain ⟨m, rfl⟩ := onto m' m1 m2
  -- `ν[m,c] = 0` where `c = [n,l]`
  have mc : ν (br m (br n l)) = 0 := by
    rw [eq1 n m l, m3, hs, m4]; simp
  -- `f(c,c) = 4 f(n,n) f(l,l)`
  have cc : f (ν (br n l)) (ν (br n l)) ≠ 0 := by
    rw [cyc n l _, cyc _ n l, eq1 n l l, l3, zero_smul, sub_zero, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    exact mul_ne_zero h4 (mul_ne_zero ll nn)
  -- hence `f(c,c) ν m = 0`
  have orth : ∀ q, f (ν m) (ν q) = 0 := by
    intro q
    have a := eq1 m (br n l) (br n l)
    have b : f (ν (br (br n l) (br m (br n l)))) (ν q) = 0 := by
      rw [cyc _ _ q, mc, map_zero]
    have m5' : f (ν m) (ν (br n l)) = 0 := by rw [hs, m5]
    rw [a, m5', zero_smul, sub_zero, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply] at b
    exact (mul_eq_zero.1 ((mul_eq_zero.1 b).resolve_left h4)).resolve_left cc
  refine hm0 (nd _ fun y => ?_)
  obtain ⟨q, hy⟩ := onto (y - f u y • u - f v y • v)
    (by simp [fuu, fuv]) (by simp [fvv, fvu])
  have h := orth q
  rw [hy, map_sub, map_sub, map_smul, map_smul, hs _ u, hs _ v, m1, m2] at h
  simpa using h
end H2ALG
