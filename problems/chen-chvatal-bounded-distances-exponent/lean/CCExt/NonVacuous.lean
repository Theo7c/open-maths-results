import CCExt.Statement

/-! # The hypotheses of `MainStatement` are satisfiable for every `k ≥ 1` and every size

For `n > k` we give a space with exactly `k` distances: on `Fin n` put
`dist i j = 1 + min (max i j) k / k` for `i ≠ j`, with values in `[1, 2]`. -/

namespace CCExt

/-- the off-diagonal distance -/
noncomputable def f (k i j : ℕ) : ℝ := 1 + (min (max i j) k : ℕ) / (k : ℝ)

lemma f_bounds (k i j : ℕ) : 1 ≤ f k i j ∧ f k i j ≤ 2 := by
  unfold f
  have h1 : (0 : ℝ) ≤ ((min (max i j) k : ℕ) : ℝ) / k := by positivity
  have h2 : ((min (max i j) k : ℕ) : ℝ) / k ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast min_le_right _ _) (Nat.cast_nonneg _)
  constructor <;> linarith

/-- `Fin n` with this metric. -/
structure Ex (n k : ℕ) where
  val : Fin n

noncomputable instance (n k : ℕ) : MetricSpace (Ex n k) := by
  classical
  exact
  { dist := fun a b => if a = b then 0 else f k a.val b.val
    dist_self := fun a => by simp
    dist_comm := fun a b => by simp only [eq_comm (a := a), f, max_comm]
    dist_triangle := fun a b c => by
      have h1 := f_bounds k a.val b.val
      have h2 := f_bounds k b.val c.val
      have h3 := f_bounds k a.val c.val
      by_cases hab : a = b
      · subst hab; simp
      by_cases hbc : b = c
      · subst hbc; simp
      by_cases hac : a = c
      · subst hac; simp only [if_true, hab, hbc, if_false]; linarith
      · simp only [hab, hbc, hac, if_false]; linarith
    eq_of_dist_eq_zero := fun {a b} h => by
      by_contra hab
      have := f_bounds k a.val b.val
      simp only [hab, if_false] at h; linarith }

lemma Ex.dist_of_ne {n k : ℕ} {a b : Ex n k} (h : a ≠ b) : dist a b = f k a.val b.val :=
  if_neg h

def Ex.equiv (n k : ℕ) : Ex n k ≃ Fin n := ⟨Ex.val, Ex.mk, fun _ => rfl, fun _ => rfl⟩

instance (n k : ℕ) : Fintype (Ex n k) := Fintype.ofEquiv _ (Ex.equiv n k).symm

/-- For every `k ≥ 1` and `n > k` there is a space on `n` points with exactly `k` distances. -/
theorem nonvacuous (k n : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    ∃ (V : Type) (_ : MetricSpace V) (_ : Fintype V),
      Fintype.card V = n ∧ (distances V).ncard = k := by
  refine ⟨Ex n k, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Fintype.card_congr (Ex.equiv n k), Fintype.card_fin]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have : distances (Ex n k) = (fun i : ℕ => 1 + (i : ℝ) / k) '' (Finset.Icc 1 k : Finset ℕ) := by
      ext d; constructor
      · rintro ⟨a, b, hab, rfl⟩
        refine ⟨min (max a.val b.val) k, ?_, (Ex.dist_of_ne hab).symm⟩
        have : (a.val : ℕ) ≠ b.val := fun h => hab (by
          cases a; cases b; simp only [Ex.mk.injEq]; exact Fin.ext h)
        simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · rintro ⟨i, hi, rfl⟩
        simp only [Finset.coe_Icc, Set.mem_Icc] at hi
        have hne : (⟨⟨0, by omega⟩⟩ : Ex n k) ≠ ⟨⟨i, by omega⟩⟩ := by
          intro h; simp only [Ex.mk.injEq, Fin.mk.injEq] at h; omega
        refine ⟨_, _, hne, ?_⟩
        rw [Ex.dist_of_ne hne]
        simp only [f]
        rw [show min (max 0 i) k = i by omega]
    rw [this, Set.ncard_image_of_injective, Set.ncard_coe_finset, Nat.card_Icc]
    · omega
    · intro a b h
      simp only [add_right_inj] at h
      rw [div_left_inj' hk0.ne'] at h
      exact_mod_cast h

end CCExt
