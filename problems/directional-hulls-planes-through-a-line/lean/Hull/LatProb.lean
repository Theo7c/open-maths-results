/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Box
import Hull.Plane

/-!
# The lattice problem attached to `W`
-/

namespace ThreePlanes

open Good

/-- The point `x / n` of the plane. -/
noncomputable def pt (n : ℕ) (x : ℤ × ℤ) : E := (x.1 / n, x.2 / n)
/-- Rounding down to the lattice. -/
noncomputable def rd (n : ℕ) (p : E) : ℤ × ℤ := (⌊n * p.1⌋, ⌊n * p.2⌋)
/-- A lattice direction as a real vector. -/
def rl (d : ℤ × ℤ) : E := (d.1, d.2)

theorem pt_add (n : ℕ) (x d : ℤ × ℤ) (j : ℝ) (k : ℤ) (hk : (k : ℝ) = j) :
    pt n (x + k • d) = pt n x + (j / n) • rl d := by
  subst hk
  ext <;> simp [pt, rl] <;> ring

theorem mem_T {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} : x ∈ T n ↔ pt n x ∈ Q := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [T, Q, pt, Set.mem_ofPred_eq]
  rw [le_div_iff₀ h, div_le_div_iff_of_pos_right h, div_le_one h, zero_mul]
  norm_cast

theorem mem_I {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} : x ∈ I n ↔ pt n x ∈ Qi := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [I, Qi, pt, Set.mem_ofPred_eq]
  rw [lt_div_iff₀ h, div_lt_div_iff_of_pos_right h, div_lt_one h, zero_mul]
  norm_cast

theorem rd_mem {n : ℕ} {p : E} (hp : p ∈ Q) : rd n p ∈ T n := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨Int.floor_nonneg.2 (mul_nonneg h hp.1), Int.floor_le_floor
    (mul_le_mul_of_nonneg_left hp.2.1 h), ?_⟩
  have : (⌊n * p.1⌋ : ℝ) ≤ n := (Int.floor_le _).trans (by nlinarith [hp.2.2])
  exact_mod_cast this

theorem Dir_cases {d : ℤ × ℤ} (hd : d ∈ S) : Dir (rl d) ∨ Dir (rl (-d)) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Dir, rl]

section
variable (K : Finset (E × ℝ)) (M : ℝ)

/-- Admissible functions of the lattice problem. -/
structure LAdm (n : ℕ) (u : ℤ × ℤ → ℝ) : Prop where
  conc : ∀ d ∈ S, ∀ p ∈ T n, p + d ∈ T n → p - d ∈ T n → 0 ≤ sd u d p
  ob : ∀ k ∈ K, W K M (pt n (rd n k.1)) ≤ u (rd n k.1)
  lb : ∀ p ∈ T n, -M ≤ u p

/-- The least admissible function of the lattice problem. -/
noncomputable def L (n : ℕ) (x : ℤ × ℤ) : ℝ :=
  sInf ((fun u : ℤ × ℤ → ℝ => u x) '' {u | LAdm K M n u})
end

variable {K : Finset (E × ℝ)} {M B : ℝ}

theorem ladm_W (h : Cfg K M B) {n : ℕ} (hn : 0 < n) : LAdm K M n (fun x => W K M (pt n x)) where
  ob := fun _ _ => le_rfl
  lb := fun p hp => (W_adm h).lb _ ((mem_T hn).1 hp)
  conc := by
    have key : ∀ d ∈ S, Dir (rl d) → ∀ p ∈ T n, p + d ∈ T n → p - d ∈ T n →
        0 ≤ sd (fun x => W K M (pt n x)) d p := by
      intro d _ hd p _ h1 h2
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have e1 : pt n (p + d) = pt n p + (1 / n : ℝ) • rl d := by
        simpa using pt_add n p d 1 1 (by simp)
      have e2 : pt n (p - d) = pt n p + (-(1 / n) : ℝ) • rl d := by
        have := pt_add n p d (-1) (-1) (by simp)
        rwa [neg_one_smul, ← sub_eq_add_neg, neg_div] at this
      have hpos : (0 : ℝ) < 1 / n := by positivity
      have := (W_adm h).dc (rl d) hd (pt n p) (-(1 / n)) 0 (1 / n) (by linarith) hpos.le
        (by rw [← e2]; exact (mem_T hn).1 h2) (by rw [← e1]; exact (mem_T hn).1 h1)
      rw [← e1, ← e2, zero_smul, add_zero] at this
      simp only [sd]
      refine le_of_mul_le_mul_left ?_ hpos
      linarith
    intro d hd p hp h1 h2
    rcases Dir_cases hd with h3 | h3
    · exact key d hd h3 p hp h1 h2
    · rw [← sd_neg]
      exact key (-d) (S_neg hd) h3 p hp (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add])

theorem L_le {n : ℕ} {u : ℤ × ℤ → ℝ} (hu : LAdm K M n u) {x : ℤ × ℤ} (hx : x ∈ T n) :
    L K M n x ≤ u x :=
  csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact hv.lb x hx⟩ ⟨u, hu, rfl⟩

theorem le_L (h : Cfg K M B) {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} {r : ℝ}
    (hr : ∀ u, LAdm K M n u → r ≤ u x) : r ≤ L K M n x :=
  le_csInf ⟨_, _, ladm_W h hn, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hr v hv)

theorem L_adm (h : Cfg K M B) {n : ℕ} (hn : 0 < n) : LAdm K M n (L K M n) where
  ob := fun k hk => le_L h hn fun u hu => hu.ob k hk
  lb := fun p hp => le_L h hn fun u hu => hu.lb p hp
  conc := by
    intro d hd p hp h1 h2
    have : (L K M n (p + d) + L K M n (p - d)) / 2 ≤ L K M n p := by
      refine le_L h hn fun u hu => ?_
      have := hu.conc d hd p hp h1 h2
      have := L_le hu h1
      have := L_le hu h2
      simp only [sd] at *; linarith
    simp only [sd]; linarith

theorem L_le_W (h : Cfg K M B) {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} (hx : x ∈ T n) :
    L K M n x ≤ W K M (pt n x) := L_le (ladm_W h hn) hx

theorem L_le_B (h : Cfg K M B) {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} (hx : x ∈ T n) :
    L K M n x ≤ B := (L_le_W h hn hx).trans (W_le_B h ((mem_T hn).1 hx))

/-- The rounded obstacle points. -/
def Kn (K : Finset (E × ℝ)) (n : ℕ) : Set (ℤ × ℤ) := {x | ∃ k ∈ K, x = rd n k.1}

theorem L_act (h : Cfg K M B) {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} (hx : x ∈ I n) (hK : x ∉ Kn K n) :
    ∃ d ∈ S, sd (L K M n) d x = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hL := L_adm h hn
  have hxT : x ∈ T n := ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have nbT : ∀ d ∈ S, x + d ∈ T n := by
    obtain ⟨i, j⟩ := x
    obtain ⟨h1, h2, h3⟩ := hx
    simp only at h1 h2 h3
    intro d hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [T, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.neg_mk] <;> omega
  have pos : ∀ d ∈ S, 0 < sd (L K M n) d x := fun d hd =>
    lt_of_le_of_ne (hL.conc d hd x hxT (nbT d hd)
      (by rw [sub_eq_add_neg]; exact nbT _ (S_neg hd))) (Ne.symm (hne d hd))
  have s1 : ((1, 0) : ℤ × ℤ) ∈ S := .inl rfl
  have s2 : ((0, 1) : ℤ × ℤ) ∈ S := .inr (.inl rfl)
  have s3 : ((-1, -1) : ℤ × ℤ) ∈ S := .inr (.inr (.inl rfl))
  obtain ⟨δ, hδ, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ d ∈ S, 2 * δ ≤ sd (L K M n) d x := by
    have p1 := pos _ s1; have p2 := pos _ s2; have p3 := pos _ s3
    refine ⟨min (sd (L K M n) (1, 0) x) (min (sd (L K M n) (0, 1) x) (sd (L K M n) (-1, -1) x)) / 2,
      by have := lt_min p1 (lt_min p2 p3); linarith, fun d hd => ?_⟩
    have a1 := min_le_left (sd (L K M n) (1, 0) x)
      (min (sd (L K M n) (0, 1) x) (sd (L K M n) (-1, -1) x))
    have a2 := min_le_right (sd (L K M n) (1, 0) x)
      (min (sd (L K M n) (0, 1) x) (sd (L K M n) (-1, -1) x))
    have a3 := min_le_left (sd (L K M n) (0, 1) x) (sd (L K M n) (-1, -1) x)
    have a4 := min_le_right (sd (L K M n) (0, 1) x) (sd (L K M n) (-1, -1) x)
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (rw [sd_neg]; linarith) | linarith
  set u' : ℤ × ℤ → ℝ := fun y => if y = x then L K M n x - δ else L K M n y with hu'
  have ux : u' x = L K M n x - δ := by simp [hu']
  have uy : ∀ y, y ≠ x → u' y = L K M n y := fun y hy => by simp [hu', hy]
  have ule : ∀ y, u' y ≤ L K M n y := by
    intro y; by_cases hy : y = x
    · rw [hy, ux]; linarith
    · rw [uy y hy]
  have d0 : ∀ d ∈ S, d ≠ 0 := by
    intro d hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have adm : LAdm K M n u' := by
    refine ⟨?_, ?_, ?_⟩
    · intro d hd p hp h1 h2
      by_cases hpx : p = x
      · subst hpx
        have a := hle d hd
        have n0 := d0 d hd
        simp only [sd] at a ⊢
        rw [ux, uy (p + d) (by simpa using n0), uy (p - d) (by simpa using n0)]
        linarith
      · have a := hL.conc d hd p hp h1 h2
        simp only [sd] at a ⊢
        rw [uy p hpx]
        linarith [ule (p + d), ule (p - d)]
    · intro k hk
      rw [uy _ (fun e => hK ⟨k, hk, e.symm⟩)]
      exact hL.ob k hk
    · intro p hp
      by_cases hpx : p = x
      · subst hpx
        have a := hle _ s1
        have b := hL.lb _ (nbT _ s1)
        have c := hL.lb _ (nbT _ (S_neg s1))
        rw [← sub_eq_add_neg] at c
        simp only [sd] at a
        rw [ux]; linarith
      · rw [uy p hpx]; exact hL.lb p hp
  have := L_le adm hxT
  rw [ux] at this
  linarith

theorem L_good (h : Cfg K M B) {n : ℕ} (hn : 0 < n) :
    Good (T n) (I n) (Kn K n) S (L K M n) (1, 0) (0, 1) (-1, -1) :=
  good_of (M := M) (L_adm h hn).conc (fun p hp hK => L_act h hn hp hK) fun p hp hI => by
    have a := L_le_W h hn hp
    rw [W_bdry h ((mem_T hn).1 hp) (fun b => hI ((mem_I hn).2 b))] at a
    exact le_antisymm a ((L_adm h hn).lb p hp)

/-- Concavity over a long lattice segment. -/
theorem L_long (h : Cfg K M B) {n : ℕ} (hn : 0 < n) {d : ℤ × ℤ} (hd : d ∈ S) {x : ℤ × ℤ} {R m : ℕ}
    (hm : m ≤ R) (h0 : x ∈ T n) (h1 : x + R • d ∈ T n) :
    ((R : ℝ) - m) * L K M n x + m * L K M n (x + R • d) ≤ R * L K M n (x + m • d) := by
  have e : ∀ j : ℕ, pt n (x + j • d) = pt n x + ((j : ℝ) / n) • rl d := fun j => by
    have := pt_add n x d j j (by simp)
    rwa [natCast_zsmul] at this
  have mem : ∀ j : ℕ, j ≤ R → x + j • d ∈ T n := by
    intro j hj
    rw [mem_T hn, e]
    refine line_mem Q_convex (a := 0) (c := (R : ℝ) / n) (by positivity)
      (by gcongr) ?_ ?_
    · rw [zero_smul, add_zero]; exact (mem_T hn).1 h0
    · rw [← e]; exact (mem_T hn).1 h1
  have := dconc (f := fun j => L K M n (x + j • d)) (N := R) (fun t ht => by
    have e1 : x + (t + 1) • d + d = x + (t + 2) • d := by simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • d - d = x + t • d := by simp only [add_smul, one_smul]; abel
    have := (L_adm h hn).conc d hd (x + (t + 1) • d) (mem _ (by omega))
      (by rw [e1]; exact mem _ ht) (by rw [e2]; exact mem _ (by omega))
    simp only [sd] at this
    rw [e1, e2] at this
    linarith) hm
  simpa using this

end ThreePlanes
