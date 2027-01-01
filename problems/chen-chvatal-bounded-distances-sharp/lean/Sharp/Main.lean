import Sharp.Descent

/-! Explicit finite form of Aboulker et al., Conjecture 1.3. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V] [Fintype V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

/-- Equilateral sets have at most 3r points when the ambient space has
at most r² lines. Each pair determines its own line on restriction. -/
lemma equilateral (hd : 0 < d) (hr : 1 ≤ r)
    (hm : sz (linesF V) ≤ r^2) (hX : ∀ u ∈ X, ∀ a ∈ X, u ≠ a → dist u a = d) :
    sz X ≤ 3*r := by
  have hf : ∀ L : Set V, sz (arcs X X fun u a => u ≠ a ∧ line u a = L) ≤ 2 := by
    intro L
    let E := arcs X X fun u a => u ≠ a ∧ line u a = L
    rcases E.eq_empty_or_nonempty with h0|h0
    · change sz E ≤ _
      rw [h0]; simp [sz]
    obtain ⟨⟨u,a⟩,he⟩ := h0
    obtain ⟨hu,ha,hn,hl⟩ := mem_arcs.mp he
    have e : Same d L u a := ⟨hX _ hu _ ha hn,hl⟩
    have ht : ∀ x ∈ X, x ∈ L → x = u ∨ x = a := by
      intro x hx h
      by_contra! neq
      have hc := e.col h
      rw [hX _ hu _ hx (Ne.symm neq.1),hX _ ha _ hx (Ne.symm neq.2)] at hc
      rcases hc with h'|h'|h' <;> linarith
    have hs : E ⊆ ({(u,a),(a,u)} : Finset (V × V)) := by
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,hxy,hl'⟩ := mem_arcs.mp h
      have g : Same d L x y := ⟨hX _ hx _ hy hxy,hl'⟩
      rcases ht x hx g.left with rfl|rfl <;> rcases ht y hy g.right with rfl|rfl
      · exact absurd rfl hxy
      · exact mem_insert_self _ _
      · exact mem_insert.mpr (.inr (mem_singleton.mpr rfl))
      · exact absurd rfl hxy
    exact (sz_mono hs).trans (sz_two _ _)
  have h1 := by_line (X := X) (P := fun u a => u ≠ a) (fun _ _ _ _ h => h) hf
  rw [rows] at h1
  have h2 : sz X * (sz X - 1) ≤ sz (linesF V) * 2 := by
    refine (mass ?_).trans h1
    intro u hu
    have eq : row X (fun u a => u ≠ a) u = X.erase u := by
      ext a
      simp only [mem_row,mem_erase,ne_comm (a := u),and_comm]
    rw [eq]
    have h : sz (X.erase u) + 1 = sz X := by
      unfold sz
      exact_mod_cast card_erase_add_one hu
    linarith
  have hp : 0 < r := by linarith
  apply quadratic (b := 1) (c := 2) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc
    _ ≤ sz X * (sz X - 1) := mul_le_mul_of_nonneg_left (by linarith) (sz0 _)
    _ ≤ _ := by linarith

lemma many_distances (hr : 1 ≤ r) (hm : sz (linesF V) ≤ r^2)
    (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) (p : V) :
    (Fintype.card V : ℝ) ≤ 1 + sz D * sz (linesF V) * (3*r) := by
  let A := (univ : Finset V).erase p
  let g := fun u : V => (dist p u,line p u)
  have hg : ∀ u ∈ A, g u ∈ D ×ˢ linesF V := by
    intro u hu
    have hn := Ne.symm (mem_erase.mp hu).1
    exact mem_product.mpr ⟨hD _ _ hn,mem_linesF hn⟩
  have hf : ∀ z ∈ D ×ˢ linesF V, sz (A.filter fun u => g u = z) ≤ 3*r := by
    rintro ⟨d,L⟩ _
    let X := A.filter fun u => g u = (d,L)
    rcases X.eq_empty_or_nonempty with h0|h0
    · change sz X ≤ _
      rw [h0]
      simp only [sz,card_empty,Nat.cast_zero]
      linarith
    obtain ⟨u,hu⟩ := h0
    have he : ∀ a ∈ X, Same d L p a :=
      fun _ h => Prod.mk.inj (mem_filter.mp h).2
    have hp : p ≠ u := Ne.symm (mem_erase.mp (mem_filter.mp hu).1).1
    have hd : 0 < d := (dist_pos.mpr hp).trans_eq (he u hu).1
    exact equilateral (by positivity : 0 < 2*d) hr hm
      (fun _ ha _ hb hn => (he _ ha).fork (he _ hb) hd hn)
  have hc : sz A ≤ sz (D ×ˢ linesF V) * (3*r) := card_le_real hg hf
  have hsz : sz (D ×ˢ linesF V) = sz D * sz (linesF V) := by
    simp only [sz,card_product,Nat.cast_mul]
  rw [hsz] at hc
  have hn : sz A + 1 = (Fintype.card V : ℝ) := by
    unfold A sz
    rw [← card_univ]
    exact_mod_cast card_erase_add_one (mem_univ p)
  linarith

/-- The scale r is the positive fourth root of k times the number of lines. -/
lemma scaled_bound {k : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (he : r^4 = k * sz (linesF V)) (hp : ∀ e ∈ D, 0 < e)
    (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) (hDk : sz D ≤ k) (p : V) :
    (Fintype.card V : ℝ) ≤ 180*k*r^3 := by
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  have hm := sz0 (linesF V)
  have hboth : sz D * sz (linesF V) ≤ r^4 :=
    (mul_le_mul_of_nonneg_right hDk hm).trans_eq he.symm
  rcases le_total k (sz (linesF V)) with h|h
  · have hsq : k ≤ r^2 := by
      have h' : k^2 ≤ (r^2)^2 := by
        calc
          k^2 = k*k := by ring
          _ ≤ k * sz (linesF V) := mul_le_mul_of_nonneg_left h hk0.le
          _ = _ := by rw [← he]; ring
      nlinarith
    have B : Budget V D r := ⟨hr,hD,hDk.trans hsq, by nlinarith, hboth⟩
    exact (bounded B hp).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hsq : sz (linesF V) ≤ r^2 := by
      have h' : sz (linesF V)^2 ≤ (r^2)^2 := by
        calc
          _ = sz (linesF V) * sz (linesF V) := by ring
          _ ≤ k * sz (linesF V) := mul_le_mul_of_nonneg_right h hm
          _ = _ := by rw [← he]; ring
      nlinarith
    have h1 : 1 ≤ k * r^3 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hr)
    have h2 := many_distances hr hsq hD p
    have h3 : sz D * sz (linesF V) * (3*r) ≤ k * r^2 * (3*r) := by
      gcongr
    linarith only [h1,h2,h3]

/-- Integer version. There is no restriction on the size of a line or the
relative sizes of the distances. -/
theorem polynomial (k : ℕ) (hk : 1 ≤ k) (V : Type u) [MetricSpace V] [Fintype V]
    (hn : 2 ≤ Fintype.card V) (hdist : (distances V).ncard ≤ k) :
    Fintype.card V ^ 4 ≤ 180^4 * k^7 * (lines V).ncard^3 := by
  have hfin : (distances V).Finite := by
    refine (Set.finite_range fun e : V × V => dist e.1 e.2).subset ?_
    rintro d ⟨a,b,_,rfl⟩
    exact ⟨(a,b),rfl⟩
  let D := hfin.toFinset
  have hD : ∀ a b : V, a ≠ b → dist a b ∈ D :=
    fun a b h => hfin.mem_toFinset.mpr ⟨a,b,h,rfl⟩
  have hp : ∀ e ∈ D, 0 < e := by
    intro e he
    obtain ⟨a,b,h,rfl⟩ := hfin.mem_toFinset.mp he
    exact dist_pos.mpr h
  have hDk : sz D ≤ k := by
    have h : D.card ≤ k := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hdist
    exact Nat.cast_le.mpr h
  obtain ⟨p,q,hpq⟩ := Fintype.one_lt_card_iff.mp hn
  have hm : 1 ≤ sz (linesF V) := by
    have h : 1 ≤ (linesF V).card := card_pos.mpr ⟨_,mem_linesF hpq⟩
    unfold sz
    exact_mod_cast h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let r := Real.sqrt (Real.sqrt (k * sz (linesF V)))
  have h1 : 1 ≤ k * sz (linesF V) := one_le_mul_of_one_le_of_one_le hk' hm
  have hr : 1 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow]
    apply Real.le_sqrt_of_sq_le
    rwa [one_pow]
  have he : r^4 = k * sz (linesF V) := by
    unfold r
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
  have h := scaled_bound hk' hr he hp hD hDk p
  have hreal : (Fintype.card V : ℝ)^4 ≤ 180^4 * (k:ℝ)^7 * sz (linesF V)^3 := by
    calc
      _ ≤ (180*(k:ℝ)*r^3)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 4
      _ = 180^4 * (k:ℝ)^4 * (r^4)^3 := by ring
      _ = _ := by rw [he]; ring
  unfold sz at hreal
  rw [card_linesF] at hreal
  exact_mod_cast hreal


private lemma cube_root {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (x^j)^(1/3:ℝ) = x^((j:ℝ)/3) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx]
  congr 1
  ring

/-- The sharp exponent, with an explicit constant for every k. -/
theorem main (k : ℕ) (hk : 1 ≤ k) (V : Type u) [MetricSpace V] [Fintype V]
    (hn : 2 ≤ Fintype.card V) (hdist : (distances V).ncard ≤ k) :
    (Fintype.card V : ℝ)^(4/3:ℝ) / (180^(4/3:ℝ) * (k:ℝ)^(7/3:ℝ)) ≤
      ((lines V).ncard : ℝ) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h : (Fintype.card V : ℝ)^4 ≤
      180^4 * (k:ℝ)^7 * ((lines V).ncard : ℝ)^3 := by
    exact_mod_cast polynomial k hk V hn hdist
  have h3 : (((lines V).ncard : ℝ)^3)^(1/3:ℝ) = (lines V).ncard := by
    rw [cube_root (by positivity)]
    norm_num
  have ht := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),h3,
    cube_root (by positivity),cube_root (by positivity),cube_root (by positivity)] at ht
  rw [div_le_iff₀ (by positivity),mul_comm]
  push_cast at ht
  exact ht

/-- Quantifiers of Conjecture 1.3, even with n₀ = 2. -/
theorem fixed_distances (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [MetricSpace V] [Fintype V],
      2 ≤ Fintype.card V → (distances V).ncard ≤ k →
      c * (Fintype.card V : ℝ)^(4/3:ℝ) ≤ ((lines V).ncard : ℝ) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (180^(4/3:ℝ) * (k:ℝ)^(7/3:ℝ)),by positivity,?_⟩
  intro V _ _ hn hdist
  rw [one_div,inv_mul_eq_div]
  exact main k hk V hn hdist

/-- An explicit size threshold. The conclusion is strict above it. -/
theorem threshold (k : ℕ) (hk : 1 ≤ k) (V : Type u) [MetricSpace V] [Fintype V]
    (hn : 180^4*k^7 ≤ Fintype.card V) (hdist : (distances V).ncard ≤ k) :
    Fintype.card V ≤ (lines V).ncard ∧
    (180^4*k^7 < Fintype.card V → Fintype.card V < (lines V).ncard) := by
  have h2 : 2 ≤ Fintype.card V := le_trans (by norm_num : 2 ≤ 180^4 * (1:ℕ)^7)
    (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)) hn)
  have hp := polynomial k hk V h2 hdist
  let n := Fintype.card V
  let m := (lines V).ncard
  let a := 180^4*k^7
  have h0 : 0 < n := by unfold n; omega
  have ha : 0 < a := by unfold a; positivity
  have he : n^4 = n * n^3 := by ring
  constructor
  · by_contra! hm
    have hlt : a*m^3 < n^4 := calc
      _ < a*n^3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm (by decide)) ha
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
      _ = _ := he.symm
    exact (not_lt_of_ge hp) hlt
  · intro h
    by_contra! hm
    have hlt : a*m^3 < n^4 := calc
      _ ≤ a*n^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
      _ < n*n^3 := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = _ := he.symm
    exact (not_lt_of_ge hp) hlt

end Sharp
