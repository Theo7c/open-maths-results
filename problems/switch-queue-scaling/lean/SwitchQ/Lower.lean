import SwitchQ.Rec

/-! # The lower bound -/

open Finset
open scoped ENNReal

namespace SwitchQ

variable {n : ℕ} {lam : E n → ℝ}

/-- Probability that all pairs of `S` receive a packet. -/
lemma arr_subset (h : IsRate lam) (S : Finset (E n)) :
    ∑ A, arr lam A * (if S ⊆ A then 1 else 0) = ∏ e ∈ S, ENNReal.ofReal (lam e) := by
  classical
  have h1 := Finset.prod_add (fun e => ENNReal.ofReal (lam e))
    (fun e => if e ∈ S then 0 else ENNReal.ofReal (1 - lam e)) (univ : Finset (E n))
  have h2 : ∀ A : Finset (E n), arr lam A * (if S ⊆ A then 1 else 0) =
      (∏ e ∈ A, ENNReal.ofReal (lam e)) * ∏ e ∈ univ \ A, if e ∈ S then 0 else ENNReal.ofReal (1 - lam e) := by
    intro A
    unfold arr
    rw [prod_ite]
    have e1 : ({x | x ∈ A} : Finset (E n)) = A := by ext; simp
    have e2 : ({x | x ∉ A} : Finset (E n)) = univ \ A := by ext; simp
    rw [e1, e2]
    split_ifs with hS
    · rw [mul_one]; congr 1
      refine prod_congr rfl fun e he => ?_
      rw [if_neg fun hh => (mem_sdiff.1 he).2 (hS hh)]
    · obtain ⟨e, he, hA⟩ := not_subset.1 hS
      rw [mul_zero]
      exact (mul_eq_zero_of_right _ (prod_eq_zero (i := e) (by simp [hA]) (by simp [he]))).symm
  simp_rw [h2]
  rw [← powerset_univ, ← h1, ← prod_subset (subset_univ S)]
  · exact prod_congr rfl fun e he => by simp [he]
  · intro e _ he
    rw [if_neg he, ← ENNReal.ofReal_add (h e).1 (by linarith [(h e).2])]; simp

/-- Arrivals at input `i`. -/
def ar (i : Fin n) (A : Finset (E n)) : ℕ := #{j | (i, j) ∈ A}

lemma ar_mean (h : IsRate lam) (i : Fin n) :
    ∑ A, arr lam A * (ar i A : ℝ≥0∞) = ∑ j, ENNReal.ofReal (lam (i, j)) := by
  have h1 : ∀ A : Finset (E n), (ar i A : ℝ≥0∞) = ∑ j, if ({(i, j)} : Finset (E n)) ⊆ A then 1 else 0 := by
    intro A; unfold ar; rw [card_filter]; push_cast; simp
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [arr_subset h]; simp

lemma ar_sq (h : IsRate lam) (i : Fin n) : ∑ A, arr lam A * ((ar i A * (ar i A - 1) : ℕ) : ℝ≥0∞) =
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, ENNReal.ofReal (lam (i, p.1)) * ENNReal.ofReal (lam (i, p.2)) := by
  classical
  have h1 : ∀ A : Finset (E n), ((ar i A * (ar i A - 1) : ℕ) : ℝ≥0∞) =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, if ({(i, p.1), (i, p.2)} : Finset (E n)) ⊆ A then 1 else 0 := by
    intro A
    have : ar i A * (ar i A - 1) = #{p ∈ (univ : Finset (Fin n)).offDiag | ({(i, p.1), (i, p.2)} : Finset (E n)) ⊆ A} := by
      have h2 := offDiag_card ({j | (i, j) ∈ A} : Finset (Fin n))
      unfold ar
      rw [Nat.mul_sub, mul_one, ← h2]
      congr 1
      ext p
      simp only [mem_offDiag, mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff]
      tauto
    rw [this, card_filter]; push_cast; rfl
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [arr_subset h, prod_pair]
  intro hh
  exact (mem_offDiag.1 hp).2.2 (by simpa using hh)

/-- A convex function with bounded slope. -/
def G2 (M w : ℕ) : ℕ := ∑ k ∈ range w, 2 * min k M

lemma G2_add (M N u a : ℕ) (ha : a ≤ N) :
    G2 M u + 2 * a * min u M + (if u + N ≤ M then a * (a - 1) else 0) ≤ G2 M (u + a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ih := ih (by omega)
    have h1 : G2 M (u + (a + 1)) = G2 M (u + a) + 2 * min (u + a) M := by
      unfold G2; rw [← add_assoc, sum_range_succ]
    rw [h1]
    split_ifs at ih ⊢ with h
    · have e1 : min (u + a) M = u + a := min_eq_left (by omega)
      have e2 : min u M = u := min_eq_left (by omega)
      rw [e2] at ih; rw [e1, e2]
      have e3 : (a + 1) * (a + 1 - 1) = a * (a - 1) + 2 * a := by
        cases a with
        | zero => rfl
        | succ a => simp only [Nat.add_sub_cancel]; ring
      rw [e3]; nlinarith
    · have : min u M ≤ min (u + a) M := by omega
      nlinarith

lemma G2_step (M N w d a : ℕ) (hd : d ≤ 1) (hdw : d ≤ w) (ha : a ≤ N) :
    G2 M w + 2 * a * min (w - 1) M + (if w + N ≤ M then a * (a - 1) else 0) ≤
      G2 M (w - d + a) + 2 * min (w - 1) M := by
  have h := G2_add M N (w - d) a ha
  have h2 : (if w + N ≤ M then a * (a - 1) else 0) ≤ if w - d + N ≤ M then a * (a - 1) else 0 := by
    split_ifs <;> first | omega | exact Nat.zero_le _
  interval_cases d
  · simp only [Nat.sub_zero] at h h2 ⊢
    have : 2 * a * min (w - 1) M ≤ 2 * a * min w M := Nat.mul_le_mul_left _ (by omega)
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h h2 ⊢
    have h3 : G2 M (u + 1) = G2 M u + 2 * min u M := by unfold G2; rw [sum_range_succ]
    omega

lemma G2_le (M w : ℕ) : G2 M w ≤ 2 * M * w := by
  unfold G2
  calc _ ≤ ∑ k ∈ range w, 2 * M := sum_le_sum fun k _ => by omega
    _ = _ := by simp; ring

/-- The queue at input `i`. -/
def rw' (i : Fin n) (x : St n) : ℕ := ∑ j, x (i, j)

lemma rw_next (i : Fin n) (x : St n) (M A : Finset (E n)) (hM : IsMatching M) :
    ∃ d ≤ 1, d ≤ rw' i x ∧ rw' i (next x M A) = rw' i x - d + ar i A := by
  classical
  let d := ∑ j, min (x (i, j)) (if (i, j) ∈ M then 1 else 0)
  have h1 : d ≤ 1 := by
    calc d ≤ ∑ j, (if (i, j) ∈ M then 1 else 0) := sum_le_sum fun j _ => min_le_right _ _
      _ = #{j | (i, j) ∈ M} := by rw [card_filter]
      _ ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        have := hM _ (mem_filter.1 ha).2 _ (mem_filter.1 hb).2 (Or.inl rfl)
        exact congrArg Prod.snd this
  have h2 : ∑ j, (x (i, j) - if (i, j) ∈ M then 1 else 0) + d = rw' i x := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by omega
  refine ⟨d, h1, by omega, ?_⟩
  have h3 : rw' i (next x M A) = ∑ j, (x (i, j) - if (i, j) ∈ M then 1 else 0) + ar i A := by
    unfold rw' next ar; rw [sum_add_distrib, card_filter]
  omega

lemma stationary_mean (π : Policy n) {ν : St n → ℝ≥0∞} (hν : Stationary lam π ν) (g : St n → ℝ≥0∞) :
    ∑' x, ν x * ex lam x (π.1 x) g = ∑' x, ν x * g x := by
  simp_rw [← tsum_trans, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← hν.2 y, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun x => by ring

/-- Lower bound for the queue at one input. -/
theorem row_lower (h : IsRate lam) (π : Policy n) {ν : St n → ℝ≥0∞} (hν : Stationary lam π ν) (i : Fin n)
    {ρ κ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ)
    (h1 : ∑ j, ENNReal.ofReal (lam (i, j)) = ENNReal.ofReal ρ)
    (h2 : ENNReal.ofReal κ ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      ENNReal.ofReal (lam (i, p.1)) * ENNReal.ofReal (lam (i, p.2))) :
    ENNReal.ofReal (κ / (2 * (1 - ρ))) ≤ ∑' x, ν x * (rw' i x : ℝ≥0∞) := by
  classical
  by_cases hfin : ∑' x, ν x * (rw' i x : ℝ≥0∞) = ∞
  · rw [hfin]; exact le_top
  have key : ∀ F : Finset (St n), ENNReal.ofReal κ * ∑ x ∈ F, ν x ≤
      ENNReal.ofReal (2 * (1 - ρ)) * ∑' x, ν x * (rw' i x : ℝ≥0∞) := by
    intro F
    set M := F.sup (rw' i) + n with hM
    let s : St n → ℕ := fun x => min (rw' i x - 1) M
    let g : St n → ℝ≥0∞ := fun x => (G2 M (rw' i x) : ℝ≥0∞)
    let I : St n → ℝ≥0∞ := fun x => if rw' i x + n ≤ M then 1 else 0
    have hx : ∀ x, g x + ENNReal.ofReal ρ * (2 * s x) + ENNReal.ofReal κ * I x ≤
        ex lam x (π.1 x) g + 2 * s x := by
      intro x
      have h3 : ∀ A, arr lam A * g x + arr lam A * (ar i A : ℝ≥0∞) * (2 * s x) +
          arr lam A * ((ar i A * (ar i A - 1) : ℕ) : ℝ≥0∞) * I x ≤
          arr lam A * g (next x (π.1 x) A) + arr lam A * (2 * s x) := by
        intro A
        obtain ⟨d, d1, d2, d3⟩ := rw_next i x (π.1 x) A (π.2 x)
        have h4 := G2_step M n (rw' i x) d (ar i A) d1 d2 ((card_filter_le _ _).trans (by simp))
        rw [← d3] at h4
        have h5 : (g x + (ar i A : ℝ≥0∞) * (2 * s x) + ((ar i A * (ar i A - 1) : ℕ) : ℝ≥0∞) * I x) ≤
            g (next x (π.1 x) A) + 2 * s x := by
          have e1 : ((ar i A * (ar i A - 1) : ℕ) : ℝ≥0∞) * I x =
              ((if rw' i x + n ≤ M then ar i A * (ar i A - 1) else 0 : ℕ) : ℝ≥0∞) := by
            simp only [I]; split_ifs <;> simp
          rw [e1]
          simp only [g, s]
          have h6 : G2 M (rw' i x) + ar i A * (2 * min (rw' i x - 1) M) +
              (if rw' i x + n ≤ M then ar i A * (ar i A - 1) else 0) ≤
              G2 M (rw' i (next x (π.1 x) A)) + 2 * min (rw' i x - 1) M := by
            have e2 : ar i A * (2 * min (rw' i x - 1) M) = 2 * ar i A * min (rw' i x - 1) M := by ring
            rw [e2]; exact h4
          exact_mod_cast h6
        calc _ = arr lam A * (g x + (ar i A : ℝ≥0∞) * (2 * s x) + ((ar i A * (ar i A - 1) : ℕ) : ℝ≥0∞) * I x) := by ring
          _ ≤ arr lam A * (g (next x (π.1 x) A) + 2 * s x) := by gcongr
          _ = _ := by ring
      have h4 := sum_le_sum fun A (_ : A ∈ (univ : Finset (Finset (E n)))) => h3 A
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul,
        arr_sum h, one_mul, one_mul, ar_mean h, ar_sq h, h1] at h4
      refine le_trans ?_ h4
      gcongr
    have h3 : ∑' x, ν x * (g x + ENNReal.ofReal ρ * (2 * s x) + ENNReal.ofReal κ * I x) ≤
        ∑' x, ν x * (ex lam x (π.1 x) g + 2 * s x) := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (hx x) _
    set σ := ∑' x, ν x * (2 * (s x : ℝ≥0∞)) with hσ
    set p := ∑' x, ν x * I x with hp
    set γ := ∑' x, ν x * g x with hγ
    have e1 : ∑' x, ν x * (g x + ENNReal.ofReal ρ * (2 * s x) + ENNReal.ofReal κ * I x) =
        γ + (ENNReal.ofReal ρ * σ + ENNReal.ofReal κ * p) := by
      rw [hσ, hp, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      exact tsum_congr fun x => by ring
    have e2 : ∑' x, ν x * (ex lam x (π.1 x) g + 2 * s x) = γ + σ := by
      simp_rw [mul_add]; rw [ENNReal.tsum_add, stationary_mean π hν g]
    have hγf : γ ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * M)) hfin) ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun x => ?_
      calc ν x * g x ≤ ν x * ((2 * M : ℕ) * (rw' i x : ℝ≥0∞)) := by
            gcongr; simp only [g]; exact_mod_cast G2_le M (rw' i x)
        _ = _ := by ring
    rw [e1, e2] at h3
    have h4 := (ENNReal.add_le_add_iff_left hγf).1 h3
    have hσ1 : σ ≤ 2 * ∑' x, ν x * (rw' i x : ℝ≥0∞) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun x => ?_
      calc ν x * (2 * (s x : ℝ≥0∞)) ≤ ν x * (2 * (rw' i x : ℝ≥0∞)) := by
            gcongr; simp only [s]; omega
        _ = _ := by ring
    have hσf : σ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hfin) hσ1
    have h5 : ENNReal.ofReal κ * p ≤ ENNReal.ofReal (1 - ρ) * σ := by
      have e3 : σ = ENNReal.ofReal ρ * σ + ENNReal.ofReal (1 - ρ) * σ := by
        rw [← add_mul, ← ENNReal.ofReal_add hρ0 (by linarith)]; simp
      rw [e3] at h4
      nth_rw 1 [← e3] at h4
      exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσf)).1 h4
    have h6 : ∑ x ∈ F, ν x ≤ p := by
      refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) (ENNReal.sum_le_tsum F)
      have : rw' i x + n ≤ M := by rw [hM]; exact Nat.add_le_add_right (le_sup hx) n
      simp [I, this]
    calc _ ≤ ENNReal.ofReal κ * p := by gcongr
      _ ≤ _ := h5
      _ ≤ ENNReal.ofReal (1 - ρ) * (2 * ∑' x, ν x * (rw' i x : ℝ≥0∞)) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; simp; ring
  have h3 : ENNReal.ofReal κ ≤ ENNReal.ofReal (2 * (1 - ρ)) * ∑' x, ν x * (rw' i x : ℝ≥0∞) := by
    have h4 : ENNReal.ofReal κ = ENNReal.ofReal κ * ∑' x, ν x := by rw [hν.1, mul_one]
    rw [h4, ENNReal.tsum_eq_iSup_sum, ENNReal.mul_iSup]
    exact iSup_le key
  rw [ENNReal.ofReal_div_of_pos (by linarith)]
  exact ENNReal.div_le_of_le_mul' h3

/-- Uniform traffic. -/
noncomputable def unif (n : ℕ) (ρ : ℝ) : E n → ℝ := fun _ => ρ / n

lemma unif_rate {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : IsRate (unif n ρ) := fun _ => by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by unfold unif; positivity, by unfold unif; rw [div_le_one (by linarith)]; linarith⟩

lemma unif_load {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) : load (unif n ρ) = ρ := by
  have h : (n:ℝ) ≠ 0 := by positivity
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold load unif
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, max_self, ciSup_const]
  field_simp

/-- The lower bound of the note: uniform traffic of load `ρ` needs mean queue at least `n / (16 (1-ρ))`. -/
theorem lower_bound {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (h0 : 1 / 2 ≤ ρ) (h1 : ρ < 1) :
    ENNReal.ofReal (n / (16 * (1 - ρ))) ≤ Qstar (unif n ρ) := by
  have hr := unif_rate (by omega : 1 ≤ n) (by linarith : 0 ≤ ρ) h1.le
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine le_iInf₂ fun π _ => le_iInf₂ fun ν hν => ?_
  have h2 : ∀ i : Fin n, ENNReal.ofReal ((1 / 8) / (2 * (1 - ρ))) ≤ ∑' x, ν x * (rw' i x : ℝ≥0∞) := by
    intro i
    refine row_lower hr π hν i (by linarith) h1 (by norm_num) ?_ ?_
    · rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (hr _).1]
      congr 1; simp [unif]; field_simp
    · simp only [unif, sum_const, offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_sub (Nat.le_mul_self n)]
      push_cast
      have h3 : ((n:ℝ) * n - n) * (ρ / n * (ρ / n)) = ρ ^ 2 * (1 - 1 / n) := by field_simp
      rw [h3]
      have h4 : 1 / (n:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
      nlinarith
  have h3 : meanQ ν = ∑ i : Fin n, ∑' x, ν x * (rw' i x : ℝ≥0∞) := by
    unfold meanQ
    rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
    refine tsum_congr fun x => ?_
    rw [← mul_sum]; congr 1
    unfold tot rw'
    rw [Fintype.sum_prod_type]; push_cast; rfl
  rw [h3]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h2 i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have : 1 - ρ ≠ 0 := by linarith
  field_simp; norm_num

end SwitchQ
