import SwitchQ.HierE
import SwitchQ.Clean
import SwitchQ.MDP

/-! # The schedule, slot by slot -/

open Finset
open scoped Classical

namespace SwitchQ

variable {n : ℕ}

/-- A fixed decomposition into matchings. -/
noncomputable def kM (U : E n → ℕ) (D : ℕ) : ℕ → Finset (E n) := fun d =>
  if h : (∀ v, deg U v ≤ D) ∧ d < D then (konig_matrix U D h.1).choose ⟨d, h.2⟩ else ∅

lemma kM_match (U : E n → ℕ) (D d : ℕ) : IsMatching (kM U D d) := by
  unfold kM; split_ifs with h
  · exact (konig_matrix U D h.1).choose_spec.1 _
  · intro e he; simp at he

lemma kM_count (U : E n → ℕ) (D : ℕ) (h : ∀ v, deg U v ≤ D) (e : E n) :
    ∑ d ∈ range D, (if e ∈ kM U D d then 1 else 0) = U e := by
  rw [← (konig_matrix U D h).choose_spec.2 e, card_filter, ← Fin.sum_univ_eq_sum_range
    (fun d => if e ∈ kM U D d then 1 else 0)]
  refine sum_congr rfl fun d _ => ?_
  unfold kM; rw [dif_pos ⟨h, d.2⟩]

/-- Slots used by the `i`-th clean-up queue among the first `r` slots of a base block. -/
def srv (D S i r : ℕ) : ℕ := min S (r - (D + i * S))

lemma srv_step {D S r : ℕ} (hS : 0 < S) (hr : D ≤ r) :
    srv D S ((r - D) / S) r = (r - D) % S ∧ srv D S ((r - D) / S) (r + 1) = (r - D) % S + 1 ∧
      ∀ i ≠ (r - D) / S, srv D S i (r + 1) = srv D S i r := by
  have h1 := Nat.div_add_mod (r - D) S
  have h2 := Nat.mod_lt (r - D) hS
  have h3 : S * ((r - D) / S) = (r - D) / S * S := Nat.mul_comm _ _
  refine ⟨by unfold srv; omega, by unfold srv; omega, fun i hi => ?_⟩
  unfold srv
  rcases lt_or_gt_of_ne hi with h | h
  · have : (i + 1) * S ≤ (r - D) / S * S := Nat.mul_le_mul_right _ h
    have e : (i + 1) * S = i * S + S := by ring
    omega
  · have : ((r - D) / S + 1) * S ≤ i * S := Nat.mul_le_mul_right _ h
    have e : ((r - D) / S + 1) * S = (r - D) / S * S + S := by ring
    omega

lemma srv_early {D S r i : ℕ} (hr : r < D) : srv D S i (r + 1) = 0 ∧ srv D S i r = 0 := by
  unfold srv; omega

lemma cnt_succ {ι Y : Type} (A : ι → Set Y) (r : ℕ) (ω : ℕ → ι → Y) (e : ι) :
    cnt A (r + 1) ω e = cnt A r ω e + if ω r e ∈ A e then 1 else 0 := by
  unfold cnt; rw [card_filter, card_filter, sum_range_succ]

namespace Src
variable {q : Par n} {lam : E n → ℝ} (c : Src q lam)

/-- Slots for selected packets. -/
noncomputable def Ds (q : Par n) : ℕ := ⌊q.ρ * q.b0⌋₊ + 1
/-- Slots for each clean-up queue. -/
noncomputable def S0 (q : Par n) : ℕ := ⌊q.ε * q.b0 / (2 * q.K)⌋₊

lemma S0_ge : q.ε * q.b0 / (4 * q.K) ≤ S0 q := by
  have h1 := q.K1'
  have h2 := q.b0_ge
  have h3 : 1 ≤ q.ε * q.b0 / (2 * q.K) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h4 := Nat.lt_floor_add_one (q.ε * q.b0 / (2 * q.K))
  have h5 : (1:ℝ) ≤ (⌊q.ε * q.b0 / (2 * q.K)⌋₊ : ℕ) := by
    exact_mod_cast (Nat.one_le_floor_iff _).2 h3
  have h6 : q.ε * q.b0 / (4 * q.K) = q.ε * q.b0 / (2 * q.K) / 2 := by field_simp; ring
  unfold S0 at *; rw [h6]; linarith

lemma S0_pos : 0 < S0 q := by
  have h1 := S0_ge (q := q)
  have h2 := q.K1'
  have : 0 < q.ε * q.b0 / (4 * q.K) :=
    div_pos (mul_pos q.ε0 (by have := q.b0_two; linarith)) (by linarith)
  exact_mod_cast this.trans_le h1

lemma S0_le : (S0 q : ℝ) ≤ q.ε * q.b0 / (2 * q.K) :=
  Nat.floor_le (div_nonneg (mul_nonneg q.ε0.le (Nat.cast_nonneg _)) (by positivity))

lemma slots : Ds q + q.K * S0 q ≤ q.b0 := by
  have h1 := q.K1'
  have h2 := q.b0_ge
  have h3 := S0_le (q := q)
  have h4 : (⌊q.ρ * q.b0⌋₊ : ℝ) ≤ q.ρ * q.b0 := Nat.floor_le (mul_nonneg q.ρ0.le (Nat.cast_nonneg _))
  have h5 : (q.K : ℝ) * S0 q ≤ q.ε * q.b0 / 2 := by
    rw [le_div_iff₀ (by linarith)] at h3; linarith
  have h6 : q.ε * q.b0 = q.b0 - q.ρ * q.b0 := by unfold Par.ε; ring
  have : ((Ds q + q.K * S0 q : ℕ) : ℝ) ≤ q.b0 := by
    unfold Ds; push_cast; linarith
  exact_mod_cast this

/-- The level at which a pair leaves the hierarchy. -/
noncomputable def je (q : Par n) (e : E n) : ℕ := max (q.jv (lf e)) (q.jv (rt e))
lemma je_le (e : E n) : je q e ≤ q.m := max_le (q.jv_le _) (q.jv_le _)
lemma m_lt_je (e : E n) : q.m < je q e + q.K :=
  (q.m_lt (lf e)).trans_le (Nat.add_le_add_right (le_max_left _ _) _)

/-- Newly selected packets, without ghosts. -/
noncomputable def nw (ω : c.Om) (j k : ℕ) (e : E n) : ℕ :=
  if j ≤ je q e then c.sgm j (sh (k * q.b j) ω) e else 0

/-- What is sent in base block `τ`. -/
noncomputable def U0 (τ : ℕ) (ω : c.Om) : E n → ℕ := UU q.m (c.nw ω) q.m τ
/-- What is held for later base blocks. -/
noncomputable def W0 (τ : ℕ) (ω : c.Om) : E n → ℕ := WW q.m (c.nw ω) q.m τ

/-- Packets given up at the end of a block of level `m - i`. -/
noncomputable def batch (i : ℕ) (ω : c.Om) (e : E n) : ℕ :=
  if je q e + i = q.m then c.R (q.m - i) ω e else 0

/-- The clean-up queues. -/
noncomputable def CQ (i τ : ℕ) (ω : c.Om) : E n → ℕ := Cq q.b0 (S0 q) (q.m - i) (c.batch i) τ ω

/-- Unselected packets still in the hierarchy. -/
noncomputable def hier (τ : ℕ) (ω : c.Om) (e : E n) : ℕ :=
  Hr (fun i k => c.R i (sh (k * q.b i) ω) e) (je q e) τ

/-- The whole content at the start of base block `τ`. -/
noncomputable def X (τ : ℕ) (ω : c.Om) (e : E n) : ℕ :=
  c.hier τ ω e + (c.W0 τ ω e + c.U0 τ ω e) + ∑ i ∈ range q.K, c.CQ i τ ω e

lemma F0 (v) : c.F 0 v = 0 := by unfold F; rw [deg_eq]; exact sum_eq_zero fun e _ => c.Mh0 e

lemma nw_deg (ω : c.Om) (j k : ℕ) (v) : deg (c.nw ω j k) v ≤ c.f j v :=
  (deg_mono_nat (fun e => by unfold nw; split_ifs; exacts [le_rfl, Nat.zero_le _]) v).trans
    (c.sgm_deg j _ v)

lemma U0_deg (τ : ℕ) (ω : c.Om) (v) : deg (c.U0 τ ω) v ≤ Ds q := by
  have h := UU_deg q.m (c.nw ω) c.F c.f (fun v => ⟨c.F0 v, rfl⟩) (fun j hj v => c.F_succ hj v)
    (fun j _ k v => c.nw_deg ω j k v) q.m le_rfl τ v
  rw [Nat.sub_self, c.F0] at h
  have h1 := c.F_le le_rfl v
  have h2 : (c.F q.m v : ℝ) / 2 ^ q.m ≤ q.ρ * q.b0 := by
    rw [div_le_iff₀ (by positivity)]
    unfold Par.b at h1; push_cast at h1; linarith
  have h3 : (c.f 0 v : ℝ) = 0 := by simp [f]
  rw [h3] at h
  unfold Ds
  rcases Nat.eq_zero_or_pos (deg (c.U0 τ ω) v) with h0 | h0
  · omega
  · have h4 : ((deg (c.U0 τ ω) v - 1 : ℕ) : ℝ) ≤ q.ρ * q.b0 := by
      rw [Nat.cast_sub h0]
      have : ((deg (c.U0 τ ω) v : ℕ) : ℝ) + (0:ℕ) ≤ _ := h
      push_cast at this ⊢; linarith
    have := Nat.le_floor h4
    omega

lemma b_mul (k j : ℕ) : k * q.b j = k * (2 ^ j * q.b0) := rfl

/-- Conservation over a base block. -/
lemma X_step (τ : ℕ) (ω : c.Om) (e : E n) :
    c.X (τ + 1) ω e + c.U0 τ ω e + ∑ i ∈ range q.K, c.CQ i τ ω e =
      c.X τ ω e + c.Ar 0 (sh (τ * q.b0) ω) e + ∑ i ∈ range q.K, nx^[S0 q] (c.CQ i τ ω) e := by
  have hJ := je_le (q := q) e
  have h1 := Hr_step (fun i k => c.R i (sh (k * q.b i) ω) e) (fun j k => c.sgm j (sh (k * q.b j) ω) e)
    (fun k => c.Ar 0 (sh (k * q.b0) ω) e) (fun k => by simp only [R_zero, q.b_zero]) (fun k => rfl) (je q e)
    (fun i hi k => by
      have h := c.R_step (by omega : i < q.m) (sh (k * q.b (i+1)) ω) e
      rw [sh_sh] at h
      have e1 : k * q.b (i+1) = 2 * k * q.b i := by rw [q.b_succ]; ring
      have e2 : k * q.b (i+1) + q.b i = (2 * k + 1) * q.b i := by rw [q.b_succ]; ring
      rw [e2, e1] at h
      rw [e1]; exact h) τ
  have h2 := WW_step q.m (c.nw ω) q.m le_rfl τ e
  simp only [Nat.sub_self, pow_zero, Nat.div_one, one_dvd, if_true] at h2
  have h3 : ∑ j ∈ Icc 0 q.m, (if 2 ^ j ∣ τ + 1 then c.nw ω j (τ / 2 ^ j) e else 0) =
      ∑ j ∈ range (je q e + 1), if 2 ^ j ∣ τ + 1 then c.sgm j (sh (τ / 2 ^ j * q.b j) ω) e else 0 := by
    symm
    rw [← sum_subset (s₁ := range (je q e + 1)) (s₂ := Icc 0 q.m)]
    · refine sum_congr rfl fun j hj => ?_
      have : j ≤ je q e := by have := mem_range.1 hj; omega
      unfold nw; rw [if_pos this]
    · intro j hj; have := mem_range.1 hj; exact mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
    · intro j _ hj
      have : ¬ j ≤ je q e := by rw [mem_range] at hj; omega
      unfold nw; rw [if_neg this]; simp
  rw [h3] at h2
  have h4 : ∑ i ∈ range q.K, c.CQ i (τ + 1) ω e = ∑ i ∈ range q.K, nx^[S0 q] (c.CQ i τ ω) e +
      if 2 ^ je q e ∣ τ + 1 then c.R (je q e) (sh (τ / 2 ^ je q e * q.b (je q e)) ω) e else 0 := by
    have h5 : ∀ i, c.CQ i (τ + 1) ω e = nx^[S0 q] (c.CQ i τ ω) e +
        if 2 ^ (q.m - i) ∣ τ + 1 then c.batch i (sh (τ / 2 ^ (q.m - i) * (2 ^ (q.m - i) * q.b0)) ω) e else 0 :=
      fun i => rfl
    simp_rw [h5]
    rw [sum_add_distrib]
    congr 1
    have h6 := m_lt_je (q := q) e
    rw [sum_eq_single (q.m - je q e)]
    · have e1 : q.m - (q.m - je q e) = je q e := by omega
      rw [e1]
      unfold batch
      refine if_congr Iff.rfl ?_ rfl
      exact (if_pos (by omega)).trans
        (congrArg (fun j => c.R j (sh (τ / 2 ^ je q e * (2 ^ je q e * q.b0)) ω) e) e1)
    · intro i _ hi
      unfold batch
      have hb : ¬ (je q e + i = q.m) := by omega
      simp [hb]
    · intro hh; exact absurd (mem_range.2 (by omega)) hh
  have h7 : c.hier (τ + 1) ω e = Hr (fun i k => c.R i (sh (k * q.b i) ω) e) (je q e) (τ + 1) := rfl
  have h8 : c.hier τ ω e = Hr (fun i k => c.R i (sh (k * q.b i) ω) e) (je q e) τ := rfl
  unfold X
  rw [h4, h7, h8]
  change WW q.m (c.nw ω) q.m (τ + 1) e + c.U0 (τ + 1) ω e = c.W0 τ ω e + _ at h2
  have h9 : WW q.m (c.nw ω) q.m (τ + 1) e = c.W0 (τ + 1) ω e := rfl
  rw [h9] at h2
  omega

/-- What is served in slot `r` of base block `τ`. -/
noncomputable def mat (τ r : ℕ) (ω : c.Om) : Finset (E n) :=
  if r < Ds q then kM (c.U0 τ ω) (Ds q) r
  else if (r - Ds q) / S0 q < q.K then mm (nx^[(r - Ds q) % S0 q] (c.CQ ((r - Ds q) / S0 q) τ ω)) else ∅

lemma mat_match (τ r : ℕ) (ω : c.Om) : IsMatching (c.mat τ r ω) := by
  unfold mat; split_ifs
  · exact kM_match _ _ _
  · exact mm_match _
  · intro e he; simp at he

/-- The content after `r` slots of base block `τ`. -/
noncomputable def Yb (τ r : ℕ) (ω : c.Om) (e : E n) : ℕ :=
  c.hier τ ω e + c.W0 τ ω e + ∑ d ∈ Ico r (Ds q), (if e ∈ kM (c.U0 τ ω) (Ds q) d then 1 else 0) +
    ∑ i ∈ range q.K, nx^[srv (Ds q) (S0 q) i r] (c.CQ i τ ω) e + cnt (sT q) r (sh (τ * q.b0) ω) e

lemma Yb_step (τ r : ℕ) (ω : c.Om) (e : E n) :
    c.Yb τ (r + 1) ω e + (if e ∈ c.mat τ r ω then 1 else 0) =
      c.Yb τ r ω e + if ω (τ * q.b0 + r) e ∈ sT q e then 1 else 0 := by
  unfold Yb
  rw [cnt_succ]
  have e1 : sh (τ * q.b0) ω r e = ω (τ * q.b0 + r) e := rfl
  rw [e1]
  by_cases hr : r < Ds q
  · rw [Finset.sum_eq_sum_Ico_succ_bot hr]
    have h1 : c.mat τ r ω = kM (c.U0 τ ω) (Ds q) r := if_pos hr
    have h2 : ∑ i ∈ range q.K, nx^[srv (Ds q) (S0 q) i (r + 1)] (c.CQ i τ ω) e =
        ∑ i ∈ range q.K, nx^[srv (Ds q) (S0 q) i r] (c.CQ i τ ω) e :=
      sum_congr rfl fun i _ => by rw [(srv_early hr).1, (srv_early hr).2]
    rw [h1, h2]; omega
  · have h0 : ∀ r', Ds q ≤ r' → Ico r' (Ds q) = ∅ := fun r' h => Ico_eq_empty (by omega)
    rw [h0 r (by omega), h0 (r+1) (by omega)]
    obtain ⟨s1, s2, s3⟩ := srv_step (S0_pos (q := q)) (by omega : Ds q ≤ r)
    set i0 := (r - Ds q) / S0 q with hi0
    have h1 : c.mat τ r ω = if i0 < q.K then mm (nx^[(r - Ds q) % S0 q] (c.CQ i0 τ ω)) else ∅ := if_neg hr
    have h2 : ∑ i ∈ range q.K, nx^[srv (Ds q) (S0 q) i (r + 1)] (c.CQ i τ ω) e +
        (if e ∈ c.mat τ r ω then 1 else 0) =
        ∑ i ∈ range q.K, nx^[srv (Ds q) (S0 q) i r] (c.CQ i τ ω) e := by
      rw [h1]
      by_cases hK : i0 < q.K
      · rw [if_pos hK, ← add_sum_erase _ _ (mem_range.2 hK), ← add_sum_erase _ _ (mem_range.2 hK), s1, s2,
          Function.iterate_succ_apply']
        have h3 := nx_add (nx^[(r - Ds q) % S0 q] (c.CQ i0 τ ω)) e
        have h4 : ∑ i ∈ (range q.K).erase i0, nx^[srv (Ds q) (S0 q) i (r + 1)] (c.CQ i τ ω) e =
            ∑ i ∈ (range q.K).erase i0, nx^[srv (Ds q) (S0 q) i r] (c.CQ i τ ω) e :=
          sum_congr rfl fun i hi => by rw [s3 i (mem_erase.1 hi).1]
        rw [h4]; omega
      · rw [if_neg hK]
        simp only [notMem_empty, if_false, add_zero]
        refine sum_congr rfl fun i hi => ?_
        rw [s3 i (by have := mem_range.1 hi; omega)]
    simp only [sum_empty]
    omega

/-- Only waiting packets are served. -/
lemma mat_le (τ r : ℕ) (ω : c.Om) (e : E n) : (if e ∈ c.mat τ r ω then 1 else 0) ≤ c.Yb τ r ω e := by
  by_cases he : e ∈ c.mat τ r ω
  · rw [if_pos he]
    by_cases hr : r < Ds q
    · have h1 : c.mat τ r ω = kM (c.U0 τ ω) (Ds q) r := if_pos hr
      rw [h1] at he
      have h2 := single_le_sum (f := fun d => if e ∈ kM (c.U0 τ ω) (Ds q) d then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_Ico.2 ⟨le_refl r, hr⟩)
      simp only [if_pos he] at h2
      unfold Yb; omega
    · obtain ⟨s1, -, -⟩ := srv_step (S0_pos (q := q)) (by omega : Ds q ≤ r)
      have h1 : c.mat τ r ω = if (r - Ds q) / S0 q < q.K then
          mm (nx^[(r - Ds q) % S0 q] (c.CQ ((r - Ds q) / S0 q) τ ω)) else ∅ := if_neg hr
      by_cases hK : (r - Ds q) / S0 q < q.K
      · rw [h1, if_pos hK] at he
        have h3 := mm_pos _ e he
        have h2 := single_le_sum (f := fun i => nx^[srv (Ds q) (S0 q) i r] (c.CQ i τ ω) e)
          (fun _ _ => Nat.zero_le _) (mem_range.2 hK)
        simp only [s1] at h2
        unfold Yb; omega
      · rw [h1, if_neg hK] at he; simp at he
  · rw [if_neg he]; exact Nat.zero_le _

lemma Yb_zero (τ : ℕ) (ω : c.Om) (e : E n) : c.Yb τ 0 ω e = c.X τ ω e := by
  unfold Yb X
  rw [← range_eq_Ico, kM_count _ _ (c.U0_deg τ ω)]
  have h1 : ∀ i, srv (Ds q) (S0 q) i 0 = 0 := fun i => by unfold srv; omega
  simp only [h1, Function.iterate_zero, id]
  simp [cnt]; omega

lemma Yb_end (τ : ℕ) (ω : c.Om) (e : E n) : c.Yb τ q.b0 ω e = c.X (τ + 1) ω e := by
  have h := c.X_step τ ω e
  have hs := slots (q := q)
  unfold Yb
  have h0 : Ico q.b0 (Ds q) = ∅ := Ico_eq_empty (by omega)
  rw [h0, sum_empty]
  have h1 : ∑ i ∈ range q.K, nx^[srv (Ds q) (S0 q) i q.b0] (c.CQ i τ ω) e =
      ∑ i ∈ range q.K, nx^[S0 q] (c.CQ i τ ω) e := by
    refine sum_congr rfl fun i hi => ?_
    have h2 : (i + 1) * S0 q ≤ q.K * S0 q := Nat.mul_le_mul_right _ (mem_range.1 hi)
    have e1 : (i + 1) * S0 q = i * S0 q + S0 q := by ring
    have : srv (Ds q) (S0 q) i q.b0 = S0 q := by unfold srv; omega
    rw [this]
  have h3 : c.Ar 0 (sh (τ * q.b0) ω) e = cnt (sT q) q.b0 (sh (τ * q.b0) ω) e := by unfold Ar; rw [q.b_zero]
  rw [h1, ← h3]
  have h4 : c.X τ ω e = c.hier τ ω e + (c.W0 τ ω e + c.U0 τ ω e) + ∑ i ∈ range q.K, c.CQ i τ ω e := rfl
  omega

/-! ## The real queue -/

/-- The causal schedule. -/
noncomputable def Mt (t : ℕ) (ω : c.Om) : Finset (E n) := c.mat (t / q.b0) (t % q.b0) ω

/-- The virtual content before slot `t`. -/
noncomputable def Yt (t : ℕ) (ω : c.Om) : E n → ℕ := c.Yb (t / q.b0) (t % q.b0) ω

/-- Real arrivals in slot `t`. -/
noncomputable def At' (t : ℕ) (ω : c.Om) : Finset (E n) := {e | ω t e ∈ Rl (q.m + 1)}

/-- The real queue under the schedule. -/
noncomputable def Qr : ℕ → c.Om → St n
  | 0, _ => 0
  | t + 1, ω => next (Qr t ω) (fixM (Qr t ω) (c.Mt t ω)) (c.At' t ω)

lemma b0_pos : 0 < q.b0 := by have := q.b0_two; by_contra h; have h0 : q.b0 = 0 := by omega
                              rw [h0] at this; norm_num at this

lemma Yt_step (t : ℕ) (ω : c.Om) (e : E n) :
    c.Yt (t + 1) ω e + (if e ∈ c.Mt t ω then 1 else 0) =
      c.Yt t ω e + if ω t e ∈ sT q e then 1 else 0 := by
  have hb := b0_pos (q := q)
  have h := c.Yb_step (t / q.b0) (t % q.b0) ω e
  have e1 : t / q.b0 * q.b0 + t % q.b0 = t := Nat.div_add_mod' t q.b0
  rw [e1] at h
  have e2 : c.Yt (t + 1) ω e = c.Yb (t / q.b0) (t % q.b0 + 1) ω e := by
    unfold Yt
    have h1 := Nat.mod_lt t hb
    by_cases h2 : t % q.b0 + 1 = q.b0
    · have h3 : t + 1 = (t / q.b0 + 1) * q.b0 := by rw [add_mul]; omega
      rw [h3, Nat.mul_div_cancel _ hb, Nat.mul_mod_left, Yb_zero, h2, Yb_end]
    · have h3 : t + 1 = (t % q.b0 + 1) + q.b0 * (t / q.b0) := by rw [Nat.mul_comm]; omega
      have h4 : t % q.b0 + 1 < q.b0 := by omega
      rw [h3, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h4,
        Nat.mod_eq_of_lt h4, zero_add]
  rw [e2]; exact h

/-- The real queue is below the virtual content. -/
lemma Qr_le (t : ℕ) (ω : c.Om) (e : E n) : c.Qr t ω e ≤ c.Yt t ω e := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have h1 := c.Yt_step t ω e
    have h2 := fixM_le (c.Qr t ω) (c.Mt t ω) e
    have h5 : (if e ∈ c.Mt t ω then 1 else 0) ≤ c.Yt t ω e := c.mat_le _ _ ω e
    have h3 : (if e ∈ c.At' t ω then 1 else 0) ≤ if ω t e ∈ sT q e then 1 else 0 := by
      by_cases h : e ∈ c.At' t ω
      · have : ω t e ∈ sT q e := (mem_filter.1 h).2.2
        rw [if_pos this]; split_ifs <;> omega
      · rw [if_neg h]; exact Nat.zero_le _
    have h4 : c.Qr (t + 1) ω e = (c.Qr t ω e - if e ∈ fixM (c.Qr t ω) (c.Mt t ω) then 1 else 0) +
        if e ∈ c.At' t ω then 1 else 0 := rfl
    rw [h4]; omega

/-- A crude bound inside a base block. -/
lemma Yb_le (τ r : ℕ) (hr : r ≤ q.b0) (ω : c.Om) (e : E n) :
    c.Yb τ r ω e ≤ c.X τ ω e + c.Ar 0 (sh (τ * q.b0) ω) e := by
  have key : ∀ r, c.Yb τ r ω e ≤ c.X τ ω e + cnt (sT q) r (sh (τ * q.b0) ω) e := by
    intro r
    induction r with
    | zero => rw [Yb_zero]; omega
    | succ r ih =>
      have := c.Yb_step τ r ω e
      rw [cnt_succ]
      have e1 : sh (τ * q.b0) ω r e = ω (τ * q.b0 + r) e := rfl
      rw [e1]; omega
  refine (key r).trans (Nat.add_le_add_left ?_ _)
  unfold Ar cnt
  rw [q.b_zero]
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 hr))

/-! ## Nothing looks ahead -/

lemma nw_loc (j k : ℕ) : Loc ((k + 1) * q.b j) fun ω => c.nw ω j k := by
  intro ω ω' hh
  have h : c.sgm j (sh (k * q.b j) ω) = c.sgm j (sh (k * q.b j) ω') :=
    (c.sgm_loc j).shift (k * q.b j) ω ω' fun t ht => hh t (by rw [add_mul]; omega)
  funext e; change c.nw ω j k e = c.nw ω' j k e; unfold nw; rw [h]

lemma prv_loc (j k : ℕ) : Loc (k * q.b j) fun ω => prv (c.nw ω) j k := by
  intro ω ω' hh
  unfold prv
  simp only
  split_ifs with h
  · rfl
  · exact c.nw_loc j (k - 1) ω ω' (by rwa [Nat.sub_add_cancel (by omega)])

lemma UU_loc (i : ℕ) (hi : i ≤ q.m) (k : ℕ) : Loc (k * q.b (q.m - i)) fun ω => UU q.m (c.nw ω) i k := by
  induction i generalizing k with
  | zero => exact c.prv_loc q.m k
  | succ i ih =>
    intro ω ω' hh
    obtain ⟨a, ha, ha'⟩ : ∃ a, q.m - (i + 1) = a ∧ q.m - i = a + 1 := ⟨q.m - (i+1), rfl, by omega⟩
    have h1 := ih (by omega) (k / 2) ω ω' fun t ht => hh t (by
      rw [ha', q.b_succ] at ht; rw [ha]
      have : 2 * (k / 2) * q.b a ≤ k * q.b a := Nat.mul_le_mul_right _ (Nat.mul_div_le k 2)
      nlinarith)
    have h2 := c.prv_loc _ k ω ω' hh
    simp only at h1 h2
    funext e; simp only [UU]; rw [h1, h2]

lemma div_mul_b (τ j : ℕ) : τ / 2 ^ j * q.b j ≤ τ * q.b0 := by
  unfold Par.b; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

lemma WW_loc (i : ℕ) (hi : i ≤ q.m) (τ : ℕ) : Loc (τ * q.b0) fun ω => WW q.m (c.nw ω) i τ := by
  induction i with
  | zero => intro _ _ _; rfl
  | succ i ih =>
    intro ω ω' hh
    have h1 := ih (by omega) ω ω' hh
    have h2 := (c.UU_loc i (by omega) (τ / 2 ^ (q.m - i))).mono (div_mul_b τ _) ω ω' hh
    simp only at h1 h2
    funext e; simp only [WW]; rw [h1, h2]

lemma U0_loc (τ : ℕ) : Loc (τ * q.b0) (c.U0 τ) := by
  have := c.UU_loc q.m le_rfl τ
  rwa [Nat.sub_self, q.b_zero] at this

lemma batch_loc (i : ℕ) : Loc (q.b (q.m - i)) (c.batch i) :=
  (c.R_loc (q.m - i)).comp fun a e => if je q e + i = q.m then a e else 0

lemma CQ_loc (i τ : ℕ) : Loc (τ * q.b0) (c.CQ i τ) := Cq_loc (c.batch_loc i) τ

lemma hier_loc (τ : ℕ) : Loc (τ * q.b0) (c.hier τ) := by
  intro ω ω' hh
  funext e
  unfold hier Hr
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have h1 : 1 ≤ τ / 2 ^ i := by generalize τ / 2 ^ i = x at h; omega
    have h2 := (c.R_loc i).shift ((τ / 2 ^ i - 1) * q.b i) ω ω' fun t ht => hh t (by
      have h3 := div_mul_b (q := q) τ i
      have h4 : (τ / 2 ^ i - 1) * q.b i + q.b i = τ / 2 ^ i * q.b i := by
        obtain ⟨x, hx⟩ : ∃ x, τ / 2 ^ i = x + 1 := ⟨τ / 2 ^ i - 1, by omega⟩
        rw [hx]; simp; ring
      omega)
    exact congrFun h2 e
  · rfl

lemma X_loc (τ : ℕ) : Loc (τ * q.b0) (c.X τ) := by
  intro ω ω' hh
  have h1 := c.hier_loc τ ω ω' hh
  have h2 := c.WW_loc q.m le_rfl τ ω ω' hh
  have h3 := c.U0_loc τ ω ω' hh
  have h4 := fun i => c.CQ_loc i τ ω ω' hh
  funext e; unfold X W0; simp only at h2; simp only [h1, h2, h3, h4]

lemma mat_loc (τ r : ℕ) : Loc (τ * q.b0) (c.mat τ r) := by
  intro ω ω' hh
  unfold mat
  rw [c.U0_loc τ ω ω' hh, c.CQ_loc _ τ ω ω' hh]

lemma Mt_loc (t : ℕ) : Loc t (c.Mt t) := (c.mat_loc _ _).mono (Nat.div_mul_le_self _ _)

lemma Qr_loc (t : ℕ) : Loc t (c.Qr t) := by
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro ω ω' hh
    have h1 := ih ω ω' fun s hs => hh s (by omega)
    have h2 := c.Mt_loc t ω ω' fun s hs => hh s (by omega)
    have h3 : c.At' t ω = c.At' t ω' := by unfold At'; rw [hh t (Nat.lt_succ_self t)]
    simp only [Qr]; rw [h1, h2, h3]

end Src
end SwitchQ
