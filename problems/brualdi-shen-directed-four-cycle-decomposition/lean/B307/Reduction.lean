/-
UNCOMPILED DRAFT, PARTIAL (m = 8 only), NOT A VERIFIED RESULT.

The human part of the size-8 proof, for every n. The only unproved input is the explicit hypothesis
`Claim3 C` (plus two trivial facts about the family `C`), which Finite.lean reduces to a finite check.
No `sorry` in this file; nothing here has been compiled.
-/
import B307.Statement

namespace OMA.S_brualdi_shen_directed_four_cycle_decomposition

/-! ### A. Algebra of columns, nets and signed row permutations -/

theorem sq_sign {e : ℤ} (he : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases he with rfl | rfl <;> norm_num

theorem ip_add_left (u v s : Col) : ip (u + v) s = ip u s + ip v s := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ip_add_right (u v s : Col) : ip s (u + v) = ip s u + ip s v := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_comm (u v : Col) : ip u v = ip v u := by
  simp only [ip, mul_comm]

theorem ip_neg_left (u s : Col) : ip (-u) s = - ip u s := by
  simp only [ip, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem ip_zero_left (s : Col) : ip 0 s = 0 := by
  simp [ip]

theorem ip_self_nonneg (s : Col) : 0 ≤ ip s s :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)

theorem ip_self_bal {v : Col} (hv : Bal v) : ip v v = 8 := by
  have h : ∀ i, v i * v i = 1 := fun i => by rcases hv.1 i with h | h <;> rw [h] <;> norm_num
  simp only [ip, h]
  simp

/-- Inner products of balanced vectors are multiples of 4: `(v i - 1) * (w i - 1) ∈ {0, 4}`. -/
theorem four_dvd_ip {v w : Col} (hv : Bal v) (hw : Bal w) : (4 : ℤ) ∣ ip v w := by
  have h1 : (4 : ℤ) ∣ ∑ i, (v i - 1) * (w i - 1) := by
    refine Finset.dvd_sum fun i _ => ?_
    rcases hv.1 i with h | h <;> rcases hw.1 i with h' | h' <;> rw [h, h'] <;> norm_num
  have h2 : ∑ i, (v i - 1) * (w i - 1) = ip v w - ∑ i, v i - ∑ i, w i + 8 := by
    simp only [ip, Fin.sum_univ_eight]; ring
  rw [h2, hv.2, hw.2] at h1
  omega

/-- A balanced `v` with `ip v S < 0` has inner product `-4`, or is `-S`. -/
theorem ip_neg_cases {v S : Col} (hv : Bal v) (hS : Bal S) (h : ip v S < 0) :
    ip v S = -4 ∨ v = -S := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 8)), 0 ≤ v i * S i + 1 := by
    intro i _
    rcases hv.1 i with h | h <;> rcases hS.1 i with h' | h' <;> rw [h, h'] <;> norm_num
  have hs : ∑ i, (v i * S i + 1) = ip v S + 8 := by
    simp only [ip, Fin.sum_univ_eight]; ring
  have hge : 0 ≤ ip v S + 8 := hs ▸ Finset.sum_nonneg hnn
  have hd := four_dvd_ip hv hS
  by_cases h8 : ip v S = -8
  · right
    have hz : ∑ i, (v i * S i + 1) = 0 := by rw [hs, h8]; norm_num
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
    funext i
    have hi := hz' i (Finset.mem_univ i)
    rw [Pi.neg_apply]
    rcases hv.1 i with h | h <;> rcases hS.1 i with h' | h' <;> rw [h, h'] at hi ⊢ <;>
      omega
  · left; omega

theorem pullC_add (σ e) (u v : Col) : pullC σ e (u + v) = pullC σ e u + pullC σ e v := by
  funext i; simp only [pullC, Pi.add_apply]; ring

theorem pullN_add (σ e) (M N : Net) : pullN σ e (M + N) = pullN σ e M + pullN σ e N := by
  funext a b; simp only [pullN, Pi.add_apply]; ring

theorem pullN_sub (σ e) (M N : Net) : pullN σ e (M - N) = pullN σ e M - pullN σ e N := by
  funext a b; simp only [pullN, Pi.sub_apply]; ring

theorem pullC_comp (σ τ : Equiv.Perm (Fin 8)) (e d : ℤ) (v : Col) :
    pullC τ d (pullC σ e v) = pullC (σ * τ) (e * d) v := by
  funext i; simp only [pullC, Equiv.Perm.mul_apply]; ring

theorem pullN_comp (σ τ : Equiv.Perm (Fin 8)) (e d : ℤ) (N : Net) :
    pullN τ d (pullN σ e N) = pullN (σ * τ) (e * d) N := by
  funext a b; simp only [pullN, Equiv.Perm.mul_apply]; ring

theorem pullN_injective (σ : Equiv.Perm (Fin 8)) {e : ℤ} (he : e = 1 ∨ e = -1) {M N : Net}
    (h : pullN σ e M = pullN σ e N) : M = N := by
  funext a b
  have h1 := congrFun (congrFun h (σ.symm a)) (σ.symm b)
  simp only [pullN, Equiv.apply_symm_apply] at h1
  rcases he with rfl | rfl <;> linarith

theorem ip_pull (σ : Equiv.Perm (Fin 8)) {e : ℤ} (he : e = 1 ∨ e = -1) (v w : Col) :
    ip (pullC σ e v) (pullC σ e w) = ip v w := by
  have h : ∀ i, pullC σ e v i * pullC σ e w i = v (σ i) * w (σ i) := by
    intro i
    simp only [pullC]
    rcases he with rfl | rfl <;> ring
  simp only [ip, h]
  exact Equiv.sum_comp σ (fun i => v i * w i)

theorem bal_pull (σ : Equiv.Perm (Fin 8)) {e : ℤ} (he : e = 1 ∨ e = -1) {v : Col} (hv : Bal v) :
    Bal (pullC σ e v) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [pullC]
    rcases he with rfl | rfl <;> rcases hv.1 (σ i) with h | h <;> rw [h] <;> norm_num
  · simp only [pullC]
    rw [← Finset.mul_sum, Equiv.sum_comp σ v, hv.2, mul_zero]

theorem bal_S0 : Bal S0 := by
  constructor
  · intro i; fin_cases i <;> simp [S0]
  · simp [S0, Fin.sum_univ_eight]

/-- If the pull-back of `S` is `S0`, then `S` is balanced. -/
theorem bal_of_pull {σ : Equiv.Perm (Fin 8)} {e : ℤ} (he : e = 1 ∨ e = -1) {S : Col}
    (h : pullC σ e S = S0) : Bal S := by
  have h1 : pullC σ⁻¹ e (pullC σ e S) = S := by
    rw [pullC_comp, sq_sign he, mul_inv_cancel]
    funext i; simp [pullC]
  rw [← h1, h]
  exact bal_pull _ he bal_S0

theorem isM_neg {v : Col} {f} (h : IsM v f) : IsM (-v) f :=
  ⟨h.1, fun a => by simp only [Pi.neg_apply, h.2 a]⟩

theorem mnet_neg (v : Col) (f) : mnet (-v) f = - mnet v f := by
  funext a b
  simp only [mnet, Pi.neg_apply]
  split_ifs <;> simp

/-- A matching of the pulled-back column comes from a matching of the column. -/
theorem isM_push {σ : Equiv.Perm (Fin 8)} {e : ℤ} (he : e = 1 ∨ e = -1) {v : Col}
    {f : Fin 8 → Fin 8} (h : IsM (pullC σ e v) f) : IsM v (fun a => σ (f (σ.symm a))) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · simp only [Equiv.symm_apply_apply, h.1, Equiv.apply_symm_apply]
  · have h2 := h.2 (σ.symm a)
    simp only [pullC, Equiv.apply_symm_apply] at h2
    rcases he with rfl | rfl <;> linarith

theorem isM_pull (σ : Equiv.Perm (Fin 8)) (e : ℤ) {v : Col} {f : Fin 8 → Fin 8} (h : IsM v f) :
    IsM (pullC σ e v) (fun a => σ.symm (f (σ a))) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · simp only [Equiv.apply_symm_apply, h.1, Equiv.symm_apply_apply]
  · simp only [pullC, Equiv.apply_symm_apply, h.2]; ring

theorem mnet_push (σ : Equiv.Perm (Fin 8)) (e : ℤ) (v : Col) (f : Fin 8 → Fin 8) :
    pullN σ e (mnet v (fun a => σ (f (σ.symm a)))) = mnet (pullC σ e v) f := by
  funext a b
  simp only [pullN, mnet, pullC, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, mul_ite,
    mul_zero]

/-- Any balanced column is a row permutation of `S0`. -/
theorem exists_perm_S0 {v : Col} (hv : Bal v) : ∃ σ : Equiv.Perm (Fin 8), pullC σ 1 v = S0 := by
  classical
  have key : ∀ u : Col, Bal u → (Fintype.card {i // u i = 1} : ℤ) = 4 := by
    intro u hu
    have h1 : ∀ i, u i = 2 * (if u i = 1 then 1 else 0) - 1 := by
      intro i; rcases hu.1 i with h | h <;> rw [h] <;> norm_num
    have h2 : ∑ i, u i = 2 * (∑ i, if u i = 1 then (1 : ℤ) else 0) - 8 := by
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    have h3 : (Fintype.card {i // u i = 1} : ℤ) = ∑ i, if u i = 1 then (1 : ℤ) else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]; push_cast <;> rfl
    rw [hu.2] at h2
    rw [h3]; linarith
  have hc : Fintype.card {i // S0 i = 1} = Fintype.card {i // v i = 1} := by
    have := (key S0 bal_S0).trans (key v hv).symm
    exact_mod_cast this
  let E : {i // S0 i = 1} ≃ {i // v i = 1} := Fintype.equivOfCardEq hc
  refine ⟨E.extendSubtype, ?_⟩
  funext i
  simp only [pullC, one_mul]
  by_cases hi : S0 i = 1
  · rw [hi]; exact E.extendSubtype_mem i hi
  · have h1 := E.extendSubtype_not_mem i hi
    rw [(bal_S0.1 i).resolve_left hi]
    exact (hv.1 _).resolve_left h1

/-! ### B. Claim 2 (ordering), for lists of any length -/

/-- If the remaining columns sum to `-s` and `s ≠ 0`, some remaining column has `ip v s < 0`. -/
theorem exists_ip_neg {l : List Col} {s : Col} (hs : l.sum = -s) (h0 : 0 < ip s s) :
    ∃ v ∈ l, ip v s < 0 := by
  by_contra hcon
  push_neg at hcon
  have h : ∀ l : List Col, (∀ v ∈ l, 0 ≤ ip v s) → 0 ≤ ip l.sum s := by
    intro l
    induction l with
    | nil => intro _; rw [List.sum_nil, ip_zero_left]
    | cons v r ih =>
      intro h
      rw [List.sum_cons, ip_add_left]
      exact add_nonneg (h v List.mem_cons_self) (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
  have h1 := h l hcon
  rw [hs, ip_neg_left] at h1
  linarith

theorem sum_erase' {l : List Col} {v : Col} (h : v ∈ l) : (l.erase v).sum = l.sum - v := by
  have h1 := (List.perm_cons_erase h).sum_eq
  rw [List.sum_cons] at h1
  rw [h1]; abel

/-- **Claim 2.** The columns can be ordered so that every partial sum has squared norm at most 8
(stated from an arbitrary admissible starting sum `s`; the theorem uses `s = 0`).
This is the paper form; the main induction below uses `exists_ip_neg` directly. -/
theorem ordering : ∀ (k : ℕ) (l : List Col) (s : Col), l.length = k → (∀ v ∈ l, Bal v) →
    (∀ v ∈ l, (4 : ℤ) ∣ ip v s) → ip s s ≤ 8 → l.sum = -s →
    ∃ l' : List Col, l.Perm l' ∧ ∀ j, ip (s + (l'.take j).sum) (s + (l'.take j).sum) ≤ 8 := by
  intro k
  induction k with
  | zero =>
    intro l s hk _ _ hn _
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact ⟨[], List.Perm.refl _, fun j => by simpa using hn⟩
  | succ k ih =>
    intro l s hk hb hd hn hs
    -- the next column
    have hnext : ∃ v ∈ l, ip s s + 2 * ip v s ≤ 0 := by
      rcases (ip_self_nonneg s).eq_or_lt with h0 | h0
      · have hz : s = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => mul_self_nonneg (s i))).1 (show ∑ i, s i * s i = 0 from h0.symm)
          funext i
          exact mul_self_eq_zero.1 (this i (Finset.mem_univ i))
        have hne : l ≠ [] := by rintro rfl; simp at hk
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil l hne
        refine ⟨v, hv, ?_⟩
        have e : ip v s = 0 := by rw [hz, ip_comm, ip_zero_left]
        linarith
      · obtain ⟨v, hv, hlt⟩ := exists_ip_neg hs h0
        refine ⟨v, hv, ?_⟩
        have := hd v hv
        omega
    obtain ⟨v, hv, hle⟩ := hnext
    have hn' : ip (s + v) (s + v) ≤ 8 := by
      rw [ip_add_left, ip_add_right, ip_add_right, ip_self_bal (hb v hv), ip_comm s v]
      linarith
    obtain ⟨l', hp, hl'⟩ := ih (l.erase v) (s + v)
      (by have := List.length_erase_of_mem hv; omega)
      (fun w hw => hb w (List.mem_of_mem_erase hw))
      (fun w hw => by
        rw [ip_add_right]
        exact dvd_add (hd w (List.mem_of_mem_erase hw))
          (four_dvd_ip (hb w (List.mem_of_mem_erase hw)) (hb v hv)))
      hn' (by rw [sum_erase' hv, hs]; abel)
    refine ⟨v :: l', (List.perm_cons_erase hv).trans (hp.cons v), fun j => ?_⟩
    cases j with
    | zero => simpa using hn
    | succ j =>
      rw [List.take_succ_cons, List.sum_cons, ← add_assoc]
      exact hl' j

/-! ### C. The induction over all n, with Claim 3 as a hypothesis -/

theorem reach_cons {v : Col} {vs : List Col} {N : Net} :
    Reach (v :: vs) N ↔ ∃ f, IsM v f ∧ Reach vs (N - mnet v f) := Iff.rfl

theorem reach_perm {l l' : List Col} (h : l.Perm l') : ∀ N, Reach l N → Reach l' N := by
  induction h with
  | nil => exact fun _ h => h
  | cons v _ ih =>
    rintro N ⟨f, hf, hr⟩
    exact reach_cons.2 ⟨f, hf, ih _ hr⟩
  | swap x y l =>
    rintro N ⟨f, hf, g, hg, hr⟩
    refine reach_cons.2 ⟨g, hg, reach_cons.2 ⟨f, hf, ?_⟩⟩
    rw [sub_right_comm]
    exact hr
  | trans _ _ i1 i2 => exact fun N h => i2 _ (i1 _ h)

/-- The main induction. `C t0` plays the role of `C_0 = M(S0)`. Part 2 says: if the columns so far
have sum `S`, a symmetric copy (via `σ, e`) of some `C t` is reachable there, and the remaining list
`l` (of ANY length) sums to `-S`, then some net of that copy is cancelled by the remaining columns.
Strong induction on the length of `l`: no bound on n is used. -/
theorem induct {ι : Type} (C : ι → Set Net) (t0 : ι) (h3 : Claim3 C)
    (hstart : ∀ N ∈ C t0, ∃ f, IsM S0 f ∧ N = mnet S0 f)
    (hmem : ∀ t, ∃ f, IsM S0 f ∧ mnet S0 f ∈ C t) :
    ∀ (k : ℕ) (l : List Col), l.length < k → (∀ v ∈ l, Bal v) →
      (l.sum = 0 → Reach l 0) ∧
      (∀ (t : ι) (S : Col) (σ : Equiv.Perm (Fin 8)) (e : ℤ), (e = 1 ∨ e = -1) →
        pullC σ e S = S0 → l.sum = -S → ∃ N, pullN σ e N ∈ C t ∧ Reach l (-N)) := by
  intro k
  induction k with
  | zero => intro l h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro l hk hb
    constructor
    · intro hs
      cases l with
      | nil => exact (rfl : (0 : Net) = 0)
      | cons v r =>
        have hbv : Bal v := hb v List.mem_cons_self
        have hbr : ∀ w ∈ r, Bal w := fun w hw => hb w (List.mem_cons_of_mem _ hw)
        have hkr : r.length < k := by simp only [List.length_cons] at hk; omega
        rw [List.sum_cons] at hs
        obtain ⟨σ, hσ⟩ := exists_perm_S0 hbv
        obtain ⟨N, hN, hR⟩ := (ih r hkr hbr).2 t0 v σ 1 (Or.inl rfl) hσ
          (eq_neg_of_add_eq_zero_right hs)
        obtain ⟨f, hf, hNf⟩ := hstart _ hN
        rw [← hσ] at hf hNf
        rw [← mnet_push] at hNf
        have hN' := pullN_injective σ (Or.inl rfl) hNf
        refine reach_cons.2 ⟨_, isM_push (Or.inl rfl) hf, ?_⟩
        rw [zero_sub, ← hN']
        exact hR
    · intro t S σ e he hS hsum
      have hBS : Bal S := bal_of_pull he hS
      obtain ⟨v, hv, hvS⟩ := exists_ip_neg hsum (by rw [ip_self_bal hBS]; norm_num)
      have hbv := hb v hv
      have hbr : ∀ w ∈ l.erase v, Bal w := fun w hw => hb w (List.mem_of_mem_erase hw)
      have hpos : 0 < l.length := List.length_pos_of_mem hv
      have hkr : (l.erase v).length < k := by rw [List.length_erase_of_mem hv]; omega
      have hpv := (List.perm_cons_erase hv).symm
      have hrs : (l.erase v).sum = -(S + v) := by rw [sum_erase' hv, hsum]; abel
      rcases ip_neg_cases hbv hBS hvS with h4 | h8
      · -- `ip v S = -4`: take one more column `w`, then use Claim 3
        have hn : ip (S + v) (S + v) = 8 := by
          rw [ip_add_left, ip_add_right, ip_add_right, ip_self_bal hBS, ip_self_bal hbv,
            ip_comm S v, h4]; norm_num
        obtain ⟨w, hw, hwS⟩ := exists_ip_neg hrs (by rw [hn]; norm_num)
        have hbw := hbr w hw
        have hbq : ∀ x ∈ (l.erase v).erase w, Bal x := fun x hx => hbr x (List.mem_of_mem_erase hx)
        have hkq : ((l.erase v).erase w).length < k := by
          rw [List.length_erase_of_mem hw]; omega
        have hpw := (List.perm_cons_erase hw).symm
        have hqs : ((l.erase v).erase w).sum = -(S + v + w) := by
          rw [sum_erase' hw, hrs]; abel
        obtain ⟨u, τ, d, hd, hT, hB⟩ := h3 t (pullC σ e v) (pullC σ e w) (bal_pull σ he hbv)
          (bal_pull σ he hbw) (by rw [← hS, ip_pull σ he, h4])
          (by rw [← hS, ← pullC_add, ip_pull σ he]; exact hwS)
        have hT' : pullC (σ * τ) (e * d) (S + v + w) = S0 := by
          have h' : pullC σ e (S + v + w) = S0 + pullC σ e v + pullC σ e w := by
            rw [pullC_add, pullC_add, hS]
          rw [← pullC_comp, h']; exact hT
        have hed : e * d = 1 ∨ e * d = -1 := by
          rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
        obtain ⟨N', hN', hR⟩ := (ih _ hkq hbq).2 u (S + v + w) (σ * τ) (e * d) hed hT' hqs
        obtain ⟨P, hP, f, h, hf, hh, hEq⟩ := hB _ hN'
        rw [← pullN_comp] at hEq
        have hEq' := pullN_injective τ hd hEq
        rw [← mnet_push, ← mnet_push] at hEq'
        have hf' := isM_push he hf
        have hh' := isM_push he hh
        refine ⟨N' - mnet v (fun a => σ (f (σ.symm a))) - mnet w (fun a => σ (h (σ.symm a))),
          ?_, ?_⟩
        · rw [pullN_sub, pullN_sub, ← hEq']
          rw [show ∀ X Y : Net, P + X + Y - X - Y = P from fun X Y => by abel]
          exact hP
        · refine reach_perm hpv _ (reach_cons.2 ⟨_, hf', ?_⟩)
          refine reach_perm hpw _ (reach_cons.2 ⟨_, hh', ?_⟩)
          rw [show ∀ X Y : Net, -(N' - X - Y) - X - Y = -N' from fun X Y => by abel]
          exact hR
      · -- `v = -S`: the sum returns to 0
        have hz : (l.erase v).sum = 0 := by rw [hrs, h8]; simp
        obtain ⟨f, hf, hfC⟩ := hmem t
        rw [← hS] at hf hfC
        rw [← mnet_push] at hfC
        have hm : -mnet S (fun a => σ (f (σ.symm a))) - mnet v (fun a => σ (f (σ.symm a))) = 0 := by
          rw [h8, mnet_neg]; abel
        have hvM : IsM v (fun a => σ (f (σ.symm a))) := by
          rw [h8]; exact isM_neg (isM_push he hf)
        refine ⟨_, hfC, reach_perm hpv _ (reach_cons.2 ⟨_, hvM, ?_⟩)⟩
        rw [hm]
        exact (ih _ hkr hbr).1 hz

theorem induction_goal {ι : Type} (C : ι → Set Net) (t0 : ι) (h3 : Claim3 C)
    (hstart : ∀ N ∈ C t0, ∃ f, IsM S0 f ∧ N = mnet S0 f)
    (hmem : ∀ t, ∃ f, IsM S0 f ∧ mnet S0 f ∈ C t) : InductionGoal :=
  fun l hb hs => (induct C t0 h3 hstart hmem (l.length + 1) l (Nat.lt_succ_self _) hb).1 hs

/-! ### D. Translation from the registry's `Digraph` -/

section Translate
variable {n : ℕ} (D : Digraph (Fin 8 ⊕ Fin n)) [DecidableRel D.Adj]

theorem no_inl_inl (hO : IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n))) (i j) :
    ¬ D.Adj (Sum.inl i) (Sum.inl j) := fun h => by
  have := hO.1 _ _ h
  simp [completeBipartiteGraph] at this

theorem no_inr_inr (hO : IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n))) (y z) :
    ¬ D.Adj (Sum.inr y) (Sum.inr z) := fun h => by
  have := hO.1 _ _ h
  simp [completeBipartiteGraph] at this

theorem adj_inr_inl (hO : IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n))) (i y) :
    D.Adj (Sum.inr y) (Sum.inl i) ↔ ¬ D.Adj (Sum.inl i) (Sum.inr y) := by
  have h := hO.2 (Sum.inl i) (Sum.inr y) (by simp [completeBipartiteGraph])
  tauto

theorem colD_eq_one (i : Fin 8) (y : Fin n) :
    colD D y i = 1 ↔ D.Adj (Sum.inl i) (Sum.inr y) := by
  unfold colD
  split_ifs with h
  · simp [h]
  · simp [h]

theorem colD_eq (hO : IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n))) (i y) :
    colD D y i = ((if D.Adj (Sum.inl i) (Sum.inr y) then 1 else 0 : ℕ) : ℤ)
      - ((if D.Adj (Sum.inr y) (Sum.inl i) then 1 else 0 : ℕ) : ℤ) := by
  have h := adj_inr_inl D hO i y
  unfold colD
  by_cases h1 : D.Adj (Sum.inl i) (Sum.inr y)
  · have h2 : ¬ D.Adj (Sum.inr y) (Sum.inl i) := fun h' => h.1 h' h1
    simp [h1, h2]
  · have h2 : D.Adj (Sum.inr y) (Sum.inl i) := h.2 h1
    simp [h1, h2]

theorem translate (hO : IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n)))
    (hE : IsEulerian D) : (∀ y, Bal (colD D y)) ∧ ∑ y, colD D y = 0 := by
  constructor
  · intro y
    refine ⟨fun i => ?_, ?_⟩
    · unfold colD; split_ifs <;> simp
    · have h := hE (Sum.inr y)
      simp only [indegree, outdegree, Finset.card_filter, Fintype.sum_sum_type,
        no_inr_inr D hO, if_false, ↓reduceIte, Finset.sum_const_zero, add_zero] at h
      rw [Finset.sum_congr rfl fun i _ => colD_eq D hO i y, Finset.sum_sub_distrib,
        ← Nat.cast_sum, ← Nat.cast_sum, h, sub_self]
  · funext i
    change (∑ y, colD D y) i = 0
    have h := hE (Sum.inl i)
    simp only [indegree, outdegree, Finset.card_filter, Fintype.sum_sum_type,
      no_inl_inl D hO, if_false, ↓reduceIte, Finset.sum_const_zero, zero_add] at h
    rw [Finset.sum_apply, Finset.sum_congr rfl fun y _ => colD_eq D hO i y,
      Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h, sub_self]

end Translate

/-! ### E. Claim 1: cancelling matchings give the registry's decomposition -/

theorem reach_ofFn : ∀ {n : ℕ} (c : Fin n → Col) (N : Net), Reach (List.ofFn c) N →
    ∃ F : Fin n → Fin 8 → Fin 8, (∀ y, IsM (c y) (F y)) ∧ N = ∑ y, mnet (c y) (F y) := by
  intro n
  induction n with
  | zero =>
    intro c N h
    rw [List.ofFn_zero] at h
    exact ⟨fun y => y.elim0, fun y => y.elim0, by simpa [Reach] using h⟩
  | succ n ih =>
    intro c N h
    rw [List.ofFn_succ] at h
    obtain ⟨f, hf, hr⟩ := h
    obtain ⟨F, hF, hN⟩ := ih (fun i => c i.succ) _ hr
    refine ⟨(Fin.cons f F : Fin (n + 1) → Fin 8 → Fin 8), fun y => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) y
      · simpa using hf
      · simpa using hF i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hN]; abel

/-- The four vertices of the cycle a → y → b → z → a. -/
def cyc {n : ℕ} (a b : Fin 8) (y z : Fin n) : Fin 4 → Fin 8 ⊕ Fin n :=
  ![Sum.inl a, Sum.inr y, Sum.inl b, Sum.inr z]

theorem cyc_inj {n : ℕ} {a b : Fin 8} {y z : Fin n} (hne : a ≠ b) (hyz : y ≠ z) :
    Function.Injective (cyc a b y z) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd hij Sum.inl_ne_inr
      | exact absurd hij Sum.inr_ne_inl
      | exact absurd (Sum.inl.inj hij) hne
      | exact absurd (Sum.inl.inj hij) hne.symm
      | exact absurd (Sum.inr.inj hij) hyz
      | exact absurd (Sum.inr.inj hij) hyz.symm

theorem decomp_of_reach {n : ℕ} (D : Digraph (Fin 8 ⊕ Fin n)) [DecidableRel D.Adj]
    (hO : IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n)))
    (hR : Reach (List.ofFn (colD D)) 0) : HasDirectedFourCycleDecomposition D := by
  classical
  obtain ⟨F, hF, hN⟩ := reach_ofFn _ _ hR
  -- sign facts
  have hval : ∀ y a, colD D y a = 1 ∨ colD D y a = -1 := by
    intro y a; unfold colD; split_ifs <;> simp
  have hout : ∀ a y, D.Adj (Sum.inl a) (Sum.inr y) ↔ colD D y a = 1 :=
    fun a y => (colD_eq_one D a y).symm
  have hin : ∀ a y, D.Adj (Sum.inr y) (Sum.inl a) ↔ colD D y a = -1 := by
    intro a y
    rw [adj_inr_inl D hO, hout]
    rcases hval y a with h | h <;> rw [h] <;> norm_num
  -- `y ∈ A a b` iff a → y → b is one of the chosen paths
  let A : Fin 8 → Fin 8 → Finset (Fin n) := fun a b =>
    Finset.univ.filter fun y => colD D y a = 1 ∧ F y a = b
  have hA : ∀ a b y, y ∈ A a b ↔ colD D y a = 1 ∧ F y a = b := by
    intro a b y; simp [A]
  have hAb : ∀ a b y, y ∈ A a b → colD D y b = -1 ∧ F y b = a := by
    intro a b y h
    obtain ⟨h1, h2⟩ := (hA a b y).1 h
    constructor
    · rw [← h2, (hF y).2, h1]
    · rw [← h2, (hF y).1]
  -- as many paths a → b as b → a
  have hcard : ∀ a b, (A a b).card = (A b a).card := by
    intro a b
    have h0 : ∑ y, mnet (colD D y) (F y) a b = 0 := by
      have := congrFun (congrFun hN a) b
      simpa [Finset.sum_apply] using this.symm
    have h1 : ∀ y, mnet (colD D y) (F y) a b =
        (if colD D y a = 1 ∧ F y a = b then (1 : ℤ) else 0)
          - (if colD D y b = 1 ∧ F y b = a then (1 : ℤ) else 0) := by
      intro y
      unfold mnet
      by_cases hab : F y a = b
      · have hba : F y b = a := by rw [← hab, (hF y).1]
        have hs : colD D y b = - colD D y a := by rw [← hab, (hF y).2]
        rcases hval y a with h | h <;> simp [hab, hba, hs, h]
      · have hba : F y b ≠ a := fun h => hab (by rw [← h, (hF y).1])
        simp [hab, hba]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_sub_distrib] at h0
    have h2 : ∀ a b, ((A a b).card : ℤ) =
        ∑ y, if colD D y a = 1 ∧ F y a = b then (1 : ℤ) else 0 := by
      intro a b
      simp only [A, Finset.card_filter]
      push_cast <;> rfl
    have h3 : ((A a b).card : ℤ) = ((A b a).card : ℤ) := by rw [h2 a b, h2 b a]; linarith
    exact_mod_cast h3
  -- pair the paths a → y → b with the paths b → z → a
  have hpair : ∀ a b, ∃ e e' : Fin n → Fin n,
      (∀ y ∈ A a b, e y ∈ A b a ∧ e' (e y) = y) ∧ (∀ z ∈ A b a, e' z ∈ A a b ∧ e (e' z) = z) := by
    intro a b
    let E : {y // y ∈ A a b} ≃ {y // y ∈ A b a} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard a b)
    refine ⟨fun y => if h : y ∈ A a b then (E ⟨y, h⟩ : Fin n) else y,
      fun z => if h : z ∈ A b a then (E.symm ⟨z, h⟩ : Fin n) else z, ?_, ?_⟩
    · intro y hy
      have h1 : (E ⟨y, hy⟩ : Fin n) ∈ A b a := (E ⟨y, hy⟩).2
      simp only [hy, dif_pos, h1, Subtype.coe_eta, Equiv.symm_apply_apply, and_self]
    · intro z hz
      have h1 : (E.symm ⟨z, hz⟩ : Fin n) ∈ A a b := (E.symm ⟨z, hz⟩).2
      simp only [hz, dif_pos, h1, Subtype.coe_eta, Equiv.apply_symm_apply, and_self]
  choose e e' he he' using hpair
  -- index type of the cycles: a < b and a path a → y → b
  let T := {t : Fin 8 × Fin 8 × Fin n // t.1 < t.2.1 ∧ t.2.2 ∈ A t.1 t.2.1}
  let φ : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let c : T → Fin 4 → Fin 8 ⊕ Fin n := fun t =>
    cyc t.1.1 t.1.2.1 t.1.2.2 (e t.1.1 t.1.2.1 t.1.2.2)
  -- each c t is a directed 4-cycle
  have hcyc : ∀ t : T, IsDirectedFourCycle D (c t) := by
    rintro ⟨⟨a, b, y⟩, hab, hy⟩
    have hy : y ∈ A a b := hy
    have hab : a < b := hab
    obtain ⟨hz, -⟩ := he a b y hy
    obtain ⟨y1, -⟩ := (hA _ _ _).1 hy
    obtain ⟨y2, -⟩ := hAb _ _ _ hy
    obtain ⟨z1, -⟩ := (hA _ _ _).1 hz
    obtain ⟨z2, -⟩ := hAb _ _ _ hz
    have hne : a ≠ b := ne_of_lt hab
    have hyz : y ≠ e a b y := by
      intro h
      rw [← h, y2] at z1
      norm_num at z1
    constructor
    · exact cyc_inj hne hyz
    · intro j
      fin_cases j
      · exact (hout a y).2 y1
      · exact (hin b y).2 y2
      · exact (hout b _).2 z1
      · exact (hin a _).2 z2
  -- every arc lies on some cycle
  have hex : ∀ u v, D.Adj u v → ∃ (t : T) (j : Fin 4), c t j = u ∧ c t (j + 1) = v := by
    -- a path a → y → b (any order of a, b) occupies positions (0,1,2) or (2,3,0)
    have hpath : ∀ a b y, y ∈ A a b →
        (∃ (t : T) (j : Fin 4), c t j = Sum.inl a ∧ c t (j + 1) = Sum.inr y) ∧
        (∃ (t : T) (j : Fin 4), c t j = Sum.inr y ∧ c t (j + 1) = Sum.inl b) := by
      intro a b y hy
      have hne : a ≠ b := by
        rintro rfl
        have h1 := ((hA _ _ _).1 hy).1
        rw [(hAb _ _ _ hy).1] at h1
        norm_num at h1
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨⟨(a, b, y), h, hy⟩, 0, rfl, rfl⟩, ⟨⟨(a, b, y), h, hy⟩, 1, rfl, rfl⟩⟩
      · obtain ⟨hx, hxy⟩ := he' b a y hy
        refine ⟨⟨⟨(b, a, e' b a y), h, hx⟩, 2, rfl, ?_⟩, ⟨⟨(b, a, e' b a y), h, hx⟩, 3, ?_, rfl⟩⟩
        · exact congrArg Sum.inr hxy
        · exact congrArg Sum.inr hxy
    intro u v huv
    rcases u with a | y <;> rcases v with b | z
    · exact absurd huv (no_inl_inl D hO a b)
    · exact (hpath a (F z a) z ((hA _ _ _).2 ⟨(hout a z).1 huv, rfl⟩)).1
    · have hb := (hin b y).1 huv
      refine (hpath (F y b) b y ((hA _ _ _).2 ⟨?_, (hF y).1 b⟩)).2
      rw [(hF y).2, hb]; norm_num
    · exact absurd huv (no_inr_inr D hO y z)
  -- and on only one
  have huniq : ∀ (t t' : T) (j j' : Fin 4), c t j = c t' j' → c t (j + 1) = c t' (j' + 1) →
      t = t' ∧ j = j' := by
    -- a path and its starting row determine the triple
    have key : ∀ a b y a' b' y', a < b → a' < b' → y ∈ A a b → y' ∈ A a' b' →
        ((a = a' ∧ y = y') ∨ (y = y' ∧ b = b') ∨ (b = b' ∧ e a b y = e a' b' y') ∨
          (e a b y = e a' b' y' ∧ a = a')) → a = a' ∧ b = b' ∧ y = y' := by
      intro a b y a' b' y' _ _ hy hy' h
      have z := he a b y hy
      have z' := he a' b' y' hy'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
      · exact ⟨rfl, ((hA _ _ _).1 hy).2.symm.trans ((hA _ _ _).1 hy').2, rfl⟩
      · exact ⟨(hAb _ _ _ hy).2.symm.trans (hAb _ _ _ hy').2, rfl, rfl⟩
      · have h1 : a = a' := by
          have p := ((hA _ _ _).1 z.1).2
          have q := ((hA _ _ _).1 z'.1).2
          rw [h] at p
          exact p.symm.trans q
        subst h1
        exact ⟨rfl, rfl, by rw [← z.2, ← z'.2, h]⟩
      · have h1 : b = b' := by
          have p := (hAb _ _ _ z.1).2
          have q := (hAb _ _ _ z'.1).2
          rw [h] at p
          exact p.symm.trans q
        subst h1
        exact ⟨rfl, rfl, by rw [← z.2, ← z'.2, h]⟩
    -- the "opposite half" coincidences contradict a < b
    have key2 : ∀ a b y a' b' y', a < b → a' < b' → y ∈ A a b → y' ∈ A a' b' →
        ((a = b' ∧ y = e a' b' y') ∨ (y = e a' b' y' ∧ b = a')) → False := by
      intro a b y a' b' y' hab hab' hy hy' h
      have z' := (he a' b' y' hy').1
      rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [← h2, ← h1] at z'
        have : b = a' := ((hA _ _ _).1 hy).2.symm.trans ((hA _ _ _).1 z').2
        rw [← this, ← h1] at hab'
        exact lt_asymm hab hab'
      · rw [← h2, ← h1] at z'
        have : a = b' := (hAb _ _ _ hy).2.symm.trans (hAb _ _ _ z').2
        rw [← h1, ← this] at hab'
        exact lt_asymm hab hab'
    rintro ⟨⟨a, b, y⟩, hab, hy⟩ ⟨⟨a', b', y'⟩, hab', hy'⟩ j j' h1 h2
    have hab : a < b := hab
    have hab' : a' < b' := hab'
    have hy : y ∈ A a b := hy
    have hy' : y' ∈ A a' b' := hy'
    have fin : (a = a' ∧ b = b' ∧ y = y') ∧ j = j' := by
      have K := key a b y a' b' y' hab hab' hy hy'
      have K1 := key2 a b y a' b' y' hab hab' hy hy'
      have K2 := key2 a' b' y' a b y hab' hab hy' hy
      fin_cases j <;> fin_cases j'
      -- 16 cases; `inl = inr` closes eight of them
      · exact ⟨K (Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩), rfl⟩
      · exact absurd h1 Sum.inl_ne_inr
      · exact (K1 (Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩)).elim
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1 Sum.inr_ne_inl
      · exact ⟨K (Or.inr (Or.inl ⟨Sum.inr.inj h1, Sum.inl.inj h2⟩)), rfl⟩
      · exact absurd h1 Sum.inr_ne_inl
      · exact (K1 (Or.inr ⟨Sum.inr.inj h1, Sum.inl.inj h2⟩)).elim
      · exact (K2 (Or.inl ⟨(Sum.inl.inj h1).symm, (Sum.inr.inj h2).symm⟩)).elim
      · exact absurd h1 Sum.inl_ne_inr
      · exact ⟨K (Or.inr (Or.inr (Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩))), rfl⟩
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1 Sum.inr_ne_inl
      · exact (K2 (Or.inr ⟨(Sum.inr.inj h1).symm, (Sum.inl.inj h2).symm⟩)).elim
      · exact absurd h1 Sum.inr_ne_inl
      · exact ⟨K (Or.inr (Or.inr (Or.inr ⟨Sum.inr.inj h1, Sum.inl.inj h2⟩))), rfl⟩
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := fin
    exact ⟨rfl, rfl⟩
  -- assemble, reindexing the cycles by Fin k
  refine ⟨Fintype.card T, fun i => c (φ i), fun i => hcyc _, fun u v huv => ?_⟩
  obtain ⟨t, j, h1, h2⟩ := hex u v huv
  refine ⟨(φ.symm t, j), ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]
    exact ⟨h1, h2⟩
  · rintro ⟨i', j'⟩ ⟨h1', h2'⟩
    obtain ⟨ht, hj⟩ := huniq (φ i') t j' j (h1'.trans h1.symm) (h2'.trans h2.symm)
    rw [← ht, hj, Equiv.symm_apply_apply]

/-! ### F. The size-8 theorem, conditional on Claim 3 -/

/-- PARTIAL (m = 8) and CONDITIONAL on the finite Claim 3, which is an explicit hypothesis. -/
theorem sizeEight_of_claim3 {ι : Type} (C : ι → Set Net) (t0 : ι) (h3 : Claim3 C)
    (hstart : ∀ N ∈ C t0, ∃ f, IsM S0 f ∧ N = mnet S0 f)
    (hmem : ∀ t, ∃ f, IsM S0 f ∧ mnet S0 f ∈ C t) : SizeEight :=
  skeleton (by intro n D _ hO hE; exact translate D hO hE)
    (by intro n D _ hO hR; exact decomp_of_reach D hO hR)
    (induction_goal C t0 h3 hstart hmem)

end OMA.S_brualdi_shen_directed_four_cycle_decomposition
