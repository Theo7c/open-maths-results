import ABSCEN.Setup
import ABSCEN.Rigid
import ABSCEN.Bound

/-! Rigidity (lower bound), upper bound and flexibility for the concrete groups. -/

namespace ABSCEN

open Finset SemidirectProduct

namespace Dat

variable {D : Dat} {c : D.I → ℕ}

theorem coprime_card_A (N : ℕ) (h1 : ∀ i, (D.M c i).Coprime N) (h2 : ∀ j, (D.P.s j).Coprime N) :
    (Nat.card (D.A c)).Coprime N := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  refine Nat.Coprime.mul_left (Nat.Coprime.prod_left fun i _ => ?_)
    (Nat.Coprime.prod_left fun i _ => ?_)
  · rw [Nat.card_zmod]; exact h1 i
  · rw [Nat.card_zmod]; exact h2 i

theorem M_dvd (hc : ∀ i, c i ≤ D.a i) (i : D.I) : D.M c i ∣ D.Q :=
  (Dvd.intro_left _ (step hc i)).trans (D.M_dvd_Q i)

theorem hA (hc : ∀ i, c i ≤ D.a i) (i : D.I) : (Nat.card (D.A c)).Coprime (D.P.p i) :=
  coprime_card_A _ (fun k => Nat.Coprime.coprime_dvd_left (M_dvd hc k) (D.P.hQp i))
    fun k => D.P.hsp i k

instance (c : D.I → ℕ) : Finite (D.A c) :=
  Finite.of_equiv ((∀ i, ZMod (D.M c i)) × ∀ j, ZMod (D.P.s j)) Multiplicative.ofAdd

/-- The generator of the `k`-th linking factor, and its multiples. -/
def kk (c : D.I → ℕ) (k : D.I) (y : ZMod (D.P.s k)) : D.A c :=
  Multiplicative.ofAdd (0, Pi.single k y)

theorem single_val (k l : D.I) (y : ZMod (D.P.s k)) (h : l = k) :
    ((Pi.single k y : ∀ j, ZMod (D.P.s j)) l).val = y.val := by
  subst h; simp

theorem χc_kk (hc : ∀ i, c i ≤ D.a i) (k : D.I) (y : ZMod (D.P.s k)) :
    χc hc k (kk c k y) = D.ζ k ^ y.val := by
  change D.χ k (j hc _) = _
  have h0 : (j hc (kk c k y)).toAdd.1 k = 0 := by rw [j_fst]; exact map_zero _
  have h1 : (kk c k y).toAdd.2 = Pi.single k y := rfl
  rw [χ_apply, h0, j_snd, h1, single_val k k y rfl, Pi.single_eq_of_ne (s_ne k)]
  simp

theorem χc_kk' (hc : ∀ i, c i ≤ D.a i) (k : D.I) (y : ZMod (D.P.s k)) :
    χc hc (k + 1) (kk c k y) = D.ζ' (k + 1) ^ y.val := by
  change D.χ (k + 1) (j hc _) = _
  have h0 : (j hc (kk c k y)).toAdd.1 (k + 1) = 0 := by rw [j_fst]; exact map_zero _
  have h1 : (kk c k y).toAdd.2 = Pi.single k y := rfl
  have h2 : k + 1 ≠ k := by
    have := s_ne (k + 1); rw [add_sub_cancel_right] at this; exact this.symm
  rw [χ_apply, h0, j_snd, h1, single_val k (k + 1 - 1) y (add_sub_cancel_right k 1),
    Pi.single_eq_of_ne h2]
  simp

/-- Elements killed by `s k` are multiples of the generator. -/
theorem eq_kk (hc : ∀ i, c i ≤ D.a i) (k : D.I) (x : D.A c) (hx : x ^ D.P.s k = 1) :
    ∃ y, x = kk c k y := by
  have h : D.P.s k • x.toAdd = 0 := hx
  refine ⟨x.toAdd.2 k, ?_⟩
  apply Multiplicative.toAdd.injective
  refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
  · exact eq_zero_of_nsmul (cop_Ms hc i k).symm (congrFun (congrArg Prod.fst h) i)
  · change _ = (Pi.single k (x.toAdd.2 k) : ∀ j, ZMod (D.P.s j)) l
    rcases eq_or_ne l k with rfl | hne
    · simp
    · rw [Pi.single_eq_of_ne hne]
      exact eq_zero_of_nsmul (cop_ss hne.symm) (congrFun (congrArg Prod.snd h) l)

theorem even_t (hc : ∀ i, c i ≤ D.a i) (θ : D.A c →* D.A c) (t : D.I → ℕ)
    (h : ∀ i x, χc hc i (θ x) = χc hc i x ^ (D.P.p i ^ t i)) : ∀ i, Even (t i) := by
  apply D.P.even_of_cycle
  intro k
  have h1 : (kk c k 1) ^ D.P.s k = 1 := by
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ ?_
    · exact nsmul_zero (D.P.s k)
    · change D.P.s k • (Pi.single k (1 : ZMod (D.P.s k)) : ∀ j, ZMod (D.P.s j)) = 0
      rw [← Pi.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.single_zero]
  obtain ⟨y, hy⟩ := eq_kk hc k (θ (kk c k 1)) (by rw [← map_pow, h1, map_one])
  have h2 := h k (kk c k 1)
  have h3 := h (k + 1) (kk c k 1)
  rw [hy, χc_kk, χc_kk, ← pow_mul, pow_eq_pow_iff_modEq, D.hζ, ← ZMod.natCast_eq_natCast_iff] at h2
  rw [hy, χc_kk', χc_kk', ← pow_mul, pow_eq_pow_iff_modEq, D.hζ', add_sub_cancel_right,
    ← ZMod.natCast_eq_natCast_iff] at h3
  have h4 := h2.symm.trans h3
  simpa using h4

/-- The induced map moves elements of `B` only by elements acting trivially. -/
theorem ind_B (hc : ∀ i, c i ≤ D.a i) (θ : D.A c →* D.A c) (t : D.I → ℕ)
    (h : ∀ i x, χc hc i (θ x) = χc hc i x ^ (D.P.p i ^ t i)) (x : D.A c)
    (hx : x ^ D.Q = 1) : θ x * x⁻¹ ∈ ZA (χc hc) := by
  rw [mem_ZA]
  intro i
  have h1 : (χc hc i x) ^ D.Q = 1 := by rw [← map_pow, hx, map_one]
  have h2 : ((D.P.p i ^ t i : ℕ) : ZMod D.Q) = (1 : ℕ) := by
    have h3 : (D.P.p i : ZMod D.Q) = -1 := D.P.hpQ i
    rw [Nat.cast_pow, h3, (even_t hc θ t h i).neg_one_pow, Nat.cast_one]
  rw [map_mul, map_inv, h, pow_eq_of_cast h1 h2, pow_one, mul_inv_cancel]

/-- The element of `B` with one coordinate `v`. -/
def bb (c : D.I → ℕ) (i : D.I) (v : ZMod (D.M c i)) : D.A c :=
  Multiplicative.ofAdd (Pi.single i v, 0)

theorem bb_pow (i : D.I) (v : ZMod (D.M c i)) (e : ℕ) : bb c i v ^ e = bb c i (e • v) := by
  apply Multiplicative.toAdd.injective
  refine Prod.ext ?_ ?_
  · exact (Pi.single_smul (f := fun i => ZMod (D.M c i)) i e v).symm
  · exact nsmul_zero e

theorem M_eq (c : D.I → ℕ) (i : D.I) : D.M c i = D.q i ^ hh D.q D.a c i * D.q i ^ c i := by
  unfold M MM; rw [pow_add]

/-- Divisibility: an element killed by `q ^ c` is a `q ^ h`-th multiple. -/
theorem div_of_killed (i : D.I) (v : ZMod (D.M c i)) (hv : D.q i ^ c i • v = 0) :
    ∃ m : ℕ, v.val = D.q i ^ hh D.q D.a c i * m := by
  rw [nsmul_eq_zero_iff_dvd] at hv
  have h1 : D.q i ^ c i * D.q i ^ hh D.q D.a c i ∣ D.q i ^ c i * v.val := by
    rw [mul_comm, ← M_eq]; exact hv
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (D.hq i).pos _) h1

theorem ZA_killed (hc : ∀ i, c i ≤ D.a i) (i : D.I) (z : D.A c) (hz : z ∈ ZA (χc hc))
    (hz2 : z ^ D.M c i = 1) : z ^ D.q i ^ hh D.q D.a c i = 1 := by
  obtain ⟨h1, h2⟩ := (mem_ZA_iff hc z).mp hz
  apply Multiplicative.toAdd.injective
  refine Prod.ext (funext fun l => ?_) ?_
  · change D.q i ^ hh D.q D.a c i • z.toAdd.1 l = 0
    have h3 : D.M c i • z.toAdd.1 l = 0 := congrFun (congrArg Prod.fst hz2) l
    by_cases hl : c l = 0
    · have : D.M c l = 1 := by unfold M MM hh; simp [hl]
      exact eq_zero_of_one this _
    by_cases hi : c i = 0
    · have : D.M c i = 1 := by unfold M MM hh; simp [hi]
      rw [this, one_smul] at h3; rw [h3, smul_zero]
    by_cases hq : D.q l = D.q i
    · have h4 : D.a l ≤ hh D.q D.a c i := by rw [← hh_congr hq hi hl]; exact le_hh hl
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h4
      rw [he, pow_add, mul_comm, mul_smul, ← hq, h2 l, smul_zero]
    · rw [eq_zero_of_nsmul (m := D.M c l) (Nat.Coprime.pow _ _
        ((Nat.coprime_primes (D.hq i) (D.hq l)).mpr (Ne.symm hq))) h3, smul_zero]
  · change D.q i ^ hh D.q D.a c i • z.toAdd.2 = 0
    rw [h1, smul_zero]

theorem ind_fixed (hc : ∀ i, c i ≤ D.a i) (θ : D.A c →* D.A c) (t : D.I → ℕ)
    (h : ∀ i x, χc hc i (θ x) = χc hc i x ^ (D.P.p i ^ t i)) (i : D.I) (v : ZMod (D.M c i))
    (hv : D.q i ^ c i • v = 0) : θ (bb c i v) = bb c i v := by
  obtain ⟨m, hm⟩ := div_of_killed i v hv
  have h1 : bb c i v = bb c i (m : ZMod (D.M c i)) ^ D.q i ^ hh D.q D.a c i := by
    rw [bb_pow, nsmul_eq_mul, ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]
  have h2 : ∀ u : ZMod (D.M c i), bb c i u ^ D.M c i = 1 := by
    intro u
    rw [bb_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    apply Multiplicative.toAdd.injective
    exact Prod.ext (Pi.single_zero i) rfl
  set y := bb c i (m : ZMod (D.M c i)) with hy
  have h3 : y ^ D.Q = 1 := by
    obtain ⟨e, he⟩ := M_dvd hc i
    rw [he, pow_mul, h2, one_pow]
  have h4 := ZA_killed hc i _ (ind_B hc θ t h y h3) (by
    rw [mul_pow, inv_pow, ← map_pow, h2, map_one, inv_one, mul_one])
  rw [mul_pow, inv_pow, mul_inv_eq_one] at h4
  rw [h1, map_pow, h4]

theorem eq_prod_bb (x : D.A c) (hx : x.toAdd.2 = 0) : x = ∏ i, bb c i (x.toAdd.1 i) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact (Finset.univ_sum_single x.toAdd.1).symm
  · rw [Prod.snd_sum, hx]
    exact (Finset.sum_eq_zero fun i _ => rfl).symm

/-- Lower bound: these elements are fixed by every automorphism. -/
theorem lower (hc : ∀ i, c i ≤ D.a i) (x : D.A c) (hx : x.toAdd.2 = 0)
    (hx2 : ∀ i, D.q i ^ c i • x.toAdd.1 i = 0) :
    (inr x : HG (χc hc)) ∈ absoluteCenter (HG (χc hc)) := by
  intro α
  obtain ⟨t, ht⟩ := rigid D.P.p D.P.hpinj (hA hc) α
  refine fixed_of_ind D.P.p (hA hc) α ((mem_ZA_iff hc x).mpr ⟨hx, fun i => ?_⟩) ?_
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hc i)
    rw [he, pow_add, mul_comm, mul_smul, hx2, smul_zero]
  · rw [eq_prod_bb x hx, map_prod]
    exact Finset.prod_congr rfl fun i _ => ind_fixed hc _ t ht i _ (hx2 i)

/-- Upper bound. -/
theorem upper (hc : ∀ i, c i ≤ D.a i) (x : HG (χc hc)) (hx : x ∈ absoluteCenter (HG (χc hc))) :
    x = inr x.right ∧ x.right.toAdd.2 = 0 ∧ ∀ i, D.q i ^ c i • x.right.toAdd.1 i = 0 := by
  obtain ⟨h1, h2, h3⟩ := center_HG D.P.p D.P.hp2 hx
  refine ⟨h1, ((mem_ZA_iff hc _).mp h2).1, fun i => ?_⟩
  by_cases hi : c i = 0
  · have : D.M c i = 1 := by unfold M MM hh; simp [hi]
    exact eq_zero_of_one this _
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_star (q := D.q) (a := D.a) hi
  have hhl : hh D.q D.a c l = hh D.q D.a c i := hh_congr hl1 hi hl2
  have hdvd : D.M c l ∣ D.q l ^ c l * D.M c i := by
    rw [M_eq, M_eq, hhl, hl1, ← mul_assoc, mul_comm (D.q i ^ c l)]; exact Dvd.intro _ rfl
  let S := sc (D.M c i) (D.M c l) (D.q l ^ c l) hdvd
  let f : D.A c →* D.A c := MonoidHom.mk' (fun y => bb c l (S (y.toAdd.1 i))) (by
    intro y z
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ (add_zero _).symm
    change (Pi.single l (S (y.toAdd.1 i + z.toAdd.1 i)) : ∀ i, ZMod (D.M c i)) = _
    rw [map_add, Pi.single_add]; rfl)
  have hf0 : ∀ y, f y = 1 → S (y.toAdd.1 i) = 0 := by
    intro y hy
    have h4 := congrFun (congrArg (fun z : D.A c => z.toAdd.1) hy) l
    change (Pi.single l (S (y.toAdd.1 i)) : ∀ i, ZMod (D.M c i)) l = 0 at h4
    rwa [Pi.single_eq_same] at h4
  have hS := hf0 _ (h3 f ?_ ?_)
  · rw [sc_eq_zero, M_eq, mul_comm, hhl, hl1] at hS
    have h5 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (D.hq i).pos _) hS
    have h6 := Nat.mul_dvd_mul_left (D.q i ^ c i) h5
    rw [mul_comm, ← M_eq] at h6
    rw [nsmul_eq_zero_iff_dvd]; exact h6
  · intro y
    refine (mem_ZA_iff hc _).mpr ⟨rfl, fun k => ?_⟩
    change D.q k ^ D.a k • (Pi.single l (S (y.toAdd.1 i)) : ∀ i, ZMod (D.M c i)) k = 0
    rcases eq_or_ne k l with rfl | hne
    · rw [Pi.single_eq_same, sc_apply, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
        M_eq, hl3, hhl, ← mul_assoc]
      exact Dvd.intro _ rfl
    · rw [Pi.single_eq_of_ne hne, smul_zero]
  · intro y hy
    have hk : ∀ k, y.toAdd.1 k + (Pi.single l (S (y.toAdd.1 i)) : ∀ i, ZMod (D.M c i)) k = 0 :=
      fun k => congrFun (congrArg (fun z : D.A c => z.toAdd.1) hy) k
    have hne : ∀ k, k ≠ l → y.toAdd.1 k = 0 := by
      intro k h; have := hk k; rwa [Pi.single_eq_of_ne h, add_zero] at this
    have hll := hk l
    rw [Pi.single_eq_same] at hll
    have hl0 : y.toAdd.1 l = 0 := by
      rcases eq_or_ne i l with rfl | h
      · have h6 : (1 + D.q i ^ c i) • y.toAdd.1 i = 0 := by
          rw [add_smul, one_smul]
          rw [sc_apply, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul] at hll
          exact hll
        refine eq_zero_of_nsmul (m := D.M c i) (Nat.Coprime.pow_right _ ?_) h6
        rw [Nat.coprime_comm, (D.hq i).coprime_iff_not_dvd,
          Nat.dvd_add_left (dvd_pow_self _ hi)]
        exact (D.hq i).one_lt.not_ge ∘ Nat.le_of_dvd one_pos
      · rwa [hne i h, map_zero, add_zero] at hll
    apply Multiplicative.toAdd.injective
    refine Prod.ext (funext fun k => ?_) ?_
    · rcases eq_or_ne k l with rfl | h
      · exact hl0
      · exact hne k h
    · have h7 : y.toAdd.2 + 0 = 0 := congrArg (fun z : D.A c => z.toAdd.2) hy
      rwa [add_zero] at h7

end Dat

end ABSCEN
