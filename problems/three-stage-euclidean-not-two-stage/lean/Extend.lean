import Steps

/-! The two kinds of extension step, and the obstruction that survives both. -/

open Polynomial

namespace ThreeStageEuclidean

variable {K : Type} [Field K] {L : Subfield K}

/-- `V` contains `D`. -/
def Over (D : Subring K) (V : ValuationSubring K) : Prop := ∀ c ∈ D, V.valuation c ≤ 1

/-- `x` lies in every valuation ring containing `D`. -/
def AA (D : Subring K) (x : K) : Prop := ∀ V, Over D V → V.valuation x ≤ 1

/-- `D` with two elements adjoined. -/
def adj (D : Subring K) (t u : K) : Subring K := Subring.closure (insert t (insert u (D : Set K)))

lemma le_adj (D : Subring K) (t u : K) : D ≤ adj D t u :=
  fun _ hc => Subring.subset_closure (Or.inr (Or.inr hc))
lemma left_adj (D : Subring K) (t u : K) : t ∈ adj D t u := Subring.subset_closure (Or.inl rfl)
lemma right_adj (D : Subring K) (t u : K) : u ∈ adj D t u :=
  Subring.subset_closure (Or.inr (Or.inl rfl))

lemma adj_le {D S : Subring K} {t u : K} (h : D ≤ S) (ht : t ∈ S) (hu : u ∈ S) :
    adj D t u ≤ S := by
  refine Subring.closure_le.2 ?_
  rintro c (rfl | rfl | hc)
  exacts [ht, hu, h hc]

lemma over_adj {D : Subring K} {V : ValuationSubring K} {t u : K} (h : Over D V)
    (ht : V.valuation t ≤ 1) (hu : V.valuation u ≤ 1) : Over (adj D t u) V := by
  have : adj D t u ≤ V.toSubring :=
    adj_le (fun c hc => (V.valuation_le_one_iff _).1 (h c hc)) ((V.valuation_le_one_iff _).1 ht)
      ((V.valuation_le_one_iff _).1 hu)
  exact fun c hc => (V.valuation_le_one_iff _).2 (this hc)

/-- The obstruction: `V` contains `D`, `y` vanishes in the residue field, `z` does not, and no
common divisor `x` of `y` and `z` is congruent to `z`. -/
structure Obs (D : Subring K) (L : Subfield K) (V : ValuationSubring K) (y z : K) : Prop where
  ov : Over D V
  hy : y ∈ D
  hz : z ∈ D
  y0 : y ≠ 0
  vy : V.valuation y < 1
  vz : V.valuation z = 1
  no : ∀ x, x ∈ L → x ≠ 0 → AA D x → AA D (y / x) → AA D (z / x) → ¬ V.valuation (x - z) < 1

lemma Obs.z0 {D : Subring K} {V : ValuationSubring K} {y z : K} (h : Obs D L V y z) : z ≠ 0 := by
  rintro rfl; simpa using h.vz

/-- If `x` is close to a `V`-unit `z` then `x` is a `V`-unit. -/
lemma close_unit {V : ValuationSubring K} {x z : K} (hz : V.valuation z = 1)
    (h : V.valuation (x - z) < 1) : V.valuation x = 1 := by
  rw [← hz] at h ⊢
  have := V.valuation.map_add_eq_of_lt_left h
  simpa using this

/-! ### 1. Adjoining `t` and `r / (b + t r)` -/

lemma Gauss.over {D : Subring K} {V W : ValuationSubring K} {t : K} (h : Gauss L V W t)
    (hDL : ∀ c ∈ D, c ∈ L) (hV : Over D V) : Over D W :=
  fun c hc => (h.1 c (hDL c hc)).2 (hV c hc)

/-- `u` is integral for every extension of a valuation ring over `D` in which `t` is generic. -/
def Bdd (D : Subring K) (L : Subfield K) (t u : K) : Prop :=
  ∀ V W, Over D V → Gauss L V W t → W.valuation u ≤ 1

lemma bdd_T {D : Subring K} {t : K} (hDL : ∀ c ∈ D, c ∈ L) {r b : K} (hr : r ∈ D) (hb : b ∈ D) :
    Bdd D L t (r / (b + t * r)) := by
  intro V W _ h
  rw [map_div₀]
  exact div_le_one_of_le₀ (h.lin (hDL b hb) (hDL r hr)).2 zero_le

lemma bdd_F {D : Subring K} {t : K} (hDL : ∀ c ∈ D, c ∈ L) {b : K} (hb : b ∈ D) :
    Bdd D L t (b / (0 + t * 1)) := by
  intro V W hV h
  rw [zero_add, mul_one, map_div₀, h.t, div_one]
  exact h.over hDL hV b hb

lemma AA_T {D : Subring K} {t : K} (ht : Transcendental L t)
    (hDL : ∀ c ∈ D, c ∈ L) {r b e : K} (he : Bdd D L t (e / (b + t * r))) {x : K} (hx : x ∈ L)
    (h : AA (adj D t (e / (b + t * r))) x) : AA D x := by
  intro V hV
  obtain ⟨W, hW⟩ := exists_gauss V ht
  exact (hW.1 x hx).1 (h W (over_adj (hW.over hDL hV) hW.t.le (he V W hV hW)))

lemma obs_T {D : Subring K} {V W : ValuationSubring K} {t : K} (ht : Transcendental L t)
    {L' : Subfield K} (hL' : ∀ x ∈ L', Rat L t x)
    (hDL : ∀ c ∈ D, c ∈ L) {r b e y z : K} (hr : r ∈ D) (hb : b ∈ D)
    (heD : e ∈ D) (he : Bdd D L t (e / (b + t * r))) (hrb : r ≠ 0 ∨ b ≠ 0)
    (hle : r ≠ 0 → V.valuation b ≤ V.valuation r)
    (ho : Obs D L V y z) (hW : Gauss L V W t) :
    Obs (adj D t (e / (b + t * r))) L' W y z := by
  have hyL := hDL y ho.hy
  have hzL := hDL z ho.hz
  have hrL := hDL r hr
  have hbL := hDL b hb
  refine ⟨over_adj (hW.over hDL ho.ov) hW.t.le (he V W ho.ov hW), le_adj _ _ _ ho.hy, le_adj _ _ _ ho.hz, ho.y0,
    (hW.lt hyL).2 ho.vy, (hW.eq hzL).2 ho.vz, ?_⟩
  intro x hx x0 h1 h2 h3 hlt
  have hWz := (hW.eq hzL).2 ho.vz
  have hWx := close_unit hWz hlt
  -- it is enough to show that `x` already lies in `L`
  suffices hxL : x ∈ L by
    refine ho.no x hxL x0 (AA_T ht hDL he hxL h1) (AA_T ht hDL he (L.div_mem hyL hxL) h2)
      (AA_T ht hDL he (L.div_mem hzL hxL) h3) ?_
    exact (hW.lt (L.sub_mem hxL hzL)).1 hlt
  let r' : L := ⟨r, hrL⟩
  let b' : L := ⟨b, hbL⟩
  let d : L[X] := C r' * X + C b'
  have hdt : aeval t d = b + t * r := by
    simp only [d, map_add, map_mul, aeval_C, aeval_X]
    change r * t + b = b + t * r
    ring
  have hd : IsUnit d ∨ Prime d := by
    by_cases h0 : r = 0
    · left
      have hb0 : b' ≠ 0 := fun h => (hrb.resolve_left (not_not.2 h0)) (congrArg Subtype.val h)
      have hr0 : r' = 0 := Subtype.ext h0
      simp only [d, hr0, C_0, zero_mul, zero_add]
      exact isUnit_C.2 hb0.isUnit
    · right
      have hr0 : r' ≠ 0 := fun h => h0 (congrArg Subtype.val h)
      exact (irreducible_of_degree_eq_one (degree_linear hr0)).prime
  obtain ⟨k, c, hc, c0, hxc⟩ := unit_form ht hd x0 (hL' x hx) (by
    intro U hU hUd
    rw [hdt] at hUd
    have hUD : Over (adj D t (e / (b + t * r))) U := by
      have hcst : ∀ c ∈ L, U.valuation c ≤ 1 := fun c hc => by
        rcases eq_or_ne c 0 with rfl | h0
        · simp
        · exact (const_unit hU hc h0).le
      refine over_adj (fun c hc => hcst c (hDL c hc)) (by simpa using hU X) ?_
      rw [map_div₀, hUd, div_one]
      exact hcst e (hDL e heD)
    have h5 := h2 U hUD
    rw [map_div₀, const_unit hU hyL ho.y0] at h5
    refine le_antisymm (h1 U hUD) ?_
    by_contra hn
    push Not at hn
    exact absurd h5 (not_le.2 (by
      rw [one_div]
      exact (one_lt_inv₀ (zero_lt_iff.2 (by simpa using x0))).2 hn)))
  rw [hdt] at hxc
  by_cases h0 : r = 0
  · subst h0
    rw [mul_zero, add_zero] at hxc
    rcases hxc with rfl | rfl
    · exact L.mul_mem hc (pow_mem hbL k)
    · exact L.mul_mem hc (L.inv_mem (pow_mem hbL k))
  have hvr : V.valuation (b / r) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hle h0) zero_le
  have hβ : b / r ∈ L := L.div_mem hbL hrL
  have hdr : b + t * r = r * (b / r + t) := by field_simp
  have hv1 := hW.var hβ hvr
  have hz1 := ho.vz
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, inv_one, mul_one, or_self] at hxc
    rwa [hxc]
  exfalso
  have hXdeg : ∀ e : IsLocalRing.ResidueField (OO L V), natDegree ((C e + X) ^ k) = k := by
    intro e; rw [natDegree_pow, add_comm, natDegree_X_add_C, mul_one]
  rcases hxc with hxc | hxc
  · have hxc' : x = (c * r ^ k) * (b / r + t) ^ k := by rw [hxc, hdr, mul_pow]; ring
    have hcL : c * r ^ k ∈ L := L.mul_mem hc (pow_mem hrL k)
    have hc1 : V.valuation (c * r ^ k) = 1 := by
      rw [← hW.eq hcL]
      rw [hxc', map_mul, map_pow, hv1, one_pow, mul_one] at hWx
      exact hWx
    have h5 := (hW.2.2 (C (mk V _ hcL hc1.le) * (C (mk V _ hβ hvr) + X) ^ k
      - C (mk V z hzL hz1.le))).1 (by
        simp only [map_sub, map_mul, map_pow, map_add, ev_mk, ev_X]
        rwa [← hxc'])
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      map_C, map_X] at h5
    have h6 := congrArg natDegree (sub_eq_zero.1 h5)
    rw [natDegree_C_mul (res_ne hcL hc1), hXdeg, natDegree_C] at h6
    omega
  · have hcL : c * (r ^ k)⁻¹ ∈ L := L.mul_mem hc (L.inv_mem (pow_mem hrL k))
    have hxc' : x = (c * (r ^ k)⁻¹) * ((b / r + t) ^ k)⁻¹ := by
      rw [hxc, hdr, mul_pow, mul_inv]; ring
    have hc1 : V.valuation (c * (r ^ k)⁻¹) = 1 := by
      rw [← hW.eq hcL]
      rw [hxc', map_mul, map_inv₀ _ (_ ^ _), map_pow, hv1, one_pow, inv_one, mul_one] at hWx
      exact hWx
    have hne : b / r + t ≠ 0 := by intro h; rw [h] at hv1; simp at hv1
    have h5 := (hW.2.2 (C (mk V _ hcL hc1.le) -
      C (mk V z hzL hz1.le) * (C (mk V _ hβ hvr) + X) ^ k)).1 (by
        simp only [map_sub, map_mul, map_pow, map_add, ev_mk, ev_X]
        rw [show c * (r ^ k)⁻¹ - z * (b / r + t) ^ k = (x - z) * (b / r + t) ^ k by
          rw [hxc', sub_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), mul_one]]
        rwa [map_mul, map_pow, hv1, one_pow, mul_one])
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      map_C, map_X] at h5
    have h6 := congrArg natDegree (sub_eq_zero.1 h5)
    rw [natDegree_C_mul (res_ne hzL hz1), hXdeg, natDegree_C] at h6
    omega

/-! ### 2. Factoring `b = t * (b / t)` -/

lemma obs_F {D : Subring K} {V : ValuationSubring K} {t : K} (ht : Transcendental L t)
    {L' : Subfield K} (hL' : ∀ x ∈ L', Rat L t x)
    (hDL : ∀ c ∈ D, c ∈ L) {b : K} (hb : b ∈ D) (b0 : b ≠ 0) (hV : Over D V)
    (hVb : V.valuation b < 1) :
    (∃ W, Over (adj D t (b / t)) W ∧ W.valuation (b / t) < 1) ∧
      ∃ W, Obs (adj D t (b / t)) L' W t (b / t) := by
  have hbL := hDL b hb
  have t0 : t ≠ 0 := by rintro rfl; exact ht (isAlgebraic_zero)
  obtain ⟨W₂, h₂⟩ := exists_gauss V ht
  have hW₂b : W₂.valuation (b / t) < 1 := by
    rw [map_div₀, h₂.t, div_one]; exact (h₂.lt hbL).2 hVb
  have hO₂ : Over (adj D t (b / t)) W₂ := over_adj (h₂.over hDL hV) h₂.t.le hW₂b.le
  have hs : Transcendental L (b / t) := by
    intro halg
    apply ht
    have : t = b * (b / t)⁻¹ := by field_simp
    rw [this]
    exact (isAlgebraic_algebraMap (⟨b, hbL⟩ : L)).mul halg.inv
  obtain ⟨W, h⟩ := exists_gauss V hs
  have hWt : W.valuation t < 1 := by
    have : t = b / (b / t) := by field_simp
    rw [this, map_div₀, h.t, div_one]; exact (h.lt hbL).2 hVb
  have hO : Over (adj D t (b / t)) W := over_adj (h.over hDL hV) hWt.le h.t.le
  refine ⟨⟨W₂, hO₂, hW₂b⟩, W, hO, left_adj _ _ _, right_adj _ _ _, t0, hWt, h.t, ?_⟩
  intro x hx x0 h1 h2 h3 hlt
  have hWx := close_unit h.t hlt
  obtain ⟨k, c, hc, c0, hxc⟩ := unit_form ht (Or.inr prime_X) x0 (hL' x hx) (by
    intro U hU hUd
    rw [aeval_X] at hUd
    have hUD : Over (adj D t (b / t)) U := by
      have hcst : ∀ c ∈ L, U.valuation c ≤ 1 := fun c hc => by
        rcases eq_or_ne c 0 with rfl | h0
        · simp
        · exact (const_unit hU hc h0).le
      refine over_adj (fun c hc => hcst c (hDL c hc)) hUd.le ?_
      rw [map_div₀, hUd, div_one]
      exact hcst b hbL
    have h5 := h2 U hUD
    rw [map_div₀, hUd] at h5
    refine le_antisymm (h1 U hUD) ?_
    by_contra hn
    push Not at hn
    exact absurd h5 (not_le.2 (by
      rw [one_div]
      exact (one_lt_inv₀ (zero_lt_iff.2 (by simpa using x0))).2 hn)))
  rw [aeval_X] at hxc
  rcases hxc with hxc | hxc
  · -- `x = c b^k / s^k` with `s = b / t`
    have hcL : c * b ^ k ∈ L := L.mul_mem hc (pow_mem hbL k)
    have hxs : x * (b / t) ^ k = c * b ^ k := by rw [hxc, div_pow]; field_simp
    have hc1 : V.valuation (c * b ^ k) = 1 := by
      rw [← h.eq hcL, ← hxs, map_mul, map_pow, h.t, one_pow, mul_one, hWx]
    have h5 := (h.2.2 (C (mk V _ hcL hc1.le) - X * X ^ k)).1 (by
        simp only [map_sub, map_mul, map_pow, ev_mk, ev_X]
        rw [← hxs, ← sub_mul, map_mul, map_pow, h.t, one_pow, mul_one]
        exact hlt)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X] at h5
    have h6 := congrArg natDegree (sub_eq_zero.1 h5)
    rw [← pow_succ', natDegree_C, natDegree_X_pow] at h6
    omega
  · have hcL : c * (b ^ k)⁻¹ ∈ L := L.mul_mem hc (L.inv_mem (pow_mem hbL k))
    have hxs : x = c * (b ^ k)⁻¹ * (b / t) ^ k := by rw [hxc, div_pow]; field_simp
    have hc1 : V.valuation (c * (b ^ k)⁻¹) = 1 := by
      rw [← h.eq hcL]
      rw [hxs, map_mul, map_pow, h.t, one_pow, mul_one] at hWx
      exact hWx
    have h5 := (h.2.2 (C (mk V _ hcL hc1.le) * X ^ k - X)).1 (by
        simp only [map_sub, map_mul, map_pow, ev_mk, ev_X]
        rw [← hxs]; exact hlt)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X] at h5
    have h6 := congrArg natDegree (sub_eq_zero.1 h5)
    rw [natDegree_C_mul (res_ne hcL hc1), natDegree_X_pow, natDegree_X] at h6
    subst h6
    -- now `x = c' s`; use the valuation in which `t` is a unit
    have h7 := h2 W₂ hO₂
    rw [hxs, pow_one, pow_one, map_div₀, map_mul, h₂.t] at h7
    rw [pow_one] at hcL hc1
    rw [(h₂.eq hcL).2 hc1, one_mul, one_div] at h7
    refine absurd h7 (not_le.2 ((one_lt_inv₀ (zero_lt_iff.2 ?_)).2 hW₂b))
    simpa using ⟨b0, t0⟩

end ThreeStageEuclidean
