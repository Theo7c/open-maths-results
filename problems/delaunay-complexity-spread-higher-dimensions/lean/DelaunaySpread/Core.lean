/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

The perturbation argument, in any real inner product space.
-/
import DelaunaySpread.Statement

open Filter Topology RealInnerProductSpace

namespace DelaunaySpread

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Power function of the sphere with centre `-v`. -/
noncomputable def pw (v : E) (k : ℝ) (y : E) : ℝ := ‖y‖ ^ 2 + 2 * ⟪y, v⟫ + k

/-- Some sphere passes through `y a` and `y b`, with all the other points strictly outside. -/
def Wit (y : ι → E) (a b : ι) : Prop :=
  ∃ v k, pw v k (y a) = 0 ∧ pw v k (y b) = 0 ∧ ∀ i, i ≠ a → i ≠ b → 0 < pw v k (y i)

lemma continuous_pw (v : E) (k : ℝ) : Continuous (pw v k) := by
  unfold pw; fun_prop

lemma Wit.eventually {y : ι → E} {a b : ι} (h : Wit y a b) {l : Filter ℝ} {Y : ℝ → ι → E}
    (ha : ∀ t, Y t a = y a) (hb : ∀ t, Y t b = y b)
    (hc : ∀ i, Tendsto (fun t => Y t i) l (𝓝 (y i))) : ∀ᶠ t in l, Wit (Y t) a b := by
  obtain ⟨v, k, h1, h2, h3⟩ := h
  have : ∀ᶠ t in l, ∀ i, i ≠ a → i ≠ b → 0 < pw v k (Y t i) := by
    rw [eventually_all]
    intro i
    by_cases hi : i ≠ a ∧ i ≠ b
    · have := ((continuous_pw v k).tendsto (y i)).comp (hc i)
      filter_upwards [this.eventually (lt_mem_nhds (h3 i hi.1 hi.2))] with t ht _ _ using ht
    · exact Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hi
  filter_upwards [this] with t ht
  exact ⟨v, k, by rw [ha, h1], by rw [hb, h2], ht⟩

/-- State of the construction: the points of `A` still lie on the sphere of radius `s`. -/
structure St (x : ι → E) (r : ℝ) (e : E) (A0 P : Finset ι) (ε : ℝ) (A : Finset ι) (s : ℝ)
    (y : ι → E) : Prop where
  s0 : 0 < s
  sub : A ⊆ A0
  on : ∀ i ∈ A, y i = (s / r) • x i
  off : ∀ i ∉ A, s < ‖y i‖
  near : ∀ i, dist (y i) (x i) < ε
  U : ∀ p ∈ A, p ∈ P → ∀ q ∈ A0, q ∉ P → ⟪x p, e⟫ = ⟪x q, e⟫ → q ∈ A
  V : ∀ p ∈ P, p ∈ A0 → p ∉ A → ∀ j ∈ A, ⟪x p, e⟫ ≤ ⟪x j, e⟫
  W : ∀ p ∈ P, p ∈ A0 → p ∉ A → ∀ q ∈ A0, q ∉ P → ⟪x p, e⟫ = ⟪x q, e⟫ → Wit y p q

/-- The path along which a point `x0` of the sphere is moved: height drops by `t`, squared norm
grows by `t ^ 2`. -/
lemma exists_path {x0 e : E} {s : ℝ} (he : ‖e‖ = 1) (hx : ‖x0‖ = s)
    (hu : x0 - ⟪x0, e⟫ • e ≠ 0) :
    ∃ p : ℝ → E, Tendsto p (𝓝[>] 0) (𝓝 x0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪p t, e⟫ = ⟪x0, e⟫ - t ∧ ‖p t‖ ^ 2 = s ^ 2 + t ^ 2 := by
  set h := ⟪x0, e⟫ with hh
  set u := x0 - h • e with hudef
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪u, e⟫ = 0 := by rw [hudef, inner_sub_left, inner_smul_left, hee]; simp [hh]
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have hxs : x0 = h • e + u := by rw [hudef]; abel
  have hnorm : ∀ a b : ℝ, ‖a • e + b • u‖ ^ 2 = a ^ 2 + b ^ 2 * ‖u‖ ^ 2 := by
    intro a b
    rw [norm_add_sq_real, norm_smul, norm_smul, he, inner_smul_left, inner_smul_right,
      real_inner_comm, hue, mul_pow, mul_pow]
    simp
  have hs : s ^ 2 = h ^ 2 + ‖u‖ ^ 2 := by
    have := hnorm h 1
    rw [one_smul, ← hxs, hx] at this; linarith
  let κ : ℝ → ℝ := fun t => √(1 + 2 * h * t / ‖u‖ ^ 2)
  have hκ : Continuous κ := by unfold κ; fun_prop
  refine ⟨fun t => (h - t) • e + κ t • u, ?_, ?_⟩
  · have hc : Continuous (fun t => (h - t) • e + κ t • u) := by fun_prop
    have := hc.tendsto 0
    have h0 : (h - 0) • e + κ 0 • u = x0 := by simp [κ, ← hxs]
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + 2 * h * t / ‖u‖ ^ 2 := by
      have hc : Continuous (fun t : ℝ => 1 + 2 * h * t / ‖u‖ ^ 2) := by fun_prop
      exact (hc.tendsto 0).eventually (lt_mem_nhds (by simp))
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds] with t ht
    constructor
    · rw [inner_add_left, inner_smul_left, inner_smul_left, hee, hue]; simp
    · rw [hnorm, Real.sq_sqrt ht.le, hs]
      field_simp
      ring

/-- The sphere through a fixed point `q` of the big sphere and the moved point `p`. -/
lemma pw_formula {q e z : E} {s h t D : ℝ} :
    pw (t • e - (t ^ 2 / (2 * D)) • q) (-s ^ 2 - 2 * t * h + t ^ 2 * s ^ 2 / D) z
      = ‖z‖ ^ 2 - s ^ 2 + 2 * t * (⟪z, e⟫ - h) + t ^ 2 * ((s ^ 2 - ⟪q, z⟫) / D) := by
  unfold pw
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm q z]
  rcases eq_or_ne D 0 with rfl | hD
  · simp; ring
  · field_simp; ring

variable {x : ι → E} {r : ℝ} {e : E} {A0 P : Finset ι} {ε : ℝ} {A : Finset ι} {s : ℝ} {y : ι → E}

lemma inner_lt_of_sphere {a b : E} {s : ℝ} (ha : ‖a‖ = s) (hb : ‖b‖ = s) (hab : a ≠ b) :
    0 < s ^ 2 - ⟪a, b⟫ := by
  have h1 : 0 < ‖a - b‖ ^ 2 := by have := sub_ne_zero.2 hab; positivity
  rw [norm_sub_sq_real, ha, hb] at h1
  linarith

lemma stepP (hr : 0 < r) (he : ‖e‖ = 1) (hinj : Function.Injective x)
    (hon : ∀ i ∈ A0, ‖x i‖ = r) (S : St x r e A0 P ε A s y) {p : ι} (hpA : p ∈ A) (hpP : p ∈ P)
    (hmin : ∀ j ∈ A, ⟪x p, e⟫ ≤ ⟪x j, e⟫) : ∃ y', St x r e A0 P ε (A.erase p) s y' := by
  have hs := S.s0
  have hsr : 0 < s / r := div_pos hs hr
  have hyn : ∀ i ∈ A, ‖y i‖ = s := by
    intro i hi
    rw [S.on i hi, norm_smul, hon i (S.sub hi), Real.norm_of_nonneg hsr.le]; field_simp
  have hyi : ∀ i ∈ A, ⟪y i, e⟫ = s / r * ⟪x i, e⟫ := by
    intro i hi; rw [S.on i hi, inner_smul_left]; simp
  have hyne : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → y i ≠ y j := by
    intro i hi j hj hij h
    rw [S.on i hi, S.on j hj] at h
    exact hij (hinj (smul_right_injective E hsr.ne' h))
  -- it is enough to find a path with the new witnesses
  suffices H : ∃ f : ℝ → E, Tendsto f (𝓝[>] 0) (𝓝 (y p)) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), s < ‖f t‖) ∧
      ∀ q, q ∈ A0 → q ∉ P → ⟪x p, e⟫ = ⟪x q, e⟫ →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), Wit (Function.update y p (f t)) p q by
    obtain ⟨f, hf, hfs, hfW⟩ := H
    have hY : ∀ i, Tendsto (fun t => Function.update y p (f t) i) (𝓝[>] 0) (𝓝 (y i)) := by
      intro i
      by_cases hi : i = p
      · subst hi; simpa using hf
      · simp only [Function.update_of_ne hi]; exact tendsto_const_nhds
    have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, dist (Function.update y p (f t) i) (x i) < ε := by
      rw [eventually_all]; intro i
      exact ((hY i).dist tendsto_const_nhds).eventually (gt_mem_nhds (S.near i))
    have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q, q ∈ A0 → q ∉ P → ⟪x p, e⟫ = ⟪x q, e⟫ →
        Wit (Function.update y p (f t)) p q := by
      rw [eventually_all]; intro q
      by_cases hq : q ∈ A0 ∧ q ∉ P ∧ ⟪x p, e⟫ = ⟪x q, e⟫
      · filter_upwards [hfW q hq.1 hq.2.1 hq.2.2] with t ht _ _ _ using ht
      · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
    have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ p → b ≠ p → Wit y a b →
        Wit (Function.update y p (f t)) a b := by
      rw [eventually_all]; intro a
      rw [eventually_all]; intro b
      by_cases hq : a ≠ p ∧ b ≠ p ∧ Wit y a b
      · filter_upwards [hq.2.2.eventually (Y := fun t => Function.update y p (f t))
          (fun t => by simp [hq.1]) (fun t => by simp [hq.2.1]) hY] with t ht _ _ _ using ht
      · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
    obtain ⟨t, h0, h1, h2, h3⟩ := (hfs.and (e1.and (e2.and e3))).exists
    refine ⟨Function.update y p (f t), S.s0, (Finset.erase_subset _ _).trans S.sub, ?_, ?_, h1,
      ?_, ?_, ?_⟩
    · intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      exact S.on i (Finset.mem_of_mem_erase hi)
    · intro i hi
      by_cases hip : i = p
      · subst hip; simpa using h0
      · rw [Function.update_of_ne hip]
        exact S.off i fun h => hi (Finset.mem_erase.2 ⟨hip, h⟩)
    · intro p' hp' hp'P q hq hqP hpq
      exact Finset.mem_erase.2 ⟨fun h => hqP (h ▸ hpP),
        S.U p' (Finset.mem_of_mem_erase hp') hp'P q hq hqP hpq⟩
    · intro p' hp'P hp'0 hp'A j hj
      have hjA := Finset.mem_of_mem_erase hj
      by_cases h : p' = p
      · subst h; exact hmin j hjA
      · exact S.V p' hp'P hp'0 (fun h' => hp'A (Finset.mem_erase.2 ⟨h, h'⟩)) j hjA
    · intro p' hp'P hp'0 hp'A q hq hqP hpq
      by_cases h : p' = p
      · subst h; exact h2 q hq hqP hpq
      · exact h3 p' q h (fun h => hqP (h ▸ hpP))
          (S.W p' hp'P hp'0 (fun h' => hp'A (Finset.mem_erase.2 ⟨h, h'⟩)) q hq hqP hpq)
  by_cases hu : y p - ⟪y p, e⟫ • e = 0
  · -- the slice is a single point: nothing to be joined
    refine ⟨fun t => (1 + t) • y p, ?_, ?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => (1 + t) • y p) := by fun_prop
      have := hc.tendsto 0
      simp only [add_zero, one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      rw [norm_smul, hyn p hpA, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · intro q hq hqP hpq
      exfalso
      have hqA := S.U p hpA hpP q hq hqP hpq
      have hpq' : p ≠ q := fun h => hqP (h ▸ hpP)
      have h1 := inner_lt_of_sphere (hyn p hpA) (hyn q hqA) (hyne p hpA q hqA hpq')
      have h2 : ⟪y q, e⟫ = ⟪y p, e⟫ := by rw [hyi q hqA, hyi p hpA, hpq]
      have h3 : ⟪y p, y q⟫ = ⟪y p, e⟫ ^ 2 := by
        conv_lhs => rw [sub_eq_zero.1 hu]
        rw [real_inner_smul_left, real_inner_comm (y q) e, h2, sq]
      have h4 : ‖y p‖ ^ 2 = ⟪y p, e⟫ ^ 2 := by
        conv_lhs => rw [sub_eq_zero.1 hu]
        rw [norm_smul, he]; simp
      rw [hyn p hpA] at h4
      linarith
  · obtain ⟨f, hf, hf2⟩ := exists_path he (hyn p hpA) hu
    refine ⟨f, hf, ?_, ?_⟩
    · filter_upwards [hf2, self_mem_nhdsWithin] with t ht ht0
      have ht0 : (0 : ℝ) < t := ht0
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [ht.2]; nlinarith
    · intro q hq hqP hpq
      have hqA := S.U p hpA hpP q hq hqP hpq
      have hpq' : p ≠ q := fun h => hqP (h ▸ hpP)
      have hD0 := inner_lt_of_sphere (hyn q hqA) (hyn p hpA) (hyne q hqA p hpA hpq'.symm)
      have hD : Tendsto (fun t => s ^ 2 - ⟪y q, f t⟫) (𝓝[>] 0) (𝓝 (s ^ 2 - ⟪y q, y p⟫)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.inner hf)
      have hh : ⟪y q, e⟫ = ⟪y p, e⟫ := by rw [hyi q hqA, hyi p hpA, hpq]
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hout : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, i ∉ A →
          0 < ‖y i‖ ^ 2 - s ^ 2 + 2 * t * (⟪y i, e⟫ - ⟪y p, e⟫)
            + t ^ 2 * ((s ^ 2 - ⟪y q, y i⟫) / (s ^ 2 - ⟪y q, f t⟫)) := by
        rw [eventually_all]; intro i
        by_cases hi : i ∈ A
        · exact Eventually.of_forall fun t h => absurd hi h
        · have hlim : Tendsto (fun t => ‖y i‖ ^ 2 - s ^ 2 + 2 * t * (⟪y i, e⟫ - ⟪y p, e⟫)
            + t ^ 2 * ((s ^ 2 - ⟪y q, y i⟫) / (s ^ 2 - ⟪y q, f t⟫))) (𝓝[>] 0)
            (𝓝 (‖y i‖ ^ 2 - s ^ 2 + 2 * 0 * (⟪y i, e⟫ - ⟪y p, e⟫)
            + 0 ^ 2 * ((s ^ 2 - ⟪y q, y i⟫) / (s ^ 2 - ⟪y q, y p⟫)))) :=
            (tendsto_const_nhds.add ((tendsto_const_nhds.mul ht).mul tendsto_const_nhds)).add
              ((ht.pow 2).mul (tendsto_const_nhds.div hD hD0.ne'))
          have hpos : 0 < ‖y i‖ ^ 2 - s ^ 2 := by
            have := S.off i hi
            nlinarith
          filter_upwards [hlim.eventually (lt_mem_nhds (a := (0 : ℝ))
            (by rw [mul_zero, zero_mul, zero_pow two_ne_zero, zero_mul, add_zero, add_zero]; exact hpos))] with t h _ using h
      filter_upwards [hf2, self_mem_nhdsWithin, hD.eventually (lt_mem_nhds hD0), hout]
        with t h1 h2 h3 h4
      have h2 : (0 : ℝ) < t := h2
      refine ⟨t • e - (t ^ 2 / (2 * (s ^ 2 - ⟪y q, f t⟫))) • y q,
        -s ^ 2 - 2 * t * ⟪y p, e⟫ + t ^ 2 * s ^ 2 / (s ^ 2 - ⟪y q, f t⟫), ?_, ?_, ?_⟩
      · rw [Function.update_self, pw_formula, h1.1, h1.2, div_self h3.ne']; ring
      · rw [Function.update_of_ne hpq'.symm, pw_formula, hh, real_inner_self_eq_norm_sq,
          hyn q hqA]
        simp
      · intro i hip hiq
        rw [Function.update_of_ne hip, pw_formula]
        by_cases hi : i ∈ A
        · have h5 := inner_lt_of_sphere (hyn q hqA) (hyn i hi) (hyne q hqA i hi (Ne.symm hiq))
          have h6 : 0 ≤ ⟪y i, e⟫ - ⟪y p, e⟫ := by
            rw [hyi i hi, hyi p hpA, ← mul_sub]
            exact mul_nonneg hsr.le (sub_nonneg.2 (hmin i hi))
          rw [hyn i hi]
          have h7 : 0 < t ^ 2 * ((s ^ 2 - ⟪y q, y i⟫) / (s ^ 2 - ⟪y q, f t⟫)) := by positivity
          have h8 : 0 ≤ 2 * t * (⟪y i, e⟫ - ⟪y p, e⟫) := by positivity
          linarith
        · exact h4 i hi

lemma stepQ (hr : 0 < r) (hon : ∀ i ∈ A0, ‖x i‖ = r) (S : St x r e A0 P ε A s y) {m : ι}
    (hmA : m ∈ A) (hmin : ∀ j ∈ A, ⟪x m, e⟫ ≤ ⟪x j, e⟫)
    (hno : ∀ p ∈ A, p ∈ P → ⟪x p, e⟫ ≠ ⟪x m, e⟫) :
    ∃ s' y', St x r e A0 P ε (A.filter fun i => ⟪x i, e⟫ ≠ ⟪x m, e⟫) s' y' := by
  set A' := A.filter fun i => ⟪x i, e⟫ ≠ ⟪x m, e⟫ with hA'
  have hs := S.s0
  have hsr : 0 < s / r := div_pos hs hr
  have memA' : ∀ i, i ∈ A' ↔ i ∈ A ∧ ⟪x i, e⟫ ≠ ⟪x m, e⟫ := by intro i; simp [hA']
  let Y : ℝ → ι → E := fun t i => if i ∈ A' then ((s * (1 - t)) / r) • x i else y i
  have hY : ∀ i, Tendsto (fun t => Y t i) (𝓝[>] 0) (𝓝 (y i)) := by
    intro i
    by_cases hi : i ∈ A'
    · have hc : Continuous (fun t => ((s * (1 - t)) / r) • x i) := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero, mul_one] at this
      rw [← S.on i ((memA' i).1 hi).1] at this
      simp only [Y, ite_eq_left hi]
      exact this.mono_left nhdsWithin_le_nhds
    · simp only [Y, ite_eq_right hi]; exact tendsto_const_nhds
  have key : ∀ p ∈ P, p ∈ A0 → p ∉ A' → p ∉ A := by
    intro p hp hp0 hpA' hpA
    exact hpA' ((memA' p).2 ⟨hpA, hno p hpA hp⟩)
  have key2 : ∀ p ∈ P, p ∈ A0 → p ∉ A' → ∀ q, ⟪x p, e⟫ = ⟪x q, e⟫ → q ∉ A' := by
    intro p hp hp0 hpA' q hpq hq
    have hq := (memA' q).1 hq
    have h1 := S.V p hp hp0 (key p hp hp0 hpA') m hmA
    have h2 := hmin q hq.1
    exact hq.2 (le_antisymm (hpq ▸ h1) h2)
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, dist (Y t i) (x i) < ε := by
    rw [eventually_all]; intro i
    exact ((hY i).dist tendsto_const_nhds).eventually (gt_mem_nhds (S.near i))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b, a ∉ A' → b ∉ A' → Wit y a b → Wit (Y t) a b := by
    rw [eventually_all]; intro a
    rw [eventually_all]; intro b
    by_cases hq : a ∉ A' ∧ b ∉ A' ∧ Wit y a b
    · filter_upwards [hq.2.2.eventually (Y := Y)
        (fun t => by simp [Y, hq.1]) (fun t => by simp [Y, hq.2.1]) hY] with t ht _ _ _ using ht
    · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (gt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and self_mem_nhdsWithin))).exists
  have h4 : (0 : ℝ) < t := h4
  have hs' : s * (1 - t) < s := by nlinarith
  refine ⟨s * (1 - t), Y t, mul_pos hs (by linarith), (Finset.filter_subset _ _).trans S.sub,
    ?_, ?_, h1, ?_, ?_, ?_⟩
  · intro i hi; simp [Y, hi]
  · intro i hi
    simp only [Y, ite_eq_right hi]
    by_cases hiA : i ∈ A
    · rw [S.on i hiA, norm_smul, hon i (S.sub hiA), Real.norm_of_nonneg hsr.le]
      rwa [div_mul_cancel₀ _ hr.ne']
    · exact hs'.trans (S.off i hiA)
  · intro p hp hpP q hq hqP hpq
    have hp := (memA' p).1 hp
    exact (memA' q).2 ⟨S.U p hp.1 hpP q hq hqP hpq, hpq ▸ hp.2⟩
  · intro p hpP hp0 hpA' j hj
    exact S.V p hpP hp0 (key p hpP hp0 hpA') j ((memA' j).1 hj).1
  · intro p hpP hp0 hpA' q hq hqP hpq
    exact h2 p q hpA' (key2 p hpP hp0 hpA' q hpq)
      (S.W p hpP hp0 (key p hpP hp0 hpA') q hq hqP hpq)

lemma run (hr : 0 < r) (he : ‖e‖ = 1) (hinj : Function.Injective x)
    (hon : ∀ i ∈ A0, ‖x i‖ = r) :
    ∀ (A : Finset ι) (s : ℝ) (y : ι → E), St x r e A0 P ε A s y →
      ∃ s' y', St x r e A0 P ε ∅ s' y' := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro s y S
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨s, y, S⟩
    obtain ⟨m, hm, hmin⟩ := A.exists_min_image (fun i => ⟪x i, e⟫) hne
    by_cases h : ∃ p ∈ A, p ∈ P ∧ ⟪x p, e⟫ = ⟪x m, e⟫
    · obtain ⟨p, hpA, hpP, hpm⟩ := h
      obtain ⟨y', S'⟩ := stepP hr he hinj hon S hpA hpP (fun j hj => hpm ▸ hmin j hj)
      exact ih _ (Finset.erase_ssubset hpA) _ _ S'
    · push Not at h
      obtain ⟨s', y', S'⟩ := stepQ hr hon S hm hmin h
      refine ih _ ?_ _ _ S'
      exact Finset.filter_ssubset.2 ⟨m, hm, by simp⟩

/-- **Core.** Points on a sphere (index set `A0`) and other points strictly outside it can be
moved by less than `ε` so that every point of `P` is joined to every point of `A0` not in `P` at
the same height, by a sphere with all the other points strictly outside. -/
theorem core (hr : 0 < r) (he : ‖e‖ = 1) (hinj : Function.Injective x)
    (hon : ∀ i ∈ A0, ‖x i‖ = r) (hoff : ∀ i ∉ A0, r < ‖x i‖) (hε : 0 < ε) :
    ∃ y : ι → E, (∀ i, dist (y i) (x i) < ε) ∧
      ∀ p ∈ P, p ∈ A0 → ∀ q ∈ A0, q ∉ P → ⟪x p, e⟫ = ⟪x q, e⟫ → Wit y p q := by
  have S0 : St x r e A0 P ε A0 r x := by
    refine ⟨hr, subset_rfl, ?_, hoff, ?_, ?_, ?_, ?_⟩
    · intro i _; rw [div_self hr.ne', one_smul]
    · intro i; simpa using hε
    · intro p _ _ q hq _ _; exact hq
    · intro p _ hp hp'; exact absurd hp hp'
    · intro p _ hp hp'; exact absurd hp hp'
  obtain ⟨s, y, S⟩ := run hr he hinj hon A0 r x S0
  exact ⟨y, S.near, fun p hp hp0 q hq hqP h => S.W p hp hp0 (by simp) q hq hqP h⟩

end DelaunaySpread
