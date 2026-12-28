import IDFD.Prime

/-! The basic step: `S' = S[s_n][a/x, b/x]` with `x = 1 + s_n uᵢ`. -/

namespace IDFD
open MvPolynomial

variable {L : Type} [Field L] [Algebra ℚ L]

/-- `s_n` is transcendental over a stage-`n` ring. -/
lemma Good.indep [CharZero L] {n : ℕ} {S : Subalgebra ℚ (W L)} (h : Good n S) (f : Polynomial S)
    (hf : Polynomial.aeval (sv n : W L) f = 0) : f = 0 := by
  have hinj : Function.Injective (algebraMap S (W L)) := Subtype.val_injective
  rw [← Polynomial.map_eq_zero_iff hinj]
  have key : ∀ c : ℕ, (f.map (algebraMap S (W L))).IsRoot (io (C (C (c : L)))) := by
    intro c
    have h1 := congrArg (rh (rr L n c : P L →+* P L)) hf
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    have h2 : (rh (rr L n c : P L →+* P L)).comp (algebraMap S (W L)) = algebraMap S (W L) :=
      RingHom.ext fun w => h.fix _ w.2 c
    have h3 : rh (rr L n c : P L →+* P L) (sv n) = io (C (C (c : L))) := by
      rw [sv, rh_io, map_C]; congr 2; exact rr_eq
    rw [h2, h3] at h1
    rw [Polynomial.IsRoot, Polynomial.eval_map]; exact h1
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective (f := fun c : ℕ => io (C (C (c : L)))) ?_).mono ?_
  · intro c d hcd
    exact Nat.cast_injective (C_injective _ _ (C_injective _ _ (io_injective hcd)))
  · rintro _ ⟨c, rfl⟩; exact key c

lemma adjoin_ind {S : Subalgebra ℚ (W L)} {s c d : W L} (G : Subring (W L)) (h1 : ∀ w ∈ S, w ∈ G)
    (h2 : s ∈ G) (h3 : c ∈ G) (h4 : d ∈ G) {w : W L}
    (hw : w ∈ Algebra.adjoin ℚ ((S : Set (W L)) ∪ {s, c, d})) : w ∈ G := by
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with hw | hw | hw | hw
    · exact h1 _ hw
    · exact hw ▸ h2
    · exact hw ▸ h3
    · exact hw ▸ h4
  | algebraMap r => exact h1 _ (S.algebraMap_mem r)
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

/-- `x` is not a unit of `S'` (this replaces the valuation argument of Lemma 2(iii)). -/
lemma Good.not_unit [CharZero L] {n : ℕ} {S : Subalgebra ℚ (W L)} (h : Good n S)
    {D : Type} [CommRing D] [IsDomain D] (mk : S →+* D) {a b : W L} (ha : a ∈ S) (hb : b ∈ S)
    (hap : mk ⟨a, ha⟩ = 0) (hbp : mk ⟨b, hb⟩ = 0) (i : Fin 3)
    (hui : mk ⟨lu 1 i, h.u 1 i⟩ ≠ 0) {xi z : W L} (hxi : (1 + sv n * lu 1 i) * xi = 1)
    (hz : z ∈ Algebra.adjoin ℚ ((S : Set (W L)) ∪ {sv n, a * xi, b * xi}))
    (hxz : (1 + sv n * lu 1 i) * z = 1) : False := by
  set s : W L := sv n with hs
  set x : W L := 1 + s * lu 1 i with hx
  let π : Polynomial S →+* Polynomial D := Polynomial.mapRingHom mk
  let ui : S := ⟨lu 1 i, h.u 1 i⟩
  let q : Polynomial S := 1 + Polynomial.X * Polynomial.C ui
  let ev : Polynomial S →+* W L := (Polynomial.aeval s : Polynomial S →ₐ[S] W L)
  have evC : ∀ w : S, ev (Polynomial.C w) = w := fun w => Polynomial.aeval_C _ _
  have evX : ev Polynomial.X = s := Polynomial.aeval_X _
  have evq : ev q = x := by
    simp only [q, map_add, map_mul, map_one, evC, evX, ui, hx]
  let G : Subring (W L) :=
    { carrier := {w | ∃ (k : ℕ) (f : Polynomial S), w * x ^ k = ev f ∧ π q ^ k ∣ π f}
      one_mem' := ⟨0, 1, by simp, by simp⟩
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      neg_mem' := by
        rintro w ⟨k, f, h1, h2⟩
        exact ⟨k, -f, by rw [map_neg, ← h1, neg_mul], by rw [map_neg]; exact h2.neg_right⟩
      mul_mem' := by
        rintro w w' ⟨k, f, h1, h2⟩ ⟨k', f', h1', h2'⟩
        exact ⟨k + k', f * f', by rw [map_mul, ← h1, ← h1']; ring,
          by rw [map_mul, pow_add]; exact mul_dvd_mul h2 h2'⟩
      add_mem' := by
        rintro w w' ⟨k, f, h1, h2⟩ ⟨k', f', h1', h2'⟩
        refine ⟨k + k', f * q ^ k' + f' * q ^ k, ?_, ?_⟩
        · rw [map_add, map_mul, map_mul, map_pow, map_pow, evq, ← h1, ← h1']; ring
        · have e : π (f * q ^ k' + f' * q ^ k) = π f * π q ^ k' + π f' * π q ^ k :=
            (map_add π _ _).trans (by rw [map_mul π f, map_mul π f', map_pow, map_pow])
          rw [e]
          refine dvd_add ?_ ?_
          · rw [pow_add]; exact mul_dvd_mul h2 dvd_rfl
          · rw [pow_add, mul_comm]; exact mul_dvd_mul h2' dvd_rfl }
  have hdiv : ∀ c (hc : c ∈ S), mk ⟨c, hc⟩ = 0 → c * xi ∈ G := by
    intro c hc hcp
    refine ⟨1, Polynomial.C ⟨c, hc⟩, ?_, ?_⟩
    · rw [evC, pow_one]; linear_combination c * hxi
    · have : π (Polynomial.C ⟨c, hc⟩) = 0 := by
        simp only [π, Polynomial.coe_mapRingHom, Polynomial.map_C]
        rw [hcp, Polynomial.C_0]
      rw [this]; exact dvd_zero _
  obtain ⟨k, f, h1, g, hg⟩ : z ∈ G := by
    refine adjoin_ind G ?_ ?_ (hdiv a ha hap) (hdiv b hb hbp) hz
    · intro w hw; exact ⟨0, Polynomial.C ⟨w, hw⟩, by rw [evC, pow_zero, mul_one], by simp⟩
    · exact ⟨0, Polynomial.X, by rw [evX, pow_zero, mul_one], by simp⟩
  have h2 : q ^ k = q * f := by
    rw [← sub_eq_zero]
    apply h.indep
    change ev _ = 0
    rw [map_sub, map_pow, map_mul, evq, ← h1]
    linear_combination (-x ^ k) * hxz
  have hπq : π q = 1 + Polynomial.X * Polynomial.C (mk ui) := by
    simp [π, q]
  have hc1 : (π q).coeff 1 = mk ui := by
    rw [hπq]; simp [Polynomial.coeff_one]
  have hq0 : π q ≠ 0 := fun h0 => hui (by rw [← hc1, h0, Polynomial.coeff_zero])
  have h3 := congrArg π h2
  rw [map_pow, map_mul, hg] at h3
  have h4 : π q * g = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero k hq0)
    rw [mul_one]; linear_combination -h3
  have h5 := Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one g h4)
  exact hui (by rw [← hc1]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

theorem Good.next [CharZero L] [Algebra.IsAlgebraic ℚ L] {n : ℕ} {S : Subalgebra ℚ (W L)}
    (h : Good n S) (a b : W L) (ha : a ∈ S) (hb : b ∈ S)
    (hab : ¬ ∃ f ∈ S, ∃ g ∈ S, f * a + g * b = 1) : ∃ S', Next n a b S S' := by
  obtain ⟨i, p, hp, hap, hbp, hip⟩ := h.exists_prime ⟨a, ha⟩ ⟨b, hb⟩ (by
    rintro ⟨f, g, hfg⟩
    exact hab ⟨f, f.2, g, g.2, by simpa using congrArg Subtype.val hfg⟩)
  set s : W L := sv n with hs
  set x : W L := 1 + s * lu 1 i with hx
  have hxio : x = io (1 + C (X n) * X i) := by
    rw [hx, hs, lu_one, sv, map_add, map_mul, map_one]
  have hxu : IsUnit x := by rw [hxio]; exact isUnit_io (by simp)
  obtain ⟨xi, hxi⟩ := hxu.exists_right_inv
  have hx0 : x ≠ 0 := hxu.ne_zero
  let S' : Subalgebra ℚ (W L) := Algebra.adjoin ℚ ((S : Set (W L)) ∪ {s, a * xi, b * xi})
  have hSS : S ≤ S' := fun w hw => Algebra.subset_adjoin (Or.inl hw)
  have hsS : s ∈ S' := Algebra.subset_adjoin (Or.inr (by simp))
  have haS : a * xi ∈ S' := Algebra.subset_adjoin (Or.inr (by simp))
  have hbS : b * xi ∈ S' := Algebra.subset_adjoin (Or.inr (by simp))
  have ind : ∀ G : Subring (W L), (∀ w ∈ S, w ∈ G) → s ∈ G → a * xi ∈ G → b * xi ∈ G →
      ∀ w ∈ S', w ∈ G := fun G h1 h2 h3 h4 w hw => adjoin_ind G h1 h2 h3 h4 hw
  -- images of `xi`
  have hinv : ∀ (r : P L →ₐ[L] P L) , rh (r : P L →+* P L) s = s →
      rh (r : P L →+* P L) xi = xi := by
    intro r hr
    have h2 : rh (r : P L →+* P L) (lu 1 i) = lu 1 i := by
      rw [lu_one, rh_io, map_X]
    have h3 : rh (r : P L →+* P L) x = x := by
      rw [hx, map_add, map_one, map_mul, hr, h2]
    have h4 := congrArg (rh (r : P L →+* P L)) hxi
    rw [map_mul, h3, map_one] at h4
    exact mul_left_cancel₀ hx0 (h4.trans hxi.symm)
  have hrs : ∀ c, rh (rr L (n + 1) c : P L →+* P L) s = s := fun c => by
    rw [hs, sv, rh_io, map_C]; congr 2; exact rr_lt (Nat.lt_succ_self n)
  have hfixS : ∀ w ∈ S, ∀ c, rh (rr L (n + 1) c : P L →+* P L) w = w := by
    intro w hw c
    have h1 := rh_rh (rr L (n + 1) c : P L →+* P L) (rr L n 0 : P L →+* P L) w
    have h2 : (rr L (n + 1) c : P L →+* P L).comp (rr L n 0 : P L →+* P L) =
        (rr L n 0 : P L →+* P L) := by
      have := congrArg (fun g : P L →ₐ[L] P L => (g : P L →+* P L)) (rr_comp (K := L) n c)
      exact this
    rw [h2, h.fix w hw 0] at h1; exact h1
  have hgood : Good (n + 1) S' := by
    refine ⟨fun w hw c => ?_, fun w hw => ?_, fun l i => hSS (h.u l i), fun k hk => ?_⟩
    · have hi := hinv _ (hrs c)
      refine ind (RingHom.eqLocus (rh (rr L (n + 1) c : P L →+* P L)) (RingHom.id _))
        (fun w hw => hfixS w hw c) (hrs c) ?_ ?_ w hw
      · change rh (rr L (n + 1) c : P L →+* P L) (a * xi) = a * xi
        rw [map_mul, hi, hfixS a ha c]
      · change rh (rr L (n + 1) c : P L →+* P L) (b * xi) = b * xi
        rw [map_mul, hi, hfixS b hb c]
    · have hphx : ph xi = 1 := by
        have h1 := congrArg ph hxi
        rw [map_mul, hxio, ph_io] at h1
        simpa using h1
      have key : w ∈ (qq (L := L)).range.comap ph := by
        refine ind _ ?_ ?_ ?_ ?_ w hw
        · intro w hw; obtain ⟨p, hp⟩ := h.rat w hw; exact ⟨p, hp.symm⟩
        · exact ⟨X n, by rw [hs, sv, ph_io]; simp [qq]⟩
        · obtain ⟨p, hp⟩ := h.rat a ha; exact ⟨p, by rw [map_mul, hphx, mul_one, hp]⟩
        · obtain ⟨p, hp⟩ := h.rat b hb; exact ⟨p, by rw [map_mul, hphx, mul_one, hp]⟩
      obtain ⟨p, hp⟩ := key
      exact ⟨p, hp.symm⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hSS (h.s k hk)
      · exact hsS
  -- the retraction `S' → S`
  have hrs0 : rh (rr L n 0 : P L →+* P L) s = 0 := by
    rw [hs, sv, rh_io, map_C]
    have : (rr L n 0 : P L →+* P L) (X n) = 0 := rr_ge le_rfl
    rw [this]; simp
  have hrxi : rh (rr L n 0 : P L →+* P L) xi = 1 := by
    have h4 := congrArg (rh (rr L n 0 : P L →+* P L)) hxi
    rw [map_mul, hx, map_add, map_one, map_mul, hrs0, zero_mul, add_zero, one_mul] at h4
    exact h4
  have hret : ∀ w ∈ S', rh (rr L n 0 : P L →+* P L) w ∈ S := by
    intro w hw
    refine ind (S.toSubring.comap (rh (rr L n 0 : P L →+* P L))) ?_ ?_ ?_ ?_ w hw
    · intro w hw; change _ ∈ S; rw [h.fix w hw 0]; exact hw
    · change _ ∈ S; rw [hrs0]; exact zero_mem S
    · change _ ∈ S; rw [map_mul, hrxi, h.fix a ha 0, mul_one]; exact ha
    · change _ ∈ S; rw [map_mul, hrxi, h.fix b hb 0, mul_one]; exact hb
  have hrefl : ∀ y ∈ S, (∃ z ∈ S', y * z = 1) → ∃ z ∈ S, y * z = 1 := by
    rintro y hy ⟨z, hz, hyz⟩
    refine ⟨_, hret z hz, ?_⟩
    have := congrArg (rh (rr L n 0 : P L →+* P L)) hyz
    rwa [map_mul, h.fix y hy 0, map_one] at this
  have hxS : x ∈ S' := add_mem (one_mem _) (mul_mem hsS (hSS (h.u 1 i)))
  -- `x` is not a unit of `S'`
  have hxn : ¬ ∃ z ∈ S', x * z = 1 := by
    rintro ⟨z, hz, hxz⟩
    exact h.not_unit (Ideal.Quotient.mk p) ha hb (Ideal.Quotient.eq_zero_iff_mem.2 hap)
      (Ideal.Quotient.eq_zero_iff_mem.2 hbp) i
      (fun h0 => hip (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxi hz hxz
  refine ⟨S', hSS, hgood, hrefl, fun _ _ _ => ⟨x, hxS, _, haS, _, hbS, ?_, ?_, hxn, ?_⟩⟩
  · linear_combination (-a) * hxi
  · linear_combination (-b) * hxi
  · rintro ⟨z, hz, h1⟩
    have h2 := congrArg (rh (rr L n 0 : P L →+* P L)) h1
    rw [map_mul, map_mul, hrxi, h.fix a ha 0, mul_one, map_one] at h2
    exact hab ⟨_, hret z hz, 0, zero_mem S, by rw [zero_mul, add_zero, mul_comm]; exact h2⟩

end IDFD
