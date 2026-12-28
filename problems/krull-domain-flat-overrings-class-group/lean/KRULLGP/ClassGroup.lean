import KRULLGP.Overring

/-! The degree map identifies the divisor class group of `R = T_0` with `ℤ`. -/

universe u

namespace KRULLGP
namespace Cox
variable {k T : Type u} [Field k] [CommRing T] [IsDomain T] [Algebra k T] (D : Cox k T)

/-- A homogeneous prime `π` with `pp π` the given height-one prime. -/
noncomputable def gen (P : PrimeDivisor D.R) : T := (D.height_one (hq := P.1.isPrime) P.2).choose
theorem gen_HP (P : PrimeDivisor D.R) : D.HP (D.gen P) :=
  (D.height_one (hq := P.1.isPrime) P.2).choose_spec.1
theorem pp_gen (P : PrimeDivisor D.R) : D.pp (D.gen P) = P.1.asIdeal :=
  (D.height_one (hq := P.1.isPrime) P.2).choose_spec.2

/-- Its degree. -/
noncomputable def dgen (P : PrimeDivisor D.R) : ℤ := (D.gen_HP P).2.choose
theorem gen_mem (P : PrimeDivisor D.R) : D.gen P ∈ D.H (D.dgen P) := (D.gen_HP P).2.choose_spec

variable {D} in
/-- The prime divisor of a homogeneous prime. -/
def HP.div {p : T} (h : D.HP p) : PrimeDivisor D.R := ⟨⟨D.pp p, h.pp_prime⟩, h.height⟩

variable {D} in
theorem HP.gen_assoc {p : T} (h : D.HP p) : Associated (D.gen h.div) p :=
  (D.gen_HP _).assoc_of_pp_eq h (D.pp_gen h.div)

theorem not_unit_N {v : T} (hv : IsUnit v) : v ∉ D.N :=
  fun h => D.hN.ne_top (Ideal.eq_top_of_isUnit_mem _ h hv)
theorem not_unit_P {v : T} (hv : IsUnit v) : v ∉ D.P :=
  fun h => D.hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hv)

theorem deg_assoc {a b : T} {m n : ℤ} (ha : a ∈ D.H m) (hb : b ∈ D.H n) (h0 : a ≠ 0)
    (h : Associated a b) : m = n := by
  obtain ⟨v, rfl⟩ := h
  have hv : (v : T) ∈ D.H (n - m) := D.div_mem ha h0 (by rwa [add_sub_cancel])
  rcases lt_trichotomy (n - m) 0 with h | h | h
  · exact (D.not_unit_N v.isUnit (D.neg_mem h hv)).elim
  · omega
  · exact (D.not_unit_P v.isUnit (D.pos_mem h hv)).elim

/-- `∏ gen P ^ E P`. -/
noncomputable def mono (E : PrimeDivisor D.R →₀ ℕ) : T := E.prod fun P m => D.gen P ^ m

theorem mono_add (E F : PrimeDivisor D.R →₀ ℕ) : D.mono (E + F) = D.mono E * D.mono F :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem mono_single (P : PrimeDivisor D.R) (n : ℕ) : D.mono (Finsupp.single P n) = D.gen P ^ n :=
  Finsupp.prod_single_index (pow_zero _)

theorem mono_ne_zero (E : PrimeDivisor D.R →₀ ℕ) : D.mono E ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun P _ => pow_ne_zero _ (D.gen_HP P).1.ne_zero

/-- Degree of a divisor. -/
noncomputable def degHom : (PrimeDivisor D.R →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun P => AddMonoidHom.mulRight (D.dgen P)

theorem degHom_single (P : PrimeDivisor D.R) (n : ℤ) :
    D.degHom (Finsupp.single P n) = n * D.dgen P := by simp [degHom]

/-- Natural exponents as integers. -/
noncomputable def cst (E : PrimeDivisor D.R →₀ ℕ) : PrimeDivisor D.R →₀ ℤ :=
  E.mapRange (fun n : ℕ => (n : ℤ)) rfl
theorem cst_apply (E : PrimeDivisor D.R →₀ ℕ) (P) : D.cst E P = E P := by simp [cst]
theorem cst_add (E F : PrimeDivisor D.R →₀ ℕ) : D.cst (E + F) = D.cst E + D.cst F := by
  ext P; simp [cst_apply]
theorem cst_single (P : PrimeDivisor D.R) (n : ℕ) :
    D.cst (Finsupp.single P n) = Finsupp.single P (n : ℤ) := by simp [cst]

theorem mono_mem (E : PrimeDivisor D.R →₀ ℕ) : D.mono E ∈ D.H (D.degHom (D.cst E)) := by
  induction E using Finsupp.induction_linear with
  | zero =>
    have : D.cst 0 = 0 := by ext P; simp [cst_apply]
    rw [this, map_zero]; simpa [mono] using D.one_mem
  | add E F hE hF => rw [mono_add, cst_add, map_add]; exact D.mul_mem hE hF
  | single P n =>
    rw [cst_single, degHom_single, mono_single]
    exact D.pow_mem (D.gen_mem P) n

theorem exists_mono {n : ℤ} {z : T} (hz : z ∈ D.H n) (h0 : z ≠ 0) :
    ∃ E, Associated (D.mono E) z := by
  obtain ⟨s, hs, ha⟩ := D.primes' hz h0
  suffices h : ∃ E, Associated (D.mono E) s.prod from h.imp fun E h => h.trans ha
  clear ha
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp [mono]⟩
  | cons p s ih =>
    obtain ⟨E, hE⟩ := ih fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    have hp := hs p (Multiset.mem_cons_self _ _)
    refine ⟨Finsupp.single hp.div 1 + E, ?_⟩
    rw [mono_add, Multiset.prod_cons]
    refine Associated.mul_mul ?_ hE
    rw [mono_single, pow_one]
    exact hp.gen_assoc

theorem ord_eq (P : PrimeDivisor D.R) {p : T} (hp : D.HP p) (e : D.pp p = P.1.asIdeal) (r : D.R)
    (m : ℕ) (g : T) (hr : (r : T) = p ^ m * g) (hg : ¬ p ∣ g) : ordAt D.R P r = m := by
  obtain ⟨⟨q, hq⟩, h⟩ := P
  dsimp only at e
  subst e
  unfold ordAt
  have := hp.dvr
  have h2 := hp.addVal r m g hr hg
  exact congrArg (fun x : ℕ∞ => (x.toNat : ℤ)) h2

theorem ord_mono (E : PrimeDivisor D.R →₀ ℕ) (r : D.R) (h : Associated (D.mono E) (r : T))
    (P : PrimeDivisor D.R) : ordAt D.R P r = E P := by
  classical
  obtain ⟨v, hv⟩ := h
  have hP := D.gen_HP P
  refine D.ord_eq P hP (D.pp_gen P) r (E P) (D.mono (E.erase P) * v) ?_ ?_
  · rw [← hv, ← mul_assoc]
    congr 1
    exact (Finsupp.mul_prod_erase' E P (fun P m => D.gen P ^ m) (fun _ => pow_zero _)).symm
  · intro hd
    rw [Units.dvd_mul_right] at hd
    obtain ⟨Q, hQ, hd⟩ := (hP.1.dvd_finsetProd_iff _).1 hd
    have hPQ := hP.pp_eq_of_dvd (D.gen_HP Q) (hP.1.dvd_of_dvd_pow hd)
    rw [pp_gen, pp_gen] at hPQ
    have : P = Q := Subtype.ext (PrimeSpectrum.ext hPQ)
    subst this
    simp at hQ

theorem deg_ker : D.degHom.ker = principalDivisors D.R := by
  ext E
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    let F : PrimeDivisor D.R →₀ ℕ := E.mapRange Int.toNat rfl
    let G : PrimeDivisor D.R →₀ ℕ := E.mapRange (fun n => (-n).toNat) rfl
    have hE : E = D.cst F - D.cst G := by
      ext P
      rw [Finsupp.sub_apply, cst_apply, cst_apply]
      simp only [F, G, Finsupp.mapRange_apply]
      omega
    have hd : D.degHom (D.cst F) = D.degHom (D.cst G) := by
      rw [hE, map_sub] at h; omega
    obtain ⟨p, hp1, hp⟩ := D.deg_one
    obtain ⟨w, hw, hwd⟩ := D.avoid hp hp1 (-(D.degHom (D.cst F)))
    have hw0 : w ≠ 0 := by rintro rfl; exact hwd (dvd_zero _)
    obtain ⟨W, hW⟩ := D.exists_mono hw hw0
    have hr : D.mono F * w ∈ D.R := by
      have := D.mul_mem (D.mono_mem F) hw; rwa [add_neg_cancel] at this
    have hs : D.mono G * w ∈ D.R := by
      have := D.mul_mem (D.mono_mem G) hw; rwa [← hd, add_neg_cancel] at this
    refine ⟨⟨_, hr⟩, ⟨_, hs⟩, fun h => mul_ne_zero (D.mono_ne_zero F) hw0 (congrArg Subtype.val h),
      fun h => mul_ne_zero (D.mono_ne_zero G) hw0 (congrArg Subtype.val h), fun P => ?_⟩
    rw [D.ord_mono (F + W) ⟨_, hr⟩ (by rw [mono_add]; exact (Associated.refl _).mul_mul hW) P,
      D.ord_mono (G + W) ⟨_, hs⟩ (by rw [mono_add]; exact (Associated.refl _).mul_mul hW) P,
      hE, Finsupp.sub_apply, cst_apply, cst_apply, Finsupp.add_apply, Finsupp.add_apply]
    push_cast; ring
  · rintro ⟨r, s, hr, hs, h⟩
    obtain ⟨F, hF⟩ := D.exists_mono r.2 (D.coe_ne_zero hr)
    obtain ⟨G, hG⟩ := D.exists_mono s.2 (D.coe_ne_zero hs)
    have hE : E = D.cst F - D.cst G := by
      ext P
      rw [h, D.ord_mono F r hF, D.ord_mono G s hG, Finsupp.sub_apply, cst_apply, cst_apply]
    rw [hE, map_sub, D.deg_assoc (D.mono_mem F) r.2 (D.mono_ne_zero F) hF,
      D.deg_assoc (D.mono_mem G) s.2 (D.mono_ne_zero G) hG, sub_zero]

theorem deg_surj : Function.Surjective D.degHom := by
  intro n
  obtain ⟨p, hp1, hp⟩ := D.deg_one
  have h : D.HP p := ⟨hp, 1, hp1⟩
  refine ⟨Finsupp.single h.div n, ?_⟩
  rw [degHom_single, D.deg_assoc (D.gen_mem _) hp1 (D.gen_HP _).1.ne_zero h.gen_assoc, mul_one]

/-- `Cl(R) ≃ ℤ`. -/
theorem classGroup : Nonempty (DivisorClassGroup D.R ≃+ ℤ) :=
  ⟨(QuotientAddGroup.quotientAddEquivOfEq D.deg_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective D.degHom D.deg_surj)⟩

end Cox
end KRULLGP
