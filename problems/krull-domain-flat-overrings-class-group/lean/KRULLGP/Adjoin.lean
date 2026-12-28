import Mathlib

/-! One step, done for a whole family at once: `Adj u = T[x_i, y_i] / (x_i y_i - u_i)`. -/

universe u v w

namespace KRULLGP
open MvPolynomial

variable {T : Type u} [CommRing T] {I : Type v} (u : I → T)

/-- The relations `x_i y_i = u_i`. -/
noncomputable def relIdeal : Ideal (MvPolynomial (I ⊕ I) T) :=
  Ideal.span (Set.range fun i => X (Sum.inl i) * X (Sum.inr i) - C (u i))

/-- `T[x_i, y_i] / (x_i y_i - u_i)`. -/
def Adj : Type (max u v) := MvPolynomial (I ⊕ I) T ⧸ relIdeal u

noncomputable instance : CommRing (Adj u) := inferInstanceAs (CommRing (_ ⧸ relIdeal u))

namespace Adj

noncomputable def c : T →+* Adj u := (Ideal.Quotient.mk (relIdeal u)).comp C
noncomputable def x (i : I) : Adj u := Ideal.Quotient.mk (relIdeal u) (X (Sum.inl i))
noncomputable def y (i : I) : Adj u := Ideal.Quotient.mk (relIdeal u) (X (Sum.inr i))

theorem xy (i : I) : x u i * y u i = c u (u i) := by
  refine (Ideal.Quotient.eq (I := relIdeal u)).2 ?_
  exact Ideal.subset_span ⟨i, rfl⟩

variable {S : Type w} [CommRing S]

noncomputable def lift (f : T →+* S) (a b : I → S) (h : ∀ i, a i * b i = f (u i)) : Adj u →+* S :=
  Ideal.Quotient.lift (relIdeal u) (eval₂Hom f (Sum.elim a b)) (by
    intro z hz
    have : relIdeal u ≤ RingHom.ker (eval₂Hom f (Sum.elim a b)) := by
      rw [relIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, h]
    exact this hz)

variable {u}
@[simp] theorem lift_c (f : T →+* S) (a b : I → S) (h) (t : T) : lift u f a b h (c u t) = f t := by
  change eval₂Hom f (Sum.elim a b) (C t) = _; simp
@[simp] theorem lift_x (f : T →+* S) (a b : I → S) (h) (i : I) : lift u f a b h (x u i) = a i := by
  change eval₂Hom f (Sum.elim a b) (X (Sum.inl i)) = _; simp
@[simp] theorem lift_y (f : T →+* S) (a b : I → S) (h) (i : I) : lift u f a b h (y u i) = b i := by
  change eval₂Hom f (Sum.elim a b) (X (Sum.inr i)) = _; simp

theorem induction {P : Adj u → Prop} (hc : ∀ t, P (c u t)) (ha : ∀ f g, P f → P g → P (f + g))
    (hx : ∀ f i, P f → P (f * x u i)) (hy : ∀ f i, P f → P (f * y u i)) (f : Adj u) : P f := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective (I := relIdeal u) f
  induction F using MvPolynomial.induction_on with
  | C t => exact hc t
  | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    rcases i with i | i
    · exact hx _ i hp
    · exact hy _ i hp

theorem hom_ext {f g : Adj u →+* S} (hc : ∀ t, f (c u t) = g (c u t))
    (hx : ∀ i, f (x u i) = g (x u i)) (hy : ∀ i, f (y u i) = g (y u i)) : f = g := by
  ext z
  induction z using induction with
  | hc t => exact hc t
  | ha p q hp hq => rw [map_add, map_add, hp, hq]
  | hx p i hp => rw [map_mul, map_mul, hp, hx]
  | hy p i hp => rw [map_mul, map_mul, hp, hy]

variable (u)

/-- The monomial `x^(α⁺) y^(α⁻)`. -/
noncomputable def mon (α : I →₀ ℤ) : Adj u := α.prod fun i n => x u i ^ n.toNat * y u i ^ (-n).toNat
/-- `u^(α⁻)`. -/
noncomputable def uu (α : I →₀ ℤ) : T := α.prod fun i n => u i ^ (-n).toNat

theorem mon_split (α : I →₀ ℤ) (j : I) :
    mon u α = x u j ^ (α j).toNat * y u j ^ (-(α j)).toNat * mon u (α.erase j) := by
  unfold mon
  rw [Finsupp.mul_prod_erase' α j (fun i n => x u i ^ n.toNat * y u i ^ (-n).toNat)
    (fun i => by simp)]

theorem erase_add_single (α : I →₀ ℤ) (j : I) (n : ℤ) :
    (α + Finsupp.single j n).erase j = α.erase j := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [Finsupp.erase_ne h, h]

theorem mon_mul_x (α : I →₀ ℤ) (j : I) :
    ∃ t, mon u α * x u j = c u t * mon u (α + Finsupp.single j 1) := by
  rw [mon_split u α j, mon_split u (α + _) j, erase_add_single]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rcases le_or_gt 0 (α j) with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨1, ?_⟩
    rw [hn, show ((n : ℤ) + 1).toNat = n + 1 by omega, show (-(n : ℤ)).toNat = 0 by omega,
      show (-((n : ℤ) + 1)).toNat = 0 by omega, Int.toNat_natCast, map_one]
    ring
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, α j = -(n + 1 : ℤ) := ⟨(-(α j) - 1).toNat, by omega⟩
    refine ⟨u j, ?_⟩
    rw [hn, ← xy, show (-(n + 1 : ℤ)).toNat = 0 by omega, show (-(-(n + 1 : ℤ))).toNat = n + 1 by omega,
      show (-(n + 1 : ℤ) + 1).toNat = 0 by omega, show (-(-(n + 1 : ℤ) + 1)).toNat = n by omega]
    ring

theorem mon_mul_y (α : I →₀ ℤ) (j : I) :
    ∃ t, mon u α * y u j = c u t * mon u (α + Finsupp.single j (-1)) := by
  rw [mon_split u α j, mon_split u (α + _) j, erase_add_single]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rcases le_or_gt (α j) 0 with h | h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, α j = -(n : ℤ) := ⟨(-(α j)).toNat, by omega⟩
    refine ⟨1, ?_⟩
    rw [hn, show (-(n : ℤ)).toNat = 0 by omega, show (-(-(n : ℤ))).toNat = n by omega,
      show (-(n : ℤ) + -1).toNat = 0 by omega, show (-(-(n : ℤ) + -1)).toNat = n + 1 by omega, map_one]
    ring
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, α j = (n + 1 : ℤ) := ⟨((α j) - 1).toNat, by omega⟩
    refine ⟨u j, ?_⟩
    rw [hn, ← xy, show ((n + 1 : ℤ)).toNat = n + 1 by omega, show (-((n + 1 : ℤ))).toNat = 0 by omega,
      show ((n + 1 : ℤ) + -1).toNat = n by omega, show (-((n + 1 : ℤ) + -1)).toNat = 0 by omega]
    ring

theorem exists_sum (f : Adj u) :
    ∃ g : (I →₀ ℤ) →₀ T, f = g.sum fun α t => c u t * mon u α := by
  classical
  have hadd : ∀ g h : (I →₀ ℤ) →₀ T, (g + h).sum (fun α t => c u t * mon u α) =
      g.sum (fun α t => c u t * mon u α) + h.sum (fun α t => c u t * mon u α) := fun g h =>
    Finsupp.sum_add_index' (by simp) (by intros; rw [map_add, add_mul])
  have hsum : ∀ (z : Adj u) (_ : ∀ α, ∃ t β, mon u α * z = c u t * mon u β)
      (g : (I →₀ ℤ) →₀ T), ∃ h : (I →₀ ℤ) →₀ T,
      (g.sum fun α t => c u t * mon u α) * z = h.sum fun α t => c u t * mon u α := by
    intro z hz g
    induction g using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add g g' hg hg' =>
      obtain ⟨h, hh⟩ := hg; obtain ⟨h', hh'⟩ := hg'
      exact ⟨h + h', by rw [hadd, hadd, add_mul, hh, hh']⟩
    | single α t =>
      obtain ⟨s, β, h⟩ := hz α
      refine ⟨Finsupp.single β (t * s), ?_⟩
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_assoc, h,
        map_mul, mul_assoc]
  induction f using induction with
  | hc t => exact ⟨Finsupp.single 0 t, by rw [Finsupp.sum_single_index (by simp)]; simp [mon]⟩
  | ha p q hp hq =>
    obtain ⟨g, hg⟩ := hp; obtain ⟨h, hh⟩ := hq
    exact ⟨g + h, by rw [hadd, ← hg, ← hh]⟩
  | hx p i hp =>
    obtain ⟨g, rfl⟩ := hp
    exact hsum _ (fun α => (mon_mul_x u α i).imp fun t ht => ⟨_, ht⟩) g
  | hy p i hp =>
    obtain ⟨g, rfl⟩ := hp
    exact hsum _ (fun α => (mon_mul_y u α i).imp fun t ht => ⟨_, ht⟩) g

/-- The Laurent polynomial ring `T[x_i^{±1}]`. -/
abbrev Lau (T : Type u) [CommRing T] (I : Type v) := AddMonoidAlgebra T (I →₀ ℤ)

/-- `x_i ↦ x_i`, `y_i ↦ u_i / x_i`. -/
noncomputable def ι : Adj u →+* Lau T I :=
  lift u AddMonoidAlgebra.singleZeroRingHom
    (fun i => .single (Finsupp.single i 1) 1) (fun i => .single (Finsupp.single i (-1)) (u i))
    (fun i => by
      rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add]; simp)

theorem ι_c (t : T) : ι u (c u t) = .single 0 t := by simp [ι]
theorem ι_x (i : I) : ι u (x u i) = .single (Finsupp.single i 1) 1 := by simp [ι]
theorem ι_y (i : I) : ι u (y u i) = .single (Finsupp.single i (-1)) (u i) := by simp [ι]

theorem ι_mon (α : I →₀ ℤ) : ι u (mon u α) = .single α (uu u α) := by
  classical
  induction α using Finsupp.induction with
  | zero => simp [mon, uu, AddMonoidAlgebra.one_def]
  | single_add i n α hi hn ih =>
    have hd : Disjoint (Finsupp.single i n).support α.support :=
      Finset.disjoint_of_subset_left Finsupp.support_single_subset (by simpa using hi)
    unfold mon uu at *
    rw [Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_add_index_of_disjoint hd, map_mul, ih,
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), map_mul, map_pow,
      map_pow, ι_x, ι_y, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    congr 1
    · congr 1
      rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add]
      congr 1; simp; omega
    · simp

/-- Normal form together with the coefficients of its image under `ι`. -/
theorem exists_normal (f : Adj u) : ∃ g : (I →₀ ℤ) →₀ T,
    f = (g.sum fun α t => c u t * mon u α) ∧ ∀ α, (ι u f).coeff α = g α * uu u α := by
  classical
  obtain ⟨g, rfl⟩ := exists_sum u f
  refine ⟨g, rfl, fun α => ?_⟩
  rw [Finsupp.sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [map_mul, ι_c, ι_mon, AddMonoidAlgebra.single_mul_single, zero_add,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' g.support α]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

end Adj
end KRULLGP
