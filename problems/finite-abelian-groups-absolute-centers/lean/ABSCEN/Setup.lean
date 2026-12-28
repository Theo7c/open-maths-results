import ABSCEN.Arith
import ABSCEN.Elem
import ABSCEN.Semi

/-! The concrete groups. `D : Dat` fixes `G = ∏ ZMod (q i ^ a i)` and the auxiliary primes and roots
of unity; `c ≤ a` is the type of a subgroup of `G`. -/

namespace ABSCEN

open Finset

/-- The largest `a j` over the places `j` with the same prime and `c j ≠ 0` (0 if `c i = 0`). -/
def hh {m : ℕ} (q a c : Fin m → ℕ) (i : Fin m) : ℕ :=
  if c i = 0 then 0 else ({j | q j = q i ∧ c j ≠ 0} : Finset (Fin m)).sup a

section hh
variable {m : ℕ} {q a c : Fin m → ℕ}

theorem hh_congr {i j : Fin m} (hij : q j = q i) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    hh q a c j = hh q a c i := by
  simp [hh, hi, hj, hij]

theorem le_hh {i : Fin m} (hi : c i ≠ 0) : a i ≤ hh q a c i := by
  rw [hh, ite_eq_right hi]
  exact le_sup (f := a) (mem_filter.mpr ⟨mem_univ _, rfl, hi⟩)

theorem hh_le (hc : ∀ i, c i ≤ a i) (i : Fin m) : hh q a c i ≤ hh q a a i := by
  by_cases hi : c i = 0
  · simp [hh, hi]
  · have hai : a i ≠ 0 := by have := hc i; omega
    rw [hh, hh, ite_eq_right hi, ite_eq_right hai]
    refine sup_mono fun j hj => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _, h1, by have := hc j; omega⟩

theorem exists_star {i : Fin m} (hi : c i ≠ 0) :
    ∃ j, q j = q i ∧ c j ≠ 0 ∧ a j = hh q a c i := by
  obtain ⟨j, hj, h⟩ := exists_mem_eq_sup ({j | q j = q i ∧ c j ≠ 0} : Finset (Fin m))
    ⟨i, mem_filter.mpr ⟨mem_univ _, rfl, hi⟩⟩ a
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hj
  exact ⟨j, h1, h2, by rw [hh, ite_eq_right hi, h]⟩

end hh

/-- The orders of the generators of `B`. -/
def MM {m : ℕ} (q a c : Fin m → ℕ) (i : Fin m) : ℕ := q i ^ (hh q a c i + c i)

/-- The modulus that kills `B`. -/
def QQ {m : ℕ} (q a : Fin m → ℕ) : ℕ := ∏ i, MM q a a i

structure Dat where
  n : ℕ
  q : Fin (n + 2) → ℕ
  a : Fin (n + 2) → ℕ
  hq : ∀ i, (q i).Prime
  P : Primes n (QQ q a)
  β : ∀ i, (@GaloisField (P.p i) ⟨P.hp i⟩ 4)ˣ
  ζ : ∀ i, (@GaloisField (P.p i) ⟨P.hp i⟩ 4)ˣ
  ζ' : ∀ i, (@GaloisField (P.p i) ⟨P.hp i⟩ 4)ˣ
  hβ : ∀ i, orderOf (β i) = q i ^ hh q a a i
  hζ : ∀ i, orderOf (ζ i) = P.s i
  hζ' : ∀ i, orderOf (ζ' i) = P.s (i - 1)

theorem exists_dat (n : ℕ) (q a : Fin (n + 2) → ℕ) (hq : ∀ i, (q i).Prime) :
    ∃ D : Dat, ∃ h : D.n = n, (h ▸ D.q) = q ∧ (h ▸ D.a) = a := by
  have hQ : 0 < QQ q a := prod_pos fun i _ => pow_pos (hq i).pos _
  obtain ⟨P⟩ := exists_primes n (QQ q a) hQ
  have : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.hp i⟩
  have h1 : ∀ i j, (P.p i : ZMod (P.s j)) ^ 4 = 1 := by
    intro i j
    have h2 : (P.p i : ZMod (P.s j)) ^ 2 = -1 := by
      rw [P.hps]; split_ifs
      · rw [neg_sq, P.hg]
      · rw [P.hg]
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; ring
  have h3 : ∀ i, (P.p i : ZMod (q i ^ hh q a a i)) ^ 4 = 1 := by
    intro i
    have hd : q i ^ hh q a a i ∣ QQ q a :=
      (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (dvd_prod_of_mem (MM q a a) (mem_univ i))
    have h4 := congrArg (ZMod.castHom hd (ZMod (q i ^ hh q a a i))) (P.hpQ i)
    rw [map_natCast, map_neg, map_one] at h4
    rw [h4]; ring
  choose β hβ using fun i => exists_root (P.p i) _ (h3 i)
  choose ζ hζ using fun i => exists_root (P.p i) _ (h1 i i)
  choose ζ' hζ' using fun i => exists_root (P.p i) _ (h1 i (i - 1))
  exact ⟨⟨n, q, a, hq, P, β, ζ, ζ', hβ, hζ, hζ'⟩, rfl, rfl, rfl⟩

namespace Dat

variable (D : Dat)

abbrev I : Type := Fin (D.n + 2)

instance fp (i : D.I) : Fact (D.P.p i).Prime := ⟨D.P.hp i⟩
instance fs (i : D.I) : Fact (D.P.s i).Prime := ⟨D.P.hs i⟩
instance ns (i : D.I) : NeZero (D.P.s i) := ⟨(D.P.hs i).ne_zero⟩

/-- The field with `p i ^ 4` elements. -/
abbrev E (i : D.I) : Type := GaloisField (D.P.p i) 4

instance (i : D.I) : Finite (D.E i) := Nat.finite_of_card_ne_zero (by
  rw [GaloisField.card _ 4 (by norm_num)]; exact pow_ne_zero _ (D.P.hp i).ne_zero)

/-- The order of the generator `b i` for the type `c`. -/
def M (c : D.I → ℕ) (i : D.I) : ℕ := MM D.q D.a c i

/-- The modulus. -/
def Q : ℕ := QQ D.q D.a

instance nm (c : D.I → ℕ) (i : D.I) : NeZero (D.M c i) := ⟨pow_ne_zero _ (D.hq i).ne_zero⟩

theorem M_dvd_Q (i : D.I) : D.M D.a i ∣ D.Q := dvd_prod_of_mem (MM D.q D.a D.a) (mem_univ i)

theorem Q_pos : 0 < D.Q := by
  unfold Q QQ MM; exact prod_pos fun i _ => pow_pos (D.hq i).pos _

/-- `B × K` for the type `c`. -/
abbrev A (c : D.I → ℕ) : Type :=
  Multiplicative ((∀ i, ZMod (D.M c i)) × ∀ j, ZMod (D.P.s j))

theorem βpow (i : D.I) : D.β i ^ D.M D.a i = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, D.hβ]
  exact pow_dvd_pow _ (Nat.le_add_right _ _)

theorem ζpow (i : D.I) : D.ζ i ^ D.P.s i = 1 := by rw [← D.hζ i, pow_orderOf_eq_one]

theorem ζ'pow (i : D.I) : D.ζ' i ^ D.P.s (i - 1) = 1 := by rw [← D.hζ' i, pow_orderOf_eq_one]

/-- The scalar by which `(b, k)` acts on the `i`-th field. -/
noncomputable def χ (i : D.I) : D.A D.a →* (D.E i)ˣ :=
  MonoidHom.mk' (fun x => zh _ (D.β i) (D.βpow i) (.ofAdd (x.toAdd.1 i)) *
      zh _ (D.ζ i) (D.ζpow i) (.ofAdd (x.toAdd.2 i)) *
      zh _ (D.ζ' i) (D.ζ'pow i) (.ofAdd (x.toAdd.2 (i - 1)))) fun x y => by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, ofAdd_add, map_mul]
    ac_rfl

theorem χ_apply (i : D.I) (x : D.A D.a) : D.χ i x = D.β i ^ (x.toAdd.1 i).val *
    D.ζ i ^ (x.toAdd.2 i).val * D.ζ' i ^ (x.toAdd.2 (i - 1)).val := rfl

variable {D} {c : D.I → ℕ}

theorem exp_le (hc : ∀ i, c i ≤ D.a i) (i : D.I) :
    hh D.q D.a c i + c i ≤ hh D.q D.a D.a i + D.a i := add_le_add (hh_le hc i) (hc i)

theorem step (hc : ∀ i, c i ≤ D.a i) (i : D.I) :
    D.q i ^ (hh D.q D.a D.a i + D.a i - (hh D.q D.a c i + c i)) * D.M c i = D.M D.a i := by
  unfold M MM; rw [← pow_add, Nat.sub_add_cancel (exp_le hc i)]

/-- The inclusion of the group for the type `c`. -/
def j (hc : ∀ i, c i ≤ D.a i) : D.A c →* D.A D.a :=
  AddMonoidHom.toMultiplicative
    (AddMonoidHom.prodMap
      (AddMonoidHom.mk' (fun b i => sc (D.M c i) (D.M D.a i)
        (D.q i ^ (hh D.q D.a D.a i + D.a i - (hh D.q D.a c i + c i)))
        (step hc i).symm.dvd (b i)) fun x y => by funext i; simp) (AddMonoidHom.id _))

theorem j_fst (hc : ∀ i, c i ≤ D.a i) (x : D.A c) (i : D.I) :
    (j hc x).toAdd.1 i = sc (D.M c i) (D.M D.a i)
        (D.q i ^ (hh D.q D.a D.a i + D.a i - (hh D.q D.a c i + c i)))
        (step hc i).symm.dvd (x.toAdd.1 i) := rfl

theorem j_snd (hc : ∀ i, c i ≤ D.a i) (x : D.A c) : (j hc x).toAdd.2 = x.toAdd.2 := rfl

theorem j_self : j (D := D) (c := D.a) (fun _ => le_rfl) = MonoidHom.id _ := by
  apply MonoidHom.ext; intro x
  apply Multiplicative.toAdd.injective
  refine Prod.ext (funext fun i => ?_) rfl
  rw [j_fst, sc_apply]
  simp

theorem j_injective (hc : ∀ i, c i ≤ D.a i) : Function.Injective (j hc) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
  apply Multiplicative.toAdd.injective
  refine Prod.ext (funext fun i => ?_) ?_
  · have h1 : (j hc x).toAdd.1 i = 0 := by rw [hx]; rfl
    rw [j_fst, sc_eq_zero, ← step hc i] at h1
    exact eq_zero_of_dvd_val (Nat.dvd_of_mul_dvd_mul_left (pow_pos (D.hq i).pos _) h1)
  · rw [← j_snd hc, hx]; rfl

/-- The action for the type `c`. -/
noncomputable def χc (hc : ∀ i, c i ≤ D.a i) (i : D.I) : D.A c →* (D.E i)ˣ := (D.χ i).comp (j hc)

theorem χc_self (i : D.I) : χc (D := D) (c := D.a) (fun _ => le_rfl) i = D.χ i := by
  rw [χc, j_self, MonoidHom.comp_id]

theorem s_ne (i : D.I) : i - 1 ≠ i := by
  intro h
  have h1 : (1 : D.I) = 0 := by simp at h
  exact absurd (congrArg Fin.val h1) (by simp)

theorem cop_ss {i k : D.I} (h : i ≠ k) : (D.P.s i).Coprime (D.P.s k) :=
  (Nat.coprime_primes (D.P.hs i) (D.P.hs k)).mpr fun h1 => h (D.P.hsinj h1)

theorem cop_Ms (hc : ∀ i, c i ≤ D.a i) (i k : D.I) : (D.M c i).Coprime (D.P.s k) :=
  Nat.Coprime.coprime_dvd_left (((Dvd.intro_left _ (step hc i)).trans (D.M_dvd_Q i)))
    (D.P.hQs k)

/-- The elements acting trivially. -/
theorem mem_ZA_iff (hc : ∀ i, c i ≤ D.a i) (x : D.A c) :
    x ∈ ZA (χc hc) ↔ x.toAdd.2 = 0 ∧ ∀ i, D.q i ^ D.a i • x.toAdd.1 i = 0 := by
  have key : ∀ i, D.β i ^ ((j hc x).toAdd.1 i).val = 1 ↔ D.q i ^ D.a i • x.toAdd.1 i = 0 := by
    intro i
    have hpos : ∀ k, 0 < D.q i ^ k := fun k => pow_pos (D.hq i).pos k
    rw [← orderOf_dvd_iff_pow_eq_one, D.hβ, j_fst, nsmul_eq_zero_iff_dvd, sc_apply,
      ZMod.val_natCast, Nat.dvd_mod_iff (show D.q i ^ hh D.q D.a D.a i ∣ D.M D.a i from
        pow_dvd_pow _ (Nat.le_add_right _ _)),
      ← Nat.mul_dvd_mul_iff_left (hpos (hh D.q D.a c i + c i)), ← mul_assoc,
      show D.q i ^ (hh D.q D.a c i + c i) * D.q i ^ (hh D.q D.a D.a i + D.a i -
        (hh D.q D.a c i + c i)) = D.q i ^ hh D.q D.a D.a i * D.q i ^ D.a i by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' (exp_le hc i)],
      mul_comm (D.q i ^ (hh D.q D.a c i + c i)), mul_assoc, Nat.mul_dvd_mul_iff_left (hpos _)]
    rfl
  rw [mem_ZA]
  constructor
  · intro h
    have h1 : ∀ i, D.β i ^ ((j hc x).toAdd.1 i).val = 1 ∧ D.ζ i ^ (x.toAdd.2 i).val = 1 ∧
        D.ζ' i ^ (x.toAdd.2 (i - 1)).val = 1 := by
      intro i
      refine tri (a := D.M D.a i) (b := D.P.s i) (c := D.P.s (i - 1)) ?_ ?_ ?_
        (cop_Ms (fun _ => le_rfl) _ _) (cop_Ms (fun _ => le_rfl) _ _) (cop_ss (s_ne i).symm) (h i)
      · rw [← pow_mul, mul_comm, pow_mul, D.βpow, one_pow]
      · rw [← pow_mul, mul_comm, pow_mul, D.ζpow, one_pow]
      · rw [← pow_mul, mul_comm, pow_mul, D.ζ'pow, one_pow]
    refine ⟨funext fun i => ?_, fun i => (key i).mp (h1 i).1⟩
    have h2 := (h1 i).2.1
    rw [← orderOf_dvd_iff_pow_eq_one, D.hζ] at h2
    exact eq_zero_of_dvd_val h2
  · rintro ⟨h1, h2⟩ i
    change D.χ i (j hc x) = 1
    rw [χ_apply, (key i).mpr (h2 i), j_snd, h1]
    simp

end Dat

end ABSCEN
