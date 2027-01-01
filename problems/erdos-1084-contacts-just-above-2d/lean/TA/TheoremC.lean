/- Theorem C (Section 8) of contact-theorem.md (SHA-256 a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218).
The formula of Theorem A fails at j = floor(sqrt(2d)) + 4 for infinitely many d. This refutes nothing
claimed by Erdos, and problem 1084 in general stays open. -/
import TA.Geo
import TA.Embed
import TA.TheoremA
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

open Finset ContactSection4 ContactSection5

namespace TA

/-- The numbers in (9) and (10). -/
lemma scalars {S : ℝ} (hS : 16 ≤ S) : ∃ a ε t ξ : ℝ, 0 < a ∧ 0 < a - ε ∧ a ^ 2 = S ∧
    (a - ε) ^ 2 = S - 1 ∧ 0 < t ∧
    0 < S * (S ^ 2 + S + 1) - 2 * a * ε * (S + 1) - ε ^ 2 * ((S ^ 2 - S - 2) / 2) ∧
    ξ * (S * (S ^ 2 + S + 1) - 2 * a * ε * (S + 1) - ε ^ 2 * ((S ^ 2 - S - 2) / 2)) =
      t * (a * (S + 1) - ε * ((S + 2) / 2)) - 1 ∧
    ((S ^ 2 - S - 2) / 2 + 2) * t ^ 2 + ξ ^ 2 * (S * (S ^ 2 + S + 1) - 2 * a * ε * (S + 1) -
      ε ^ 2 * ((S ^ 2 - S - 2) / 2)) = 1 ∧
    1 < ((S ^ 2 - S - 2) / 2 + 4) * t ^ 2 := by
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = S :=
    ⟨√S, Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = S - 1 :=
    ⟨√(S - 1), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have ha4 : 4 ≤ a := by nlinarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = a - c := ⟨_, rfl⟩
  have he1 : ε * (a + c) = 1 := by rw [hε]; linear_combination ha - hc
  have he0 : 0 < ε := by
    by_contra h
    have : ε * (a + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have hea : a * ε ≤ 1 := by have := mul_pos he0 hc0; nlinarith
  have hel : ε ≤ 1 := by nlinarith
  have hee : ε ^ 2 ≤ 1 := by nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = (S ^ 2 - S - 2) / 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; nlinarith
  rw [← hR]
  obtain ⟨β, hβ⟩ : ∃ β, β = S * (S ^ 2 + S + 1) - 2 * a * ε * (S + 1) - ε ^ 2 * R := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a * (S + 1) - ε * ((S + 2) / 2) := ⟨_, rfl⟩
  have hβ1 : S ^ 3 ≤ β := by
    have h1 : a * ε * (S + 1) ≤ 1 * (S + 1) := mul_le_mul_of_nonneg_right hea (by linarith)
    have h2 : ε ^ 2 * R ≤ 1 * R := mul_le_mul_of_nonneg_right hee hR0
    have h3 : 0 ≤ S ^ 2 - S - 2 := by nlinarith
    rw [hβ]
    nlinarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hb1 : S + 1 ≤ b := by
    have h1 : ε * ((S + 2) / 2) ≤ 1 * ((S + 2) / 2) := mul_le_mul_of_nonneg_right hel (by linarith)
    have h2 : 4 * (S + 1) ≤ a * (S + 1) := mul_le_mul_of_nonneg_right ha4 (by linarith)
    rw [hb]; linarith
  have hb0 : 0 < b := by linarith
  have hb2 : b ≤ a * (S + 1) := by
    have : 0 ≤ ε * ((S + 2) / 2) := by positivity
    rw [hb]; linarith
  have hbb : b ^ 2 < 2 * β := by
    have h1 : b ^ 2 ≤ (a * (S + 1)) ^ 2 := pow_le_pow_left₀ hb0.le hb2 2
    rw [mul_pow, ha] at h1
    have h2 : 0 < S * (S ^ 2 - 2 * S - 1) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have hbR : R + 2 ≤ b ^ 2 := by
    have : (S + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hb1 2
    rw [hR]; nlinarith
  have hcont : ContinuousOn (fun t : ℝ => (R + 2) * t ^ 2 + (t * b - 1) ^ 2 / β)
      (Set.Icc (1 / b) 1) := by fun_prop
  have hle : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
  obtain ⟨t, ht, htf⟩ := intermediate_value_Icc hle hcont (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by
      have h1 : 1 / b * b - 1 = 0 := by field_simp; ring
      simp only [h1]
      rw [div_pow, one_pow, mul_one_div]
      have : (R + 2) / b ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hbR
      simpa using this, by
      have : 0 ≤ (1 * b - 1) ^ 2 / β := by positivity
      simp only [one_pow, mul_one]
      linarith⟩)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have htb : 1 ≤ t * b := (div_le_iff₀ hb0).1 ht.1
  have hx : ((t * b - 1) / β) ^ 2 * β = (t * b - 1) ^ 2 / β := by field_simp
  have htf' : (R + 2) * t ^ 2 + (t * b - 1) ^ 2 / β = 1 := htf
  refine ⟨a, ε, t, (t * b - 1) / β, ha0, by rw [hε]; linarith, ha, by rw [hε, ← hc]; ring, ht0,
    hβ ▸ hβ0, ?_, ?_, ?_⟩
  · rw [← hβ, ← hb]; field_simp
  · rw [← hβ, hx]; exact htf'
  · have h1 : (t * b - 1) ^ 2 / β < 2 * t ^ 2 := by
      rw [div_lt_iff₀ hβ0]
      have h2 : (t * b - 1) ^ 2 < (t * b) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      have h3 : t ^ 2 * b ^ 2 < t ^ 2 * (2 * β) := mul_lt_mul_of_pos_left hbb (by positivity)
      nlinarith
    linarith

section Config

variable {s : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {A : Q → Q → ℝ} {h : Q → ℝ}
  {Z : Fin (s - 1) ⊕ Fin 6 → Q → ℝ}

lemma Geo.pol (G : Geo s A h Z) (hs : 0 < s) : Pol (s : ℝ) A where
  pos := by exact_mod_cast hs
  card := by rw [G.card]; push_cast; ring
  symm := G.symm
  row := G.row
  square := G.square
  tr := by rw [← G.sumh]; exact Finset.sum_congr rfl fun p _ => (G.diag p).symm

/-- Which pairs are to be noncontacts. -/
def cc (A : Q → Q → ℝ) (Z : Fin (s - 1) ⊕ Fin 6 → Q → ℝ) :
    Q ⊕ (Fin (s - 1) ⊕ Fin 6) → Q ⊕ (Fin (s - 1) ⊕ Fin 6) → ℝ
  | .inl p, .inl q => A p q
  | .inl p, .inr i => Z i p
  | .inr i, .inl p => Z i p
  | .inr _, .inr _ => 1

theorem config (hs : 16 ≤ s) (G : Geo s A h Z) {d : ℕ} (hd : 2 * d = s ^ 4 + s + 2) :
    ∃ X : Q ⊕ (Fin (s - 1) ⊕ Fin 6) → EuclideanSpace ℝ (Fin d), ∀ i j, i ≠ j →
      (cc A Z i j = 0 ∧ 2 * ‖X i - X j‖ ^ 2 = 2) ∨ (cc A Z i j = 1 ∧ 2 < 2 * ‖X i - X j‖ ^ 2) := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = s := ⟨_, rfl⟩
  have hS : 16 ≤ S := by rw [hSd]; exact_mod_cast hs
  have hS0 : 0 < S := by linarith
  have hP : Pol S A := hSd ▸ G.pol (by omega)
  obtain ⟨a, ε, t, ξ, ha0, hae, ha, hae2, ht, hβ0, hξ, h9, h10⟩ := scalars hS
  obtain ⟨R, hR⟩ : ∃ R, R = (S ^ 2 - S - 2) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = S * (S ^ 2 + S + 1) - 2 * a * ε * (S + 1) - ε ^ 2 * R := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a * (S + 1) - ε * ((S + 2) / 2) := ⟨_, rfl⟩
  rw [← hR, ← hβ] at hβ0 hξ h9
  rw [← hb] at hξ
  rw [← hR] at h10
  -- vectors
  let o : (Q → ℝ) × ℝ := (fun _ => 1, S ^ 2 + S + 1)
  let hh : (Q → ℝ) × ℝ := (h, S + 1)
  let ZZ : Fin (s - 1) ⊕ Fin 6 → (Q → ℝ) × ℝ := fun i => (Z i, S + 1)
  let F : Q → (Q → ℝ) × ℝ := fun p => (fun q => (if q = p then S else 0) - A q p, -1)
  let w : (Q → ℝ) × ℝ := a • o - ε • hh
  have h01 : ∀ p, h p = 0 ∨ h p = 1 := fun p => by rw [G.diag]; exact G.A01 p p
  have hoL : o ∈ Lor S A := by
    constructor
    · intro p
      change ∑ q, A p q * 1 = S ^ 2 + S + 1 - S * 1
      simp only [mul_one]; rw [hP.row]; ring
    · change ∑ _p : Q, (1 : ℝ) = _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hP.card]
      change _ = (S ^ 2 - S + 1) * (S ^ 2 + S + 1)
      ring
  have hhL : hh ∈ Lor S A := by
    constructor
    · intro p
      change ∑ q, A p q * h q = S + 1 - S * h p
      rw [G.Ah, hSd]
    · change ∑ p, h p = (S ^ 2 - S + 1) * (S + 1)
      rw [G.sumh, hSd]; ring
  have hZL : ∀ i, ZZ i ∈ Lor S A := by
    intro i
    constructor
    · intro p
      change ∑ q, A p q * Z i q = S + 1 - S * Z i p
      rw [G.AZ, hSd]
    · change ∑ p, Z i p = (S ^ 2 - S + 1) * (S + 1)
      rw [G.sumZ, hSd]; ring
  have hFL : ∀ p, F p ∈ Lor S A := by
    intro p
    constructor
    · intro p'
      change ∑ q, A p' q * ((if q = p then S else 0) - A q p) =
        -1 - S * ((if p' = p then S else 0) - A p' p)
      simp only [mul_sub, Finset.sum_sub_distrib, hP.square]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> ring
    · change ∑ q, ((if q = p then S else 0) - A q p) = (S ^ 2 - S + 1) * -1
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun q _ => hP.symm q p, hP.row]
      simp
      ring
  have hwL : w ∈ Lor S A := (Lor S A).sub_mem ((Lor S A).smul_mem _ hoL) ((Lor S A).smul_mem _ hhL)
  -- the form
  have BF : ∀ p x, x ∈ Lor S A → B S (F p) x = x.1 p := by
    intro p x hx
    change (∑ q, ((if q = p then S else 0) - A q p) * x.1 q - -1 * x.2) / (2 * S) = _
    have h1 : ∑ q, ((if q = p then S else 0) - A q p) * x.1 q = S * x.1 p - (x.2 - S * x.1 p) := by
      rw [← hx.1 p]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by rw [hP.symm]
    rw [h1]; field_simp; ring
  have hsq : ∀ (f : Q → ℝ), (∀ p, f p = 0 ∨ f p = 1) → ∑ p, f p * f p = ∑ p, f p := fun f hf =>
    Finset.sum_congr rfl fun p _ => by rcases hf p with h1 | h1 <;> rw [h1] <;> norm_num
  have Boo : B S o o = -(S ^ 2 + S + 1) := by
    change (∑ _p : Q, (1 : ℝ) * 1 - (S ^ 2 + S + 1) * (S ^ 2 + S + 1)) / (2 * S) = _
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hP.card]
    field_simp; ring
  have Boh : B S o hh = -(S + 1) := by
    change (∑ p, 1 * h p - (S ^ 2 + S + 1) * (S + 1)) / (2 * S) = _
    simp only [one_mul, G.sumh, ← hSd]; field_simp; ring
  have BoZ : ∀ i, B S o (ZZ i) = -(S + 1) := fun i => by
    change (∑ p, 1 * Z i p - (S ^ 2 + S + 1) * (S + 1)) / (2 * S) = _
    simp only [one_mul, G.sumZ, ← hSd]; field_simp; ring
  have Bhh : B S hh hh = R := by
    change (∑ p, h p * h p - (S + 1) * (S + 1)) / (2 * S) = _
    rw [hsq h h01, G.sumh, ← hSd, hR]; field_simp; ring
  have BhZ : ∀ i, B S hh (ZZ i) = -((S + 2) / 2) := fun i => by
    change (∑ p, h p * Z i p - (S + 1) * (S + 1)) / (2 * S) = _
    rw [G.hZ]; field_simp; ring
  have BZZ : ∀ i, B S (ZZ i) (ZZ i) = R := fun i => by
    change (∑ p, Z i p * Z i p - (S + 1) * (S + 1)) / (2 * S) = _
    rw [hsq _ (G.Z01 i), G.sumZ, ← hSd, hR]; field_simp; ring
  have Bsame : ∀ i i', i ≠ i' → i.isLeft = i'.isLeft → B S (ZZ i) (ZZ i') = -((S + 2) / 2) := by
    intro i i' hne hl
    change (∑ p, Z i p * Z i' p - (S + 1) * (S + 1)) / (2 * S) = _
    rw [G.same i i' hne hl]; field_simp; ring
  have Bcross : ∀ i i', i.isLeft ≠ i'.isLeft → B S (ZZ i) (ZZ i') ≤ 0 := by
    intro i i' hl
    change (∑ p, Z i p * Z i' p - (S + 1) * (S + 1)) / (2 * S) ≤ 0
    have := G.cross i i' hl
    rw [← hSd] at this
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have Bww : B S w w = -β := by
    change B S (a • o - ε • hh) (a • o - ε • hh) = _
    simp only [B_sub, B_sub', B_smul, B_smul', B_symm S hh o, Boo, Boh, Bhh]
    rw [hβ]; linear_combination -(S ^ 2 + S + 1) * ha
  have BZw : ∀ i, B S (ZZ i) w = -b := fun i => by
    rw [B_symm]
    change B S (a • o - ε • hh) (ZZ i) = _
    simp only [B_sub, B_smul, BoZ, BhZ]
    rw [hb]; ring
  have hw0 : w.2 ≠ 0 := by
    change a * (S ^ 2 + S + 1) - ε * (S + 1) ≠ 0
    have h1 : 0 < (a - ε) * (S + 1) := mul_pos hae (by linarith)
    have h2 : 0 < a * S ^ 2 := by positivity
    nlinarith
  -- the normalising numbers
  let D : Q → ℝ := fun p => a - ε * h p
  have hD0 : ∀ p, 0 < D p := fun p => by
    change 0 < a - ε * h p
    rcases h01 p with h1 | h1 <;> rw [h1] <;> linarith
  have hD2 : ∀ p, D p ^ 2 = S - h p := fun p => by
    change (a - ε * h p) ^ 2 = _
    rcases h01 p with h1 | h1 <;> rw [h1]
    · linear_combination ha
    · linear_combination hae2
  have BFw : ∀ p, B S (F p) w = D p := fun p => by
    rw [BF p w hwL]; change a * 1 - ε * h p = a - ε * h p; ring
  have BFF : ∀ p q, B S (F p) (F q) = (if p = q then S else 0) - A p q := fun p q =>
    BF p _ (hFL q)
  let x : Q ⊕ (Fin (s - 1) ⊕ Fin 6) → (Q → ℝ) × ℝ
    | .inl p => (D p)⁻¹ • F p
    | .inr i => (-t) • ZZ i + ξ • w
  let η : Q ⊕ (Fin (s - 1) ⊕ Fin 6) → ℝ
    | .inl _ => 0
    | .inr i => if i.isLeft then √2 * t else -(√2 * t)
  have hr2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hxL : ∀ i, x i ∈ Lor S A := by
    rintro (p | i)
    · exact (Lor S A).smul_mem _ (hFL p)
    · exact (Lor S A).add_mem ((Lor S A).smul_mem _ (hZL i)) ((Lor S A).smul_mem _ hwL)
  have hxw : ∀ i, B S (x i) w = 1 := by
    rintro (p | i)
    · change B S ((D p)⁻¹ • F p) w = 1
      rw [B_smul, BFw, inv_mul_cancel₀ (hD0 p).ne']
    · change B S ((-t) • ZZ i + ξ • w) w = 1
      rw [B_add, B_smul, B_smul, BZw, Bww]
      linear_combination -hξ
  obtain ⟨X, hX⟩ := embed hP (d := d) (by
    have : (2 : ℝ) * d = s ^ 4 + s + 2 := by exact_mod_cast hd
    rw [hSd]; linarith) hwL hw0 (by rw [Bww]; linarith) x hxL hxw η
  refine ⟨X, ?_⟩
  -- old and new points
  have old_new : ∀ p i, (Z i p = 0 ∧ 2 * ‖X (.inl p) - X (.inr i)‖ ^ 2 = 2) ∨
      (Z i p = 1 ∧ 2 < 2 * ‖X (.inl p) - X (.inr i)‖ ^ 2) := by
    intro p i
    have h1 : 2 * ‖X (.inl p) - X (.inr i)‖ ^ 2 = 2 + 2 * t * Z i p * (D p)⁻¹ := by
      rw [hX]
      have hη : (η (.inl p) - η (.inr i)) ^ 2 = 2 * t ^ 2 := by
        change (0 - if i.isLeft then √2 * t else -(√2 * t)) ^ 2 = _
        split_ifs <;> linear_combination t ^ 2 * hr2
      rw [hη]
      change B S ((D p)⁻¹ • F p - ((-t) • ZZ i + ξ • w)) ((D p)⁻¹ • F p - ((-t) • ZZ i + ξ • w)) + _ = _
      have hFZ : B S (F p) (ZZ i) = Z i p := BF p _ (hZL i)
      have hFFp : B S (F p) (F p) = D p ^ 2 := by rw [BFF, if_pos rfl, hD2, G.diag]
      simp only [B_sub, B_sub', B_add, B_add', B_smul, B_smul', B_symm S (ZZ i) (F p),
        B_symm S w (F p), B_symm S w (ZZ i), hFZ, hFFp, BFw, BZw, Bww, BZZ]
      have hDD : (D p)⁻¹ * D p = 1 := inv_mul_cancel₀ (hD0 p).ne'
      linear_combination h9 - 2 * ξ * hξ + ((D p)⁻¹ * D p + 1 - 2 * ξ) * hDD
    have hpos : 0 < 2 * t * (D p)⁻¹ := by have := inv_pos.2 (hD0 p); positivity
    rcases G.Z01 i p with h2 | h2
    · left; exact ⟨h2, by rw [h1, h2]; ring⟩
    · right; refine ⟨h2, ?_⟩
      rw [h1, h2]; linarith
  rintro (p | i) (q | i') hne
  · have hpq : p ≠ q := fun h1 => hne (by rw [h1])
    have h1 : 2 * ‖X (.inl p) - X (.inl q)‖ ^ 2 = 2 + 2 * A p q * ((D p)⁻¹ * (D q)⁻¹) := by
      rw [hX]
      change B S ((D p)⁻¹ • F p - (D q)⁻¹ • F q) ((D p)⁻¹ • F p - (D q)⁻¹ • F q) + (0 - 0) ^ 2 = _
      have hFF : ∀ p, B S (F p) (F p) = D p ^ 2 := fun p => by rw [BFF, if_pos rfl, hD2, G.diag]
      have hFq : B S (F p) (F q) = -A p q := by rw [BFF, if_neg hpq]; ring
      simp only [B_sub, B_sub', B_smul, B_smul', B_symm S (F q) (F p), hFF, hFq]
      have hDp : (D p)⁻¹ * D p = 1 := inv_mul_cancel₀ (hD0 p).ne'
      have hDq : (D q)⁻¹ * D q = 1 := inv_mul_cancel₀ (hD0 q).ne'
      linear_combination ((D p)⁻¹ * D p + 1) * hDp + ((D q)⁻¹ * D q + 1) * hDq
    have hpos : 0 < (D p)⁻¹ * (D q)⁻¹ := mul_pos (inv_pos.2 (hD0 p)) (inv_pos.2 (hD0 q))
    rcases G.A01 p q with h2 | h2
    · left; exact ⟨h2, by rw [h1, h2]; ring⟩
    · right; refine ⟨h2, ?_⟩
      rw [h1, h2]; linarith
  · exact old_new p i'
  · rw [norm_sub_rev]; exact old_new q i
  · have hii : i ≠ i' := fun h1 => hne (by rw [h1])
    right
    refine ⟨rfl, ?_⟩
    rw [hX]
    have e : x (.inr i) - x (.inr i') = (-t) • (ZZ i - ZZ i') := by
      change ((-t) • ZZ i + ξ • w) - ((-t) • ZZ i' + ξ • w) = _
      exact (add_sub_add_right_eq_sub _ _ _).trans (smul_sub (-t) (ZZ i) (ZZ i')).symm
    rw [e]
    simp only [B_sub, B_sub', B_smul, B_smul', B_symm S (ZZ i') (ZZ i), BZZ]
    have hRS : 2 * (R + 4) ≤ S ^ 2 := by rw [hR]; linarith
    have ht2 : 0 < t ^ 2 := by positivity
    by_cases hl : i.isLeft = i'.isLeft
    · rw [Bsame i i' hii hl]
      have h1 : 2 * (R + 4) * t ^ 2 ≤ S ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hRS ht2.le
      have h2 : 2 * R + (S + 2) = S ^ 2 := by rw [hR]; ring
      have h3 := sq_nonneg (η (.inr i) - η (.inr i'))
      have h4 : t ^ 2 * (2 * R + (S + 2)) = t ^ 2 * S ^ 2 := by rw [h2]
      nlinarith
    · have hη : (η (.inr i) - η (.inr i')) ^ 2 = 8 * t ^ 2 := by
        change ((if i.isLeft then √2 * t else -(√2 * t)) -
          (if i'.isLeft then √2 * t else -(√2 * t))) ^ 2 = _
        cases h1 : i.isLeft <;> cases h2 : i'.isLeft <;> rw [h1, h2] at hl <;>
          first | exact (hl rfl).elim | (simp; linear_combination 4 * t ^ 2 * hr2)
      rw [hη]
      have h1 := mul_nonneg ht2.le (neg_nonneg.2 (Bcross i i' hl))
      nlinarith

/-- The number of noncontacts. -/
lemma count_config (hs : 16 ≤ s) (G : Geo s A h Z) {d : ℕ}
    (X : Q ⊕ (Fin (s - 1) ⊕ Fin 6) → EuclideanSpace ℝ (Fin d))
    (hX : ∀ i j, i ≠ j → (cc A Z i j = 0 ∧ 2 * ‖X i - X j‖ ^ 2 = 2) ∨
      (cc A Z i j = 1 ∧ 2 < 2 * ‖X i - X j‖ ^ 2)) :
    (∀ i j, i ≠ j → 1 ≤ ‖X i - X j‖) ∧
    2 * (numNoncontacts X : ℝ) = ((s : ℝ) ^ 4 + s ^ 2 + 1) * (s ^ 2 + 1) - (s ^ 3 + 1) +
      2 * (s + 5) * (s ^ 3 + 1) + (s + 5) * (s + 4) := by
  have hone : ∀ r : ℝ, 0 ≤ r → (r = 1 ↔ r ^ 2 = 1) := fun r hr =>
    (pow_eq_one_iff_of_nonneg hr two_ne_zero).symm
  constructor
  · intro i j hij
    have h0 := norm_nonneg (X i - X j)
    rcases hX i j hij with h1 | h1 <;> nlinarith [h1.2]
  · have hind : ∀ i j, (ind (graph X) i j : ℝ) = cc A Z i j - if i = j then cc A Z i i else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [ind_not (fun h1 => ((graph_adj X i i).1 h1).1 rfl), if_pos rfl]; simp
      · rw [if_neg hij, sub_zero]
        rcases hX i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ind_not (fun h3 => ((graph_adj X i j).1 h3).2
            ((hone _ (norm_nonneg _)).2 (by linarith))), h1]; simp
        · rw [ind_of ((graph_adj X i j).2 ⟨hij, fun h3 => by rw [h3] at h2; norm_num at h2⟩), h1]
          simp
    have h2 : (2 * (numNoncontacts X : ℝ)) = ∑ i, ∑ j, (ind (graph X) i j : ℝ) := by
      have := two_edges (graph X)
      unfold numNoncontacts
      exact_mod_cast this
    have hcard : (Fintype.card (Fin (s - 1) ⊕ Fin 6) : ℝ) = s + 5 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have : s - 1 + 6 = s + 5 := by omega
      rw [this]; push_cast; ring
    have hQ : (Fintype.card Q : ℝ) = (s : ℝ) ^ 4 + s ^ 2 + 1 := by rw [G.card]; push_cast; ring
    have htr : ∑ p, A p p = (s : ℝ) ^ 3 + 1 := (G.pol (by omega)).tr
    have hZs : ∑ p, ∑ i, Z i p = ((s : ℝ) + 5) * (s ^ 3 + 1) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => G.sumZ i]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [h2]
    simp only [hind, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Fintype.sum_sum_type (fun i => ∑ j, cc A Z i j), Fintype.sum_sum_type (fun i => cc A Z i i)]
    simp only [Fintype.sum_sum_type (fun j => cc A Z _ j)]
    simp only [cc, Finset.sum_add_distrib]
    rw [htr, hZs, Finset.sum_congr rfl fun i _ => G.sumZ i, Finset.sum_congr rfl fun p _ => G.row p]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hQ]
    ring

end Config

/-- **Theorem C.** -/
theorem theoremC {e s d j : ℕ} (he : 4 ≤ e) (hs : s = 2 ^ e) (hd : d = (s ^ 4 + s) / 2 + 1)
    (hj : j = s ^ 2 + 4) :
    j = Nat.sqrt (2 * d) + 4 ∧
    (U d j : ℝ) + ((s : ℝ) ^ 4 - 8 * s ^ 3 - s ^ 2 - 6 * s - 20) / 2 ≤ maxContacts d (2 * d + j) ∧
    U d j < maxContacts d (2 * d + j) := by
  have hs16 : 16 ≤ s := by
    rw [hs]; exact (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) he
  have h2d : 2 * d = s ^ 4 + s + 2 := by
    have hev : 2 ∣ s ^ 4 + s := by
      have h1 : 2 ∣ s := hs ▸ dvd_pow_self 2 (by omega)
      exact dvd_add (dvd_pow h1 (by norm_num)) h1
    omega
  have hd1 : 1 ≤ d := by omega
  have hsqrt : Nat.sqrt (2 * d) = s ^ 2 := by
    symm
    rw [Nat.eq_sqrt, h2d]
    constructor <;> nlinarith
  have hG := exists_geo (e := e) (by omega)
  rw [← hs] at hG
  obtain ⟨Q, _, _, A, h, Z, G⟩ := hG
  obtain ⟨X, hX⟩ := config hs16 G h2d
  obtain ⟨hsep, hnum⟩ := count_config hs16 G X hX
  have hcard : Fintype.card (Q ⊕ (Fin (s - 1) ⊕ Fin 6)) = 2 * d + j := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, G.card, h2d, hj]
    omega
  let σ : Fin (2 * d + j) ≃ Q ⊕ (Fin (s - 1) ⊕ Fin 6) :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  have h1 := contacts_eq hd1 (X ∘ σ) (Fintype.card_fin (2 * d + j))
  rw [num_comp] at h1
  have hle : contacts (X ∘ σ) ≤ maxContacts d (2 * d + j) := by
    refine le_csSup ⟨U d j + (j + 1) * d, ?_⟩
      ⟨X ∘ σ, fun x y hxy => hsep _ _ (σ.injective.ne hxy), rfl⟩
    rintro _ ⟨Y, _, rfl⟩
    have := contacts_eq hd1 Y (Fintype.card_fin (2 * d + j))
    omega
  have h3 : (contacts (X ∘ σ) : ℝ) + numNoncontacts X = U d j + (j + 1) * d := by exact_mod_cast h1
  have h4 : (contacts (X ∘ σ) : ℝ) ≤ maxContacts d (2 * d + j) := by exact_mod_cast hle
  have h5 : (2 : ℝ) * d = s ^ 4 + s + 2 := by exact_mod_cast h2d
  have h6 : (j : ℝ) = s ^ 2 + 4 := by exact_mod_cast hj
  have hval : (U d j : ℝ) + ((s : ℝ) ^ 4 - 8 * s ^ 3 - s ^ 2 - 6 * s - 20) / 2 =
      contacts (X ∘ σ) := by
    rw [h6] at h3
    linear_combination -h3 + hnum / 2 - ((s : ℝ) ^ 2 + 5) / 2 * h5
  have hmain := hval.le.trans h4
  refine ⟨by rw [hsqrt, hj], hmain, ?_⟩
  have hSr : (16 : ℝ) ≤ s := by exact_mod_cast hs16
  have hpos : (0 : ℝ) < (s : ℝ) ^ 4 - 8 * s ^ 3 - s ^ 2 - 6 * s - 20 := by
    have a1 : 16 * (s : ℝ) ^ 3 ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right hSr (by positivity)
    have a2 : 16 * (s : ℝ) ^ 2 ≤ s * s ^ 2 := mul_le_mul_of_nonneg_right hSr (by positivity)
    nlinarith
  have : (U d j : ℝ) < maxContacts d (2 * d + j) := by linarith
  exact_mod_cast this

/-- The formula fails at `j = floor(sqrt(2d)) + 4` in arbitrarily large dimensions. -/
theorem theoremC_infinitely_often (n : ℕ) : ∃ d ≥ n,
    U d (Nat.sqrt (2 * d) + 4) < maxContacts d (2 * d + (Nat.sqrt (2 * d) + 4)) := by
  have h := theoremC (e := n + 4) (by omega) rfl rfl rfl
  refine ⟨_, ?_, h.1 ▸ h.2.2⟩
  have h1 : n + 4 < 2 ^ (n + 4) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 4) * 2 ≤ (2 ^ (n + 4)) ^ 4 := by
    generalize 2 ^ (n + 4) = m at *
    have : 2 ≤ m ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) m)
    calc m * 2 ≤ m * m ^ 3 := Nat.mul_le_mul_left _ this
      _ = m ^ 4 := by ring
  omega

end TA

#print axioms TA.theoremC
#print axioms TA.theoremC_infinitely_often
