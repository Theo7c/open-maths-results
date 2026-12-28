import UFDN.Defs

/-! The big Laurent ring `A k`, degrees, and coefficients with respect to one variable. -/

namespace UFDN
universe u
open AddMonoidAlgebra
noncomputable section

abbrev Ix := ℕ × ℕ
abbrev E := Ix →₀ ℤ
/-- Laurent polynomials in variables `(m,d)`, where `(m,d)` has weight `d`. -/
abbrev A (k : Type u) [Field k] := AddMonoidAlgebra k E

variable {k : Type u} [Field k]

/-- total weight of an exponent -/
def wt : E →+ ℤ := Finsupp.liftAddHom (fun i : Ix => AddMonoidHom.mulRight (i.2 : ℤ))
def crd (j : Ix) : E →+ ℤ := Finsupp.applyAddHom j

@[simp] theorem wt_single (j : Ix) (n : ℤ) : wt (Finsupp.single j n) = n * j.2 := by simp [wt]
@[simp] theorem crd_apply (j : Ix) (e : E) : crd j e = e j := rfl

def Le (l : E →+ ℤ) (f : A k) (M : ℤ) : Prop := ∀ e ∈ f.coeff.support, l e ≤ M
def deg (l : E →+ ℤ) (f : A k) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.sup' h l else 0

theorem supp_ne {f : A k} (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]; exact fun h => hf (coeff_eq_zero.mp h)

theorem le_deg (l : E →+ ℤ) (f : A k) : Le l f (deg l f) := by
  intro e he
  have h : f.coeff.support.Nonempty := ⟨e, he⟩
  rw [deg, dite_eq_left h]
  exact Finset.le_sup' l he

theorem exists_deg (l : E →+ ℤ) {f : A k} (hf : f ≠ 0) :
    ∃ e ∈ f.coeff.support, l e = deg l f := by
  rw [deg, dite_eq_left (supp_ne hf)]
  obtain ⟨e, he, h⟩ := Finset.exists_mem_eq_sup' (supp_ne hf) l
  exact ⟨e, he, h.symm⟩

theorem deg_le {l : E →+ ℤ} {f : A k} (hf : f ≠ 0) {M : ℤ} (h : Le l f M) : deg l f ≤ M := by
  obtain ⟨e, he, h'⟩ := exists_deg l hf
  rw [← h']; exact h e he

theorem Le.mono {l : E →+ ℤ} {f : A k} {M M' : ℤ} (h : Le l f M) (h' : M ≤ M') : Le l f M' :=
  fun e he => (h e he).trans h'

theorem supp_mul {f g : A k} {e : E} (he : e ∈ (f * g).coeff.support) :
    ∃ a ∈ f.coeff.support, ∃ b ∈ g.coeff.support, a + b = e := by
  classical
  by_contra hc
  push Not at hc
  rw [Finsupp.mem_support_iff, coeff_mul] at he
  apply he
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  exact ite_eq_right (hc a ha b hb)

theorem Le.zero (l : E →+ ℤ) (M : ℤ) : Le l (0 : A k) M := by intro e he; simp at he

theorem Le.mul {l : E →+ ℤ} {f g : A k} {M M' : ℤ} (h : Le l f M) (h' : Le l g M') :
    Le l (f * g) (M + M') := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := supp_mul he
  rw [map_add]; exact add_le_add (h a ha) (h' b hb)

theorem supp_add {f g : A k} {e : E} (he : e ∈ (f + g).coeff.support) :
    e ∈ f.coeff.support ∨ e ∈ g.coeff.support := by
  by_contra hc
  push Not at hc
  simp only [Finsupp.mem_support_iff, not_not] at hc
  rw [Finsupp.mem_support_iff, coeff_add, Finsupp.add_apply, hc.1, hc.2] at he
  simp at he

theorem Le.add {l : E →+ ℤ} {f g : A k} {M : ℤ} (h : Le l f M) (h' : Le l g M) :
    Le l (f + g) M := fun e he => (supp_add he).elim (h e) (h' e)

theorem Le.sum {ι : Type*} {l : E →+ ℤ} {s : Finset ι} {f : ι → A k} {M : ℤ}
    (h : ∀ i ∈ s, Le l (f i) M) : Le l (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Le.zero l M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem deg_mul (l : E →+ ℤ) {f g : A k} (hf : f ≠ 0) (hg : g ≠ 0) :
    deg l (f * g) = deg l f + deg l g := by
  classical
  refine le_antisymm (deg_le (mul_ne_zero hf hg) ((le_deg l f).mul (le_deg l g))) ?_
  obtain ⟨a, ha, ha'⟩ := exists_deg l hf
  obtain ⟨b, hb, hb'⟩ := exists_deg l hg
  obtain ⟨a0, h0, b0, h1, hu⟩ := UniqueSums.uniqueAdd_of_nonempty
    (A := f.coeff.support.filter (fun e => l e = deg l f))
    (B := g.coeff.support.filter (fun e => l e = deg l g))
    ⟨a, by simp only [Finset.mem_filter]; exact ⟨ha, ha'⟩⟩
    ⟨b, by simp only [Finset.mem_filter]; exact ⟨hb, hb'⟩⟩
  rw [Finset.mem_filter] at h0 h1
  have hu' : UniqueAdd f.coeff.support g.coeff.support a0 b0 := by
    intro s t hs ht hst
    have h2 := le_deg l f s hs
    have h3 := le_deg l g t ht
    have h4 : l s + l t = l a0 + l b0 := by rw [← map_add, hst, map_add]
    exact hu (Finset.mem_filter.mpr ⟨hs, by omega⟩) (Finset.mem_filter.mpr ⟨ht, by omega⟩) hst
  have h5 := coeff_mul_add_of_uniqueAdd hu'
  have h6 : a0 + b0 ∈ (f * g).coeff.support := by
    rw [Finsupp.mem_support_iff, h5]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp h0.1) (Finsupp.mem_support_iff.mp h1.1)
  have h7 := le_deg l (f * g) _ h6
  rw [map_add] at h7
  omega

theorem deg_single (l : E →+ ℤ) (e : E) {c : k} (hc : c ≠ 0) :
    deg l (AddMonoidAlgebra.single e c : A k) = l e := by
  have h0 : (AddMonoidAlgebra.single e c : A k) ≠ 0 := by simpa using hc
  obtain ⟨e', he, h⟩ := exists_deg l h0
  rw [coeff_single, Finsupp.support_single_ne_zero _ hc, Finset.mem_singleton] at he
  rw [← h, he]

/-- the monomial `x_j^n` -/
def X (j : Ix) (n : ℤ) : A k := AddMonoidAlgebra.single (Finsupp.single j n) 1

theorem X_ne (j : Ix) (n : ℤ) : (X j n : A k) ≠ 0 := by simp [X]
theorem X_add (j : Ix) (m n : ℤ) : (X j (m + n) : A k) = X j m * X j n := by
  simp [X, single_mul_single, Finsupp.single_add]
@[simp] theorem X_zero (j : Ix) : (X j 0 : A k) = 1 := by simp [X, one_def]
theorem X_pow (j : Ix) (n : ℕ) : (X j 1 : A k) ^ n = X j n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← X_add]; simp
theorem deg_X (l : E →+ ℤ) (j : Ix) (n : ℤ) : deg l (X j n : A k) = l (Finsupp.single j n) :=
  deg_single l _ one_ne_zero

theorem coeff_mul_X (f : A k) (j : Ix) (n : ℤ) (e : E) :
    (f * X j n).coeff e = f.coeff (e - Finsupp.single j n) := by
  have := coeff_mul_single_add f (1 : k) (Finsupp.single j n) (e - Finsupp.single j n)
  rw [sub_add_cancel, mul_one] at this
  exact this

/-- the part of exponent zero in the variable `j` -/
def P0 (j : Ix) : A k →+ A k where
  toFun f := ofCoeff (f.coeff.filter (fun e => e j = 0))
  map_zero' := by ext e; simp [Finsupp.filter_apply]
  map_add' f g := by ext e; simp [Finsupp.filter_apply]

theorem coeff_P0 (j : Ix) (f : A k) (e : E) :
    (P0 j f).coeff e = if e j = 0 then f.coeff e else 0 := by
  simp [P0, Finsupp.filter_apply]

/-- `f` does not involve the variable `j` -/
def Fr (j : Ix) (f : A k) : Prop := ∀ e ∈ f.coeff.support, e j = 0

theorem P0_const {j : Ix} {f : A k} {c : ℤ} (h : ∀ e ∈ f.coeff.support, e j = c) :
    P0 j f = if c = 0 then f else 0 := by
  ext e
  rw [coeff_P0]
  by_cases he : f.coeff e = 0
  · split_ifs <;> simp [he]
  · rw [h e (Finsupp.mem_support_iff.mpr he)]
    split_ifs <;> simp

theorem P0_mul {j : Ix} {h : A k} (hh : Fr j h) (g : A k) : P0 j (h * g) = h * P0 j g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add]
  | single e r =>
    have h1 : ∀ e' ∈ (AddMonoidAlgebra.single e r : A k).coeff.support, e' j = e j := by
      intro e' he'
      rw [coeff_single] at he'
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he')]
    rw [P0_const h1, P0_const (c := e j)]
    · split_ifs <;> simp
    · intro e' he'
      obtain ⟨a, ha, b, hb, rfl⟩ := supp_mul he'
      rw [Finsupp.add_apply, hh a ha, h1 b hb, zero_add]

/-- the coefficient of `x_j^i` in `f` -/
def co (j : Ix) (i : ℤ) (f : A k) : A k := P0 j (f * X j (-i))

theorem coeff_co (j : Ix) (i : ℤ) (f : A k) (e : E) :
    (co j i f).coeff e = if e j = 0 then f.coeff (e + Finsupp.single j i) else 0 := by
  rw [co, coeff_P0, coeff_mul_X, Finsupp.single_neg, sub_neg_eq_add]

theorem Fr_co (j : Ix) (i : ℤ) (f : A k) : Fr j (co j i f) := by
  intro e he
  rw [Finsupp.mem_support_iff, coeff_co] at he
  by_contra h
  simp [h] at he

@[simp] theorem co_zero (j : Ix) (i : ℤ) : co j i (0 : A k) = 0 := by simp [co]
theorem co_add (j : Ix) (i : ℤ) (f g : A k) : co j i (f + g) = co j i f + co j i g := by
  simp [co, add_mul]
theorem co_sum {ι : Type*} (j : Ix) (i : ℤ) (s : Finset ι) (f : ι → A k) :
    co j i (∑ t ∈ s, f t) = ∑ t ∈ s, co j i (f t) := by
  simp [co, Finset.sum_mul]
theorem co_fr_mul {j : Ix} {h : A k} (hh : Fr j h) (i : ℤ) (f : A k) :
    co j i (h * f) = h * co j i f := by rw [co, mul_assoc, P0_mul hh]; rfl
theorem co_mul_X (j : Ix) (i n : ℤ) (f : A k) : co j i (f * X j n) = co j (i - n) f := by
  rw [co, co, mul_assoc, ← X_add]; congr 3; ring
theorem co_fr {j : Ix} {h : A k} (hh : Fr j h) (i : ℤ) : co j i h = if i = 0 then h else 0 := by
  rw [co, P0_const (c := -i)]
  · by_cases hi : i = 0 <;> simp [hi]
  · intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := supp_mul he
    rw [X, coeff_single] at hb
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
    simp [hh a ha]
theorem co_fr_X {j : Ix} {h : A k} (hh : Fr j h) (i n : ℤ) :
    co j i (h * X j n) = if i = n then h else 0 := by
  rw [co_mul_X, co_fr hh]; simp [sub_eq_zero]

/-- the exponents of `x_j` in `f` -/
def exps (j : Ix) (f : A k) : Finset ℤ := f.coeff.support.image (fun e => e j)

theorem co_eq_zero {j : Ix} {i : ℤ} {f : A k} (h : i ∉ exps j f) : co j i f = 0 := by
  ext e
  rw [coeff_co]
  split_ifs with h0
  · by_contra hc
    exact h (Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hc, by simp [h0]⟩)
  · rfl

theorem expand {j : Ix} {f : A k} {I : Finset ℤ} (hI : exps j f ⊆ I) :
    f = ∑ i ∈ I, co j i f * X j i := by
  ext e
  rw [coeff_sum, Finsupp.finsetSum_apply]
  have : ∀ i ∈ I, (co j i f * X j i).coeff e = if e j = i then f.coeff e else 0 := by
    intro i _
    rw [coeff_mul_X, coeff_co]
    simp [sub_eq_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hc
    exact h (hI (Finset.mem_image.mpr ⟨e, Finsupp.mem_support_iff.mpr hc, rfl⟩))

theorem co_ext {j : Ix} {f g : A k} (h : ∀ i, co j i f = co j i g) : f = g := by
  rw [expand (Finset.subset_union_left : exps j f ⊆ exps j f ∪ exps j g)]
  conv_rhs => rw [expand (Finset.subset_union_right : exps j g ⊆ exps j f ∪ exps j g)]
  simp [h]

theorem co_mul {j : Ix} {f : A k} {I : Finset ℤ} (hI : exps j f ⊆ I) (g : A k) (n : ℤ) :
    co j n (f * g) = ∑ s ∈ I, co j s f * co j (n - s) g := by
  conv_lhs => rw [expand hI, Finset.sum_mul, co_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, co_fr_mul (Fr_co j s f), mul_comm (X j s) g, co_mul_X]

theorem co_sum_X {j : Ix} {I : Finset ℤ} {c : ℤ → A k} (hc : ∀ i ∈ I, Fr j (c i)) (n : ℤ) :
    co j n (∑ i ∈ I, c i * X j i) = if n ∈ I then c n else 0 := by
  rw [co_sum, Finset.sum_congr rfl (fun i hi => co_fr_X (hc i hi) n i), Finset.sum_ite_eq]

theorem Le_co {j : Ix} {f : A k} {M : ℤ} (h : Le wt f M) (i : ℤ) :
    Le wt (co j i f) (M - i * j.2) := by
  intro e he
  rw [Finsupp.mem_support_iff, coeff_co] at he
  have : f.coeff (e + Finsupp.single j i) ≠ 0 := by
    intro h; simp [h] at he
  have := h _ (Finsupp.mem_support_iff.mpr this)
  rw [map_add, wt_single] at this
  omega

theorem Le_X (l : E →+ ℤ) (j : Ix) (n : ℤ) : Le l (X j n : A k) (l (Finsupp.single j n)) := by
  rw [← deg_X (k := k)]; exact le_deg _ _

theorem Le_of_co {j : Ix} {f : A k} {M : ℤ} (h : ∀ i, Le wt (co j i f) (M - i * j.2)) :
    Le wt f M := by
  rw [expand (Finset.Subset.refl (exps j f))]
  refine Le.sum fun i _ => ?_
  have := (h i).mul (Le_X wt j i)
  rw [wt_single] at this
  exact this.mono (by omega)

theorem Fr_iff_co {j : Ix} {f : A k} (h : ∀ i, i ≠ 0 → co j i f = 0) : Fr j f := by
  have : f = co j 0 f := by
    apply co_ext (j := j)
    intro i
    rw [co_fr (Fr_co j 0 f)]
    split_ifs with hi
    · rw [hi]
    · exact h i hi
  rw [this]; exact Fr_co j 0 f

theorem Fr.mul {j : Ix} {f g : A k} (h : Fr j f) (h' : Fr j g) : Fr j (f * g) := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := supp_mul he
  simp [h a ha, h' b hb]
theorem Fr.sum {ι : Type*} {j : Ix} {s : Finset ι} {f : ι → A k} (h : ∀ i ∈ s, Fr j (f i)) :
    Fr j (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact fun e he => (supp_add he).elim (h a (by simp) e)
      (ih (fun i hi => h i (by simp [hi])) e)
theorem Fr_X {j j' : Ix} (h : j ≠ j') (n : ℤ) : Fr j (X j' n : A k) := by
  intro e he
  rw [X, coeff_single] at he
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he)]
  simp [h.symm]
theorem Fr_alg (j : Ix) (c : k) : Fr j (algebraMap k (A k) c) := by
  intro e he
  by_contra h
  have h' : (0 : E) ≠ e := by rintro rfl; simp at h
  rw [Finsupp.mem_support_iff, Algebra.algebraMap_eq_smul_one, coeff_smul_apply, one_def,
    coeff_single, Finsupp.single_eq_of_ne h'.symm] at he
  simp at he

/-- the factors of an element free of `x_j` are homogeneous in `x_j` -/
theorem homog {j : Ix} {f g : A k} (hf : f ≠ 0) (hg : g ≠ 0) (h : Fr j (f * g)) :
    ∃ n, f = co j n f * X j n ∧ g = co j (-n) g * X j (-n) := by
  have h0 : ∀ l : E →+ ℤ, (∀ e, e j = 0 → l e = 0) → deg l f + deg l g = 0 := by
    intro l hl
    rw [← deg_mul l hf hg]
    obtain ⟨e, he, h1⟩ := exists_deg l (mul_ne_zero hf hg)
    rw [← h1, hl e (h e he)]
  have h1 := h0 (crd j) (fun e he => he)
  have h2 := h0 (-crd j) (fun e he => by simp [he])
  have hs : ∀ {f : A k} {n : ℤ}, f ≠ 0 → (∀ e ∈ f.coeff.support, e j = n) →
      f = co j n f * X j n := by
    intro f n hf hn
    have : exps j f ⊆ {n} := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      simp [hn e he]
    conv_lhs => rw [expand this]
    simp
  have bd : ∀ f : A k, ∀ e ∈ f.coeff.support, e j ≤ deg (crd j) f ∧ -(e j) ≤ deg (-crd j) f :=
    fun f e he => ⟨le_deg (crd j) f e he, le_deg (-crd j) f e he⟩
  obtain ⟨e1, he1⟩ := supp_ne hf
  obtain ⟨e2, he2⟩ := supp_ne hg
  have b1 := bd f e1 he1
  have b2 := bd g e2 he2
  refine ⟨deg (crd j) f, hs hf fun e he => ?_, hs hg fun e he => ?_⟩
  · have := bd f e he; omega
  · have := bd g e he; omega

end
end UFDN
