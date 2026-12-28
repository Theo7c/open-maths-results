import UFDN.Sub

/-! "N-factorial-like" (paper, Section 2). The bijection `φ : R_{≤N} → T_{≤N}` is encoded by its
graph `G`. -/

namespace UFDN
universe u
noncomputable section
variable {k : Type u} [Field k]

structure Corr (N : ℤ) (R T : Subalgebra k (A k)) (G : A k → A k → Prop) : Prop where
  memR : ∀ {r t}, G r t → r ∈ R
  memT : ∀ {r t}, G r t → t ∈ T
  leN : ∀ {r t}, G r t → Le wt r N
  add : ∀ {r t r' t'}, G r t → G r' t' → G (r + r') (t + t')
  mul : ∀ {r t r' t'} {M M' : ℤ}, G r t → G r' t' → Le wt r M → Le wt r' M' → M + M' ≤ N →
    G (r * r') (t * t')
  con : ∀ c : k, G (al c) (al c)
  deg : ∀ {r t}, G r t → ∀ M, Le wt r M ↔ Le wt t M
  left : ∀ r ∈ R, Le wt r N → ∃ t, G r t
  right : ∀ t ∈ T, Le wt t N → ∃ r, G r t

variable {N : ℤ} {R T : Subalgebra k (A k)} {G : A k → A k → Prop}

theorem Corr.symm (h : Corr N R T G) : Corr N T R (fun t r => G r t) where
  memR := h.memT
  memT := h.memR
  leN g := (h.deg g N).mp (h.leN g)
  add := h.add
  mul g g' l l' hM := h.mul g g' ((h.deg g _).mpr l) ((h.deg g' _).mpr l') hM
  con := h.con
  deg g M := (h.deg g M).symm
  left := h.right
  right := h.left

theorem eq_zero_of_Le {t : A k} (h : ∀ M, Le wt t M) : t = 0 := by
  by_contra h0
  have := deg_le h0 (h (UFDN.deg wt t - 1))
  omega

theorem Corr.zero (h : Corr N R T G) : G 0 0 := by simpa [al] using h.con 0
theorem Corr.zero_left (h : Corr N R T G) {t : A k} (g : G 0 t) : t = 0 :=
  eq_zero_of_Le fun M => (h.deg g M).mp (Le.zero wt M)

theorem Le_al (c : k) : Le wt (al c) 0 := by have := le_deg wt (al c); rwa [deg_al] at this

theorem Corr.smul (h : Corr N R T G) {r t : A k} (g : G r t) (c : k) :
    G (al c * r) (al c * t) := h.mul (h.con c) g (Le_al c) (h.leN g) (by omega)

theorem Corr.unique (h : Corr N R T G) {r t t' : A k} (g : G r t) (g' : G r t') :
    t = t' := by
  have := h.add g (h.smul g' (-1))
  have h1 : (al (-1) : A k) = -1 := by rw [al, map_neg, map_one]
  rw [h1] at this
  have h2 : r + -1 * r = 0 := by ring
  rw [h2] at this
  have := h.zero_left this
  linear_combination this

theorem Corr.sum (h : Corr N R T G) {ι : Type*} {s : Finset ι} {f g : ι → A k}
    (H : ∀ i ∈ s, G (f i) (g i)) : G (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact h.add (H a (by simp)) (ih fun i hi => H i (by simp [hi]))

theorem Le_mul_iff {a r : A k} (ha : a ≠ 0) (L : ℤ) :
    Le wt (a * r) L ↔ Le wt r (L - deg wt a) := by
  by_cases hr : r = 0
  · subst hr; rw [mul_zero]; exact ⟨fun _ => Le.zero _ _, fun _ => Le.zero _ _⟩
  · constructor
    · intro h
      have := deg_le (mul_ne_zero ha hr) h
      rw [deg_mul wt ha hr] at this
      exact (le_deg wt r).mono (by omega)
    · intro h
      exact ((le_deg wt a).mul h).mono (by omega)

theorem Le_iff_co {j : Ix} {f : A k} {M : ℤ} :
    Le wt f M ↔ ∀ i, Le wt (co j i f) (M - i * j.2) := ⟨Le_co, Le_of_co⟩

/-- powers of the split element -/
theorem Corr.powmul (h : Corr N R T G) (hR : GD 1 R) {a b : A k} {d : ℤ} (hd : 0 ≤ d)
    (ha0 : a ≠ 0) (had : UFDN.deg wt a = d)
    (hab : d ≤ N → G a b) {r t : A k} (g : G r t) (m : ℕ) {L : ℤ} (hL : Le wt r L)
    (hm : m * d + L ≤ N) : G (a ^ m * r) (b ^ m * t) := by
  by_cases hr : r = 0
  · subst hr
    rw [h.zero_left g, mul_zero, mul_zero]; exact h.zero
  have h1 := deg_le hr hL
  have h2 := hR.nonneg (by norm_num) (h.memR g)
  induction m with
  | zero => simpa using g
  | succ m ih =>
    push_cast at hm
    have h3 := ih (by nlinarith)
    have h4 : 0 ≤ m * d := by positivity
    have h5 : Le wt (a ^ m * r) (m * d + L) := by
      rw [Le_mul_iff (pow_ne_zero m ha0), deg_pow wt ha0, had]
      exact hL.mono (by omega)
    have := h.mul (hab (by nlinarith)) h3 (had ▸ le_deg wt a) h5 (by nlinarith)
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact this

/-- the correspondence on `R[x, a/x]` -/
def Gs (N d : ℤ) (a b : A k) (j : Ix) (G : A k → A k → Prop) (f g : A k) : Prop :=
  ∀ i : ℤ, ∃ r t, G r t ∧ co j i f = a ^ (-i).toNat * r ∧ co j i g = b ^ (-i).toNat * t ∧
    Le wt r (N - (-i).toNat * d - i * j.2)

theorem w_nonneg {d c : ℤ} (hc : 0 ≤ c) (hd : c ≤ d) (i : ℤ) (p : ℕ) (hp : (-i).toNat ≤ p) :
    0 ≤ p * d + i * c := by
  have h1 : -i ≤ p := by omega
  have h2 : (0 : ℤ) ≤ p := by omega
  nlinarith

theorem Corr.split_left (h : Corr N R T G) {a b : A k} (ha : a ∈ R) (hb : b ∈ T) {j : Ix} {d : ℤ}
    (hd : (j.2 : ℤ) ≤ d) (hFT : Fresh T j) (ha0 : a ≠ 0) (had : UFDN.deg wt a = d)
    (f : A k) (hf : f ∈ Split R a ha j) (hN : Le wt f N) : ∃ g, Gs N d a b j G f g := by
  have hw := fun i : ℤ => w_nonneg (c := j.2) (by positivity) hd i _ le_rfl
  have : ∀ i : ℤ, ∃ r t, G r t ∧ co j i f = a ^ (-i).toNat * r ∧
      Le wt r (N - (-i).toNat * d - i * j.2) := by
    intro i
    obtain ⟨r, hr, h1⟩ := hf i
    have h2 := Le_co (j := j) hN i
    rw [h1, Le_mul_iff (pow_ne_zero _ ha0), deg_pow wt ha0, had] at h2
    have h3 : Le wt r (N - (-i).toNat * d - i * j.2) := h2.mono (by omega)
    obtain ⟨t, ht⟩ := h.left r hr (h3.mono (by have := hw i; omega))
    exact ⟨r, t, ht, h1, h3⟩
  choose r t hG h1 h2 using this
  refine ⟨∑ i ∈ exps j f, (b ^ (-i).toNat * t i) * X j i, fun i => ?_⟩
  have h4 : ∀ i ∈ exps j f, Fr j (b ^ (-i).toNat * t i) := fun i _ =>
    hFT _ (T.mul_mem (T.pow_mem hb _) (h.memT (hG i)))
  rw [co_sum_X h4]
  split_ifs with hi
  · exact ⟨r i, t i, hG i, h1 i, rfl, h2 i⟩
  · exact ⟨0, 0, h.zero, by rw [co_eq_zero hi, mul_zero], by simp, Le.zero _ _⟩

theorem Corr.split (h : Corr N R T G) (hN : 0 ≤ N) {a b : A k} (ha : a ∈ R) (hb : b ∈ T) {j : Ix}
    {d : ℤ} (hd : (j.2 : ℤ) ≤ d) (hR : GD 1 R) (hFR : Fresh R j) (hFT : Fresh T j)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (had : UFDN.deg wt a = d) (hbd : UFDN.deg wt b = d)
    (hab : d ≤ N → G a b) :
    Corr N (Split R a ha j) (Split T b hb j) (Gs N d a b j G) where
  memR g i := by obtain ⟨r, t, h1, h2, h3, h4⟩ := g i; exact ⟨r, h.memR h1, h2⟩
  memT g i := by obtain ⟨r, t, h1, h2, h3, h4⟩ := g i; exact ⟨t, h.memT h1, h3⟩
  leN g := by
    refine Le_of_co (j := j) fun i => ?_
    obtain ⟨r, t, h1, h2, h3, h4⟩ := g i
    rw [h2, Le_mul_iff (pow_ne_zero _ ha0), deg_pow wt ha0, had]
    exact h4.mono (by omega)
  add g g' i := by
    obtain ⟨r, t, h1, h2, h3, h4⟩ := g i
    obtain ⟨r', t', h1', h2', h3', h4'⟩ := g' i
    exact ⟨r + r', t + t', h.add h1 h1', by rw [co_add, h2, h2', mul_add],
      by rw [co_add, h3, h3', mul_add], h4.add h4'⟩
  con c i := by
    rw [co_fr (Fr_alg j c)]
    split_ifs with hi
    · subst hi
      exact ⟨al c, al c, h.con c, by rw [neg_zero, Int.toNat_zero, pow_zero, one_mul],
        by rw [neg_zero, Int.toNat_zero, pow_zero, one_mul], (Le_al c).mono (by simpa using hN)⟩
    · exact ⟨0, 0, h.zero, by simp, by simp, Le.zero _ _⟩
  deg {f f'} g M := by
    rw [Le_iff_co (j := j), Le_iff_co (j := j)]
    refine forall_congr' fun i => ?_
    obtain ⟨r, t, h1, h2, h3, h4⟩ := g i
    rw [h2, h3, Le_mul_iff (pow_ne_zero _ ha0), Le_mul_iff (pow_ne_zero _ hb0), deg_pow wt ha0,
      deg_pow wt hb0, had, hbd]
    exact h.deg h1 _
  left f hf hfN := h.split_left ha hb hd hFT ha0 had f hf hfN
  right f hf hfN := by
    obtain ⟨g, hg⟩ := h.symm.split_left hb ha hd hFR hb0 hbd f hf hfN
    refine ⟨g, fun i => ?_⟩
    obtain ⟨t, r, h1, h2, h3, h4⟩ := hg i
    exact ⟨r, t, h1, h3, h2, (h.deg h1 _).mpr h4⟩
  mul {f f' g g' M M'} hf hg hM hM' hMM n := by
    choose r t h1 h2 h3 h4 using hf
    choose r' t' h1' h2' h3' h4' using hg
    have b1 : ∀ i : ℤ, Le wt (r i) (M - (-i).toNat * d - i * j.2) := fun i => by
      have := Le_co (j := j) hM i
      rw [h2, Le_mul_iff (pow_ne_zero _ ha0), deg_pow wt ha0, had] at this
      exact this.mono (by omega)
    have b2 : ∀ i : ℤ, Le wt (r' i) (M' - (-i).toNat * d - i * j.2) := fun i => by
      have := Le_co (j := j) hM' i
      rw [h2', Le_mul_iff (pow_ne_zero _ ha0), deg_pow wt ha0, had] at this
      exact this.mono (by omega)
    have hd0 : 0 ≤ d := le_trans (by positivity) hd
    let m : ℤ → ℕ := fun s => (-s).toNat + (-(n - s)).toNat - (-n).toNat
    have hm : ∀ s, (-s).toNat + (-(n - s)).toNat = (-n).toNat + m s := fun s => by
      simp only [m]; omega
    have b3 : ∀ s, Le wt (r s * r' (n - s))
        (N - ((-n).toNat + m s) * d - n * j.2) := fun s => by
      refine ((b1 s).mul (b2 (n - s))).mono ?_
      have : (((-s).toNat : ℤ) + ((-(n - s)).toNat : ℤ)) = (-n).toNat + m s := by
        exact_mod_cast hm s
      rw [← this]
      linarith
    have hw : ∀ s, 0 ≤ (((-n).toNat : ℤ) + m s) * d + n * j.2 := fun s => by
      have := w_nonneg (c := j.2) (by positivity) hd n ((-n).toNat + m s) (by omega)
      push_cast at this; exact this
    have hw0 := w_nonneg (c := j.2) (by positivity) hd n _ le_rfl
    have b4 : ∀ s, G (r s * r' (n - s)) (t s * t' (n - s)) := fun s => by
      refine h.mul (h1 s) (h1' (n - s)) (b1 s) (b2 (n - s)) ?_
      have e : (((-s).toNat : ℤ) + ((-(n - s)).toNat : ℤ)) = (-n).toNat + m s := by
        exact_mod_cast hm s
      have := hw s
      rw [← e] at this
      linarith
    have b5 : ∀ s, G (a ^ m s * (r s * r' (n - s))) (b ^ m s * (t s * t' (n - s))) := fun s =>
      h.powmul hR hd0 ha0 had hab (b4 s) (m s) (b3 s) (by linarith)
    refine ⟨∑ s ∈ exps j f ∪ exps j f', a ^ m s * (r s * r' (n - s)),
      ∑ s ∈ exps j f ∪ exps j f', b ^ m s * (t s * t' (n - s)), h.sum fun s _ => b5 s, ?_, ?_, ?_⟩
    · rw [co_mul Finset.subset_union_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h2, h2', ← mul_assoc (a ^ (-n).toNat), ← pow_add, ← hm, pow_add]; ring
    · rw [co_mul Finset.subset_union_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h3, h3', ← mul_assoc (b ^ (-n).toNat), ← pow_add, ← hm, pow_add]; ring
    · refine Le.sum fun s _ => ?_
      rw [Le_mul_iff (pow_ne_zero _ ha0), deg_pow wt ha0, had]
      exact (b3 s).mono (by linarith)

/-- adding to `T` a new variable of degree `> N` changes nothing in degrees `≤ N` -/
theorem Corr.poly (h : Corr N R T G) (hT : GD 1 T) {z : Ix} (hz : N < z.2) (hF : Fresh T z) :
    Corr N R (Poly T z) G where
  memR := h.memR
  memT g := le_Poly hF (h.memT g)
  leN := h.leN
  add := h.add
  mul := h.mul
  con := h.con
  deg := h.deg
  left := h.left
  right t ht hN := by
    refine h.right t ?_ hN
    have : Fr z t := by
      refine Fr_iff_co fun i hi => ?_
      by_contra h0
      have h1 : 0 < i := by
        by_contra h; exact h0 (ht.1 i (by omega))
      have h2 := deg_co h0
      have h3 := deg_le (by rintro rfl; simp at h0) hN
      have h4 := hT.nonneg (by norm_num) (ht.2 i)
      nlinarith
    have h5 := ht.2 0
    rwa [co_fr this, ite_eq_left rfl] at h5

/-- Atoms of degree `≤ N` correspond. -/
theorem Corr.atom (h : Corr N R T G) (hT : GD 1 T) {a b : A k}
    (g : G a b) (ha : Atom R a) (hd : UFDN.deg wt a = UFDN.deg wt b) : Atom T b := by
  have hb0 : b ≠ 0 := by
    rintro rfl; exact ha.2.1 (h.symm.zero_left g)
  refine ⟨h.memT g, hb0, hd ▸ ha.2.2.1, fun u hu v hv e => ?_⟩
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at e; exact hb0 e
  have hv0 : v ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact hb0 e
  have e1 := deg_mul wt hu0 hv0
  rw [← e] at e1
  have p1 := hT.nonneg (by norm_num) hu
  have p2 := hT.nonneg (by norm_num) hv
  have hbN := deg_le hb0 ((h.deg g N).mp (h.leN g))
  obtain ⟨u', hu'⟩ := h.right u hu ((le_deg wt u).mono (by omega))
  obtain ⟨v', hv'⟩ := h.right v hv ((le_deg wt v).mono (by omega))
  have lu := (h.deg hu' _).mpr (le_deg wt u)
  have lv := (h.deg hv' _).mpr (le_deg wt v)
  have g' := h.mul hu' hv' lu lv (by omega)
  rw [← e] at g'
  have e2 := h.symm.unique g g'
  have hu'0 : u' ≠ 0 := by rintro rfl; rw [zero_mul] at e2; exact ha.2.1 e2
  have hv'0 : v' ≠ 0 := by rintro rfl; rw [mul_zero] at e2; exact ha.2.1 e2
  have d1 := deg_le hu0 ((h.deg hu' _).mp (le_deg wt u'))
  have d2 := deg_le hv0 ((h.deg hv' _).mp (le_deg wt v'))
  rcases ha.2.2.2 u' (h.memR hu') v' (h.memR hv') e2 with h3 | h3
  · left; omega
  · right; omega

theorem Corr.deg_eq (h : Corr N R T G) {r t : A k} (g : G r t) (h0 : r ≠ 0) :
    UFDN.deg wt r = UFDN.deg wt t := by
  have ht : t ≠ 0 := by rintro rfl; exact h0 (h.symm.zero_left g)
  exact le_antisymm (deg_le h0 ((h.deg g _).mpr (le_deg wt t)))
    (deg_le ht ((h.deg g _).mp (le_deg wt r)))
end
end UFDN
