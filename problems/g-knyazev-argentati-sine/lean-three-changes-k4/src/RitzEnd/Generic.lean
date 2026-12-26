import RitzEnd.Hinge
import RitzEnd.Trace

/-! Assembly for generic data (paper, sections 4 and 5): choice of the crossing point,
change of side `M → -M`, and the majorisation. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ### Block form of a spectrum with zero-sum masses -/

private theorem sum_map_neg (l : List ℝ) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, neg_add_rev, add_comm]

/-- Positive block, `m` zeros, negated reversed block. -/
def signedBlocks (a b : List ℝ) (m : ℕ) : List ℝ :=
  a ++ List.replicate m 0 ++ b.reverse.map Neg.neg

theorem signedBlocks_sum (a b : List ℝ) (m : ℕ) :
    (signedBlocks a b m).sum = a.sum - b.sum := by
  simp [signedBlocks, sum_map_neg, sub_eq_add_neg]

private theorem signedBlocks_prefix {a b s : List ℝ} {m : ℕ}
    (ha : a.length = s.length) (hb : b.length = s.length) (hmass : a.sum = b.sum)
    (hA : ∀ j ≤ s.length, (a.take j).sum ≤ (s.take j).sum)
    (hB : ∀ j ≤ s.length, (b.take j).sum ≤ (s.take j).sum) :
    Majorized (signedBlocks a b m) (signedBlocks s s m) := by
  refine ⟨by simp [signedBlocks, ha, hb], by simp [signedBlocks_sum, hmass], ?_⟩
  intro j hj
  by_cases hjk : j ≤ s.length
  · simpa only [signedBlocks, List.append_assoc, List.take_append_of_le_length (ha.symm ▸ hjk),
      List.take_append_of_le_length hjk] using hA j hjk
  have hja : a.length ≤ j := by omega
  have hjs : s.length ≤ j := by omega
  change ((a ++ List.replicate m 0 ++ b.reverse.map Neg.neg).take j).sum ≤
    ((s ++ List.replicate m 0 ++ s.reverse.map Neg.neg).take j).sum
  rw [List.append_assoc, List.append_assoc, List.take_append (l₁ := a),
    List.take_append (l₁ := s), List.take_of_length_le hja, List.take_of_length_le hjs, ha]
  simp only [List.take_append, List.length_replicate, List.sum_append, List.take_replicate, List.sum_replicate,
    nsmul_zero, zero_add, ← List.map_take, sum_map_neg, List.take_reverse, List.sum_reverse]
  let q := s.length - (j - s.length - m)
  have hq : q ≤ s.length := Nat.sub_le _ _
  have hab := congrArg List.sum (List.take_append_drop q b)
  have hss := congrArg List.sum (List.take_append_drop q s)
  rw [List.sum_append] at hab hss
  rw [hb]
  change a.sum + -(b.drop q).sum ≤ s.sum + -(s.drop q).sum
  linarith [hB q hq]

private theorem prefix_le_of_getD (a s : List ℝ) (hlen : a.length = s.length)
    (hle : ∀ i < s.length, a.getD i 0 ≤ s.getD i 0) :
    ∀ j ≤ s.length, (a.take j).sum ≤ (s.take j).sum := by
  induction s generalizing a with
  | nil =>
    intro j hj
    have hj' : j = 0 := by simpa using hj
    subst j
    simp
  | cons x s ih =>
    cases a with
    | nil => simp at hlen
    | cons y a =>
      have hlen' : a.length = s.length := by simpa using hlen
      have hy : y ≤ x := hle 0 (by simp)
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have ht := ih a hlen' (fun i hi => hle (i+1) (Nat.succ_lt_succ hi)) j
          (Nat.le_of_succ_le_succ hj)
        exact add_le_add hy ht

/-- The coordinate estimates give the positive prefixes. The one-crossing estimate then gives
the negative prefixes, using the equality of positive and negative masses. -/
theorem majorized_of_spectral_blocks (hHinge : FiniteHinge) (a b s : List ℝ) (m : ℕ)
    (ha : a.length = s.length) (hb : b.length = s.length) (hmass : a.sum = b.sum)
    (hordB : b.SortedGE) (hordS : s.SortedGE)
    (hB : ∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) (hS : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1)
    (hA : ∀ i < s.length, a.getD i 0 ≤ s.getD i 0)
    (hcross : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      0 < countGap b s y → 0 ≤ countGap b s x) :
    Majorized (signedBlocks a b m) (signedBlocks s s m) := by
  have hpos := prefix_le_of_getD a s ha hA
  have hsum := hpos s.length le_rfl
  rw [← ha, List.take_length, ha, List.take_length] at hsum
  have hneg := hHinge b s hb hordB hordS hB hS (hmass ▸ hsum) hcross
  exact signedBlocks_prefix ha hb hmass hpos hneg

/-- A crossing at a single threshold implies the hypothesis of the finite hinge lemma.
The gap at the threshold itself can have either sign. -/
theorem hingeCrossing_of_cut (b s : List ℝ) (cut : ℝ)
    (hupper : ∀ x, cut < x → x < 1 → countGap b s x ≤ 0)
    (hlower : ∀ x, 0 < x → x < cut → 0 ≤ countGap b s x) :
    ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      0 < countGap b s y → 0 ≤ countGap b s x := by
  intro x y hx hxy hy hg
  have hycut : y ≤ cut := le_of_not_gt (fun h => (not_lt_of_ge (hupper y h hy)) hg)
  exact hlower x hx (hxy.trans_le hycut)

/-! ### Counting entries of sorted lists -/

theorem gen_above_ofFn {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    above (List.ofFn f) t = (Finset.univ.filter fun i => t < f i).card := by
  have h : ((List.ofFn f : List ℝ) : Multiset ℝ) = Finset.univ.val.map f :=
    (Fin.univ_val_map f).symm
  have h2 : ((above (List.ofFn f) t : ℕ)) =
      Multiset.card (Multiset.filter (fun x => t < x) ((List.ofFn f : List ℝ) : Multiset ℝ)) := by
    simp [above]
  rw [h2, h, Multiset.filter_map, Multiset.card_map]
  rfl

theorem above_append (l m : List ℝ) (t : ℝ) : above (l ++ m) t = above l t + above m t := by
  simp [above]

theorem above_reverse (l : List ℝ) (t : ℝ) : above l.reverse t = above l t := by
  simp [above, List.filter_reverse]

theorem above_eq_zero (l : List ℝ) (t : ℝ) (h : ∀ x ∈ l, x ≤ t) : above l t = 0 := by
  simp only [above, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
  exact h

theorem lt_getElem_iff_lt_above (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) (t : ℝ) :
    ∀ (i : ℕ) (hi : i < l.length), t < l[i] ↔ i < above l t := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    intro i hi
    by_cases ha : t < a
    · have e : above (a :: l) t = above l t + 1 := by simp [above, ha]
      rw [e]
      cases i with
      | zero => simp [ha]
      | succ i =>
        rw [List.getElem_cons_succ, ih hl.2 i (by simpa using hi), Nat.succ_lt_succ_iff]
    · have hall : ∀ x ∈ a :: l, x ≤ t := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact not_lt.mp ha
        · exact (hl.1 x hx).trans (not_lt.mp ha)
      rw [above_eq_zero _ _ hall]
      exact iff_of_false (not_lt.mpr (hall _ (List.getElem_mem hi))) (Nat.not_lt_zero _)

/-- A sorted list with `k` positive and `k` negative entries splits into blocks. -/
theorem blocks_of_counts (l : List ℝ) (k : ℕ) (hl : l.Pairwise (· ≥ ·)) (hk : 2 * k ≤ l.length)
    (hpos : above l 0 = k) (hneg : above (l.map Neg.neg) 0 = k) :
    let a := l.take k
    let b := ((l.map Neg.neg).reverse).take k
    l = signedBlocks a b (l.length - 2 * k) ∧ a.length = k ∧ b.length = k ∧
      (∀ x ∈ a, 0 < x) ∧ (∀ x ∈ b, 0 < x) ∧ b.SortedGE ∧
      above ((l.map Neg.neg).reverse) 0 = k := by
  intro a b
  set m := (l.map Neg.neg).reverse with hm
  have hmP : m.Pairwise (· ≥ ·) := by
    rw [hm, List.pairwise_reverse, List.pairwise_map]
    exact hl.imp fun h => neg_le_neg h
  have hmlen : m.length = l.length := by simp [hm]
  have hmabove : above m 0 = k := by rw [hm, above_reverse, hneg]
  have hP := lt_getElem_iff_lt_above l hl 0
  have hN := lt_getElem_iff_lt_above m hmP 0
  have hget : ∀ (i : ℕ) (hi : i < m.length), m[i] = -l[l.length - 1 - i]'(by omega) := by
    intro i hi
    simp [hm, List.getElem_reverse]
  have halen : a.length = k := by
    change (l.take k).length = k
    rw [List.length_take]
    omega
  have hblen : b.length = k := by
    change (m.take k).length = k
    rw [List.length_take]
    omega
  have hapos : ∀ x ∈ a, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [a, List.getElem_take]
    exact (hP i _).mpr (by omega)
  have hbpos : ∀ x ∈ b, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [b, List.getElem_take]
    exact (hN i _).mpr (by omega)
  have hbsort : b.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact hmP.sublist (List.take_sublist _ _)
  have htail : b.reverse.map Neg.neg = l.drop (l.length - k) := by
    have e : b = ((l.drop (l.length - k)).map Neg.neg).reverse := by
      simp only [b, List.take_reverse, List.length_map, List.map_drop]
    rw [e, List.reverse_reverse, List.map_map]
    have : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by
      funext x
      simp
    rw [this, List.map_id]
  have hmid : (l.drop k).take (l.length - 2 * k) = List.replicate (l.length - 2 * k) 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp; omega, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop] at hi
    simp only [List.getElem_take, List.getElem_drop]
    have h1 : ¬ (0 : ℝ) < l[k + i]'(by omega) := by
      rw [hP]
      omega
    have h2 : ¬ (0 : ℝ) < m[l.length - 1 - (k + i)]'(by omega) := by
      rw [hN]
      omega
    have e : l.length - 1 - (l.length - 1 - (k + i)) = k + i := by omega
    rw [hget] at h2
    simp only [e] at h2
    linarith
  refine ⟨?_, halen, hblen, hapos, hbpos, hbsort, hmabove⟩
  have hsplit : l = a ++ ((l.drop k).take (l.length - 2 * k) ++
      (l.drop k).drop (l.length - 2 * k)) := by
    rw [List.take_append_drop]
    exact (List.take_append_drop k l).symm
  have hdd : (l.drop k).drop (l.length - 2 * k) = l.drop (l.length - k) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [signedBlocks, htail, ← hmid, ← hdd, List.append_assoc]
  exact hsplit

/-! ### Matrix facts -/

private theorem reflect_isHermitian {k p : ℕ} (A : Mat k p) : (reflect A).IsHermitian := by
  have h : (projector A).IsHermitian := isHermitian_mul_conjTranspose_self A
  unfold reflect
  rw [two_mul]
  exact isHermitian_one.sub (h.add h)

private theorem diff_isHermitian {d k : ℕ} (X Y : Mat d k) {M N : Mat k k}
    (hM : M.IsHermitian) (hN : N.IsHermitian) : (diff X Y M N).IsHermitian :=
  (isHermitian_mul_mul_conjTranspose X hM).sub (isHermitian_mul_mul_conjTranspose Y hN)

private theorem trace_reflect {k p : ℕ} (A : Mat k p) (hA : Isometry A) :
    (reflect A).trace = (((k : ℝ) - 2 * (p : ℝ) : ℝ) : ℂ) := by
  have h : (projector A).trace = (p : ℂ) := by
    unfold projector
    rw [Matrix.trace_mul_comm, hA, Matrix.trace_one, Fintype.card_fin]
  rw [reflect, two_mul, Matrix.trace_sub, Matrix.trace_add, h, Matrix.trace_one,
    Fintype.card_fin]
  push_cast
  ring

private theorem trace_compress {d k : ℕ} (X : Mat d k) (hX : Isometry X) (M : Mat k k) :
    (X * M * Xᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX, Matrix.one_mul]

private theorem trace_eq_re {k : ℕ} {N : Mat k k} (hN : N.IsHermitian) :
    N.trace = ((N.trace.re : ℝ) : ℂ) := by
  have h : star N.trace = N.trace := by
    rw [← Matrix.trace_conjTranspose, hN.eq]
  exact (Complex.conj_eq_iff_re.mp h).symm

private theorem eigs_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian) :
    (eigs D hD).sum = D.trace.re := by
  have h : D.trace.re = ∑ i, hD.eigenvalues i := by
    rw [hD.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have h2 : ((eigs D hD : List ℝ) : Multiset ℝ) = Finset.univ.val.map hD.eigenvalues := by
    unfold eigs
    rw [← Multiset.coe_reverse, List.reverse_reverse, Multiset.sort_eq]
  rw [h, ← Multiset.sum_coe, h2]
  rfl

private theorem eigs_pairwise {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian) :
    (eigs D hD).Pairwise (· ≥ ·) := by
  unfold eigs
  rw [List.pairwise_reverse]
  exact Multiset.pairwise_sort _ _

private theorem sig_mem {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : 0 < sig c ∧ sig c < 1 := by
  refine ⟨?_, sig_lt_one hc.ne'⟩
  unfold sig
  apply Real.sqrt_pos.mpr
  nlinarith

private theorem sig_lt_sig_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v < 1) :
    sig u < sig v ↔ v < u := by
  unfold sig
  have hpos : 0 < 1 - v ^ 2 := by nlinarith
  rw [Real.sqrt_lt_sqrt_iff_of_pos hpos]
  constructor
  · intro h
    by_contra hle
    have : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu (not_lt.mp hle) 2
    linarith
  · intro h
    have : v ^ 2 < u ^ 2 := pow_lt_pow_left₀ h hv two_ne_zero
    linarith

private theorem sig_sig {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : sig (sig x) = x := by
  unfold sig
  rw [Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq hx]

/-! ### The certificate at an exact-trace crossing point -/

/-- The generic certificate once a crossing point with exact trace is known. -/
theorem cert_of_exact (h1 : Lemma1ClassInertia) (h2 : Formula2Counts) (h3 : Lemma2Coordinate)
    (h4 : Lemma3OneCrossing) (hHinge : FiniteHinge)
    {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (hg : GenericPrefix X Y A c)
    (uStar : ℝ) (Δ V : Fin k → Mat p p) (N : Mat k k) (hz : z uStar ≤ zHead c)
    (hu0 : 0 < uStar) (hu1 : uStar < 1) (hClass : Class c Δ) (hRec : Recursion A c uStar Δ V)
    (hInv : InverseOf (classPivot A c Δ) N)
    (htr : N.trace.re = (k : ℝ) - 2 * (p : ℝ)) :
    PrefixCertificateData X Y A (List.ofFn fun i => sig (c i)) := by
  have hg' := hg
  obtain ⟨hp, hpk, hd, hA, hP, hmono, hc⟩ := hg'
  obtain ⟨hX, hY, -, -, -, -⟩ := hP
  have hk : 0 < k := by omega
  obtain ⟨N', hN', hInv', hContr, hSplit⟩ := h1 X Y A c Δ hg hClass
  have e : N = N' :=
    (Matrix.inv_eq_right_inv hInv.1).symm.trans (Matrix.inv_eq_right_inv hInv'.1)
  subst e
  have hD : (diff X Y (reflect A) N).IsHermitian :=
    diff_isHermitian X Y (reflect_isHermitian A) hN'
  obtain ⟨hpos, hneg, hcount⟩ := h2 X Y A c Δ N hN' hD hg hClass hInv hSplit
  refine ⟨N, hN', hContr, ?_, hD, ?_⟩
  · rw [trace_eq_re hN', htr]
  set l := eigs _ hD with hl
  have hlen : l.length = d := K3.eigs_length _ _
  have hlP : l.Pairwise (· ≥ ·) := eigs_pairwise _ _
  have hsum : l.sum = 0 := by
    rw [hl, eigs_sum, diff, Matrix.trace_sub, trace_compress X hX, trace_compress Y hY,
      trace_reflect A hA, Complex.sub_re, Complex.ofReal_re, htr, sub_self]
  obtain ⟨hblocks, halen, hblen, hapos, hbpos, hbsort, hmabove⟩ :=
    blocks_of_counts l k hlP (by omega) hpos hneg
  set a := l.take k with ha
  set m := (l.map Neg.neg).reverse with hm
  set b := m.take k with hb
  set s := List.ofFn fun i => sig (c i) with hs
  have hslen : s.length = k := by simp [hs]
  have hsmem : ∀ x ∈ s, 0 < x ∧ x < 1 := by
    intro x hx
    rw [hs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact sig_mem (hc i).1 (hc i).2
  have hssort : s.SortedGE := by
    refine Antitone.sortedGE_ofFn fun i j hij => ?_
    unfold sig
    apply Real.sqrt_le_sqrt
    have := hmono.monotone hij
    nlinarith [(hc i).1, (hc j).1]
  have hsig : signedSpectrum d s = signedBlocks s s (l.length - 2 * k) := by
    have hf : s.filter (fun x => decide (0 < x)) = s :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hsmem x hx).1
    simp only [signedSpectrum, signedBlocks, hf, hslen, hlen]
  have habove_s : ∀ u : ℝ, 0 < u → u < 1 → above s (sig u) = below c u := by
    intro u hu hu'
    rw [hs, gen_above_ofFn]
    unfold below
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    exact sig_lt_sig_iff hu.le (hc i).1.le (hc i).2
  -- counts of the negative block
  have habove_b : ∀ t : ℝ, 0 ≤ t → above b t = above (l.map Neg.neg) t := by
    intro t ht
    have h0 : above (m.drop k) t = 0 := by
      have htot : above b 0 + above (m.drop k) 0 = k := by
        rw [← above_append, hb, List.take_append_drop]
        exact hmabove
      have hbk : above b 0 = k := by
        have : b.filter (fun x => decide (0 < x)) = b :=
          List.filter_eq_self.mpr fun x hx => decide_eq_true (hbpos x hx)
        rw [above, this, hblen]
      have hz0 : above (m.drop k) 0 = 0 := by omega
      simp only [above, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
        not_lt] at hz0 ⊢
      exact fun x hx => (hz0 x hx).trans ht
    have htot : above m t = above b t + above (m.drop k) t := by
      rw [← above_append, hb, List.take_append_drop]
    rw [← above_reverse (l.map Neg.neg), ← hm, htot, h0, add_zero]
  have hcut : ∀ u : ℝ, 0 < u → u < 1 →
      countGap b s (sig u) =
        (formIndex (form (minusForm A c Δ u)) : ℤ) - (below c u : ℤ) := by
    intro u hu hu'
    have hs0 : 0 ≤ sig u := Real.sqrt_nonneg _
    rw [countGap, habove_b _ hs0, habove_s u hu hu', (hcount u hu hu').2]
  have hc0 := (hc ⟨0, hk⟩)
  have hle : c ⟨0, hk⟩ ≤ uStar := by
    by_contra hlt
    rw [not_le] at hlt
    rw [trace_zHead_eq c ⟨0, hk⟩ rfl] at hz
    have : z (c ⟨0, hk⟩) < z uStar := by
      unfold z
      exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hlt hu0.le two_ne_zero)
    linarith
  have h3x := h4 X Y A c uStar Δ V hg hz hu0 hu1 hClass hRec
  -- the negative block lies in `[0, 1]`
  have hb01 : ∀ x ∈ b, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    refine ⟨(hbpos x hx).le, ?_⟩
    set u := c ⟨0, hk⟩ / 2 with hu
    have hu0' : 0 < u := by rw [hu]; linarith [hc0.1]
    have hu1' : u < 1 := by rw [hu]; linarith [hc0.2]
    have huc : u < c ⟨0, hk⟩ := by rw [hu]; linarith [hc0.1]
    have hbelow : below c u = 0 := by
      unfold below
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [not_lt]
      refine huc.le.trans (hmono.monotone ?_)
      rw [Fin.le_def]
      exact Nat.zero_le _
    have hidx := (h3x u hu0' hu1').1 (huc.trans_le hle)
    rw [hbelow, Nat.le_zero] at hidx
    have h0 : above b (sig u) = 0 := by
      rw [habove_b (sig u) (Real.sqrt_nonneg _), (hcount u hu0' hu1').2, hidx]
    simp only [above, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
      not_lt] at h0
    exact (h0 x hx).trans (sig_lt_one hu0'.ne').le
  -- individual bounds on the positive block
  have hind : ∀ i < s.length, a.getD i 0 ≤ s.getD i 0 := by
    intro i hi
    rw [hslen] at hi
    have hia : i < a.length := by omega
    have his : i < s.length := by omega
    have hil : i < l.length := by omega
    rw [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ his]
    have e1 : a[i] = l[i] := by simp only [ha, List.getElem_take]
    have e2 : s[i] = sig (c ⟨i, hi⟩) := by simp [hs]
    rw [e1, e2, ← not_lt, lt_getElem_iff_lt_above l hlP _ i hil, not_lt]
    have hci := hc ⟨i, hi⟩
    rw [(hcount _ hci.1 hci.2).1]
    refine (h3 X Y A c Δ hg hClass _ hci.1 hci.2).trans ?_
    unfold below
    have hsub : (Finset.univ.filter fun j => c j < c ⟨i, hi⟩) ⊆ Finset.Iio ⟨i, hi⟩ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      exact hmono.lt_iff_lt.mp hj.2
    exact (Finset.card_le_card hsub).trans (by rw [Fin.card_Iio])
  have hmass : a.sum = b.sum := by
    have h := congrArg List.sum hblocks
    rw [hsum, signedBlocks_sum] at h
    linarith
  have hcross : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      0 < countGap b s y → 0 ≤ countGap b s x := by
    have hsS := sig_mem hu0 hu1
    refine hingeCrossing_of_cut b s (sig uStar) ?_ ?_
    · intro x hx hx1
      have hx0 : 0 < x := hsS.1.trans hx
      have hux := sig_mem hx0 hx1
      have hlt : sig x < uStar := by
        rw [← sig_lt_sig_iff hu0.le hux.1.le hux.2, sig_sig hx0.le hx1.le]
        exact hx
      have h := hcut (sig x) hux.1 hux.2
      rw [sig_sig hx0.le hx1.le] at h
      rw [h]
      exact sub_nonpos.mpr (Int.ofNat_le.mpr ((h3x _ hux.1 hux.2).1 hlt))
    · intro x hx0 hx
      have hx1 : x < 1 := hx.trans hsS.2
      have hux := sig_mem hx0 hx1
      have hlt : uStar < sig x := by
        rw [← sig_lt_sig_iff hux.1.le hu0.le hu1, sig_sig hx0.le hx1.le]
        exact hx
      have h := hcut (sig x) hux.1 hux.2
      rw [sig_sig hx0.le hx1.le] at h
      rw [h]
      exact sub_nonneg.mpr (Int.ofNat_le.mpr ((h3x _ hux.1 hux.2).2 hlt))
  have hmaj := majorized_of_spectral_blocks hHinge a b s (l.length - 2 * k)
    (halen.trans hslen.symm) (hblen.trans hslen.symm) hmass hbsort hssort hb01
    (fun x hx => ⟨(hsmem x hx).1.le, (hsmem x hx).2.le⟩) hind hcross
  rw [← hblocks, ← hsig] at hmaj
  exact hmaj

/-! ### Choice of side -/

/-- The orthogonal complement of an isometry, as another isometry. -/
theorem exists_compl {k p : ℕ} (A : Mat k p) (hA : Isometry A) (hp : p ≤ k) :
    ∃ B : Mat k (k - p), Isometry B ∧ projector B = 1 - projector A := by
  classical
  let v : Fin k → EuclideanSpace ℂ (Fin k) := fun i =>
    if h : i.val < p then WithLp.toLp 2 (fun x => A x ⟨i.val, h⟩) else 0
  let S : Set (Fin k) := {i | i.val < p}
  have hon : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change i.val < p at hi
    change j.val < p at hj
    have h := congrFun (congrFun hA ⟨i.val, hi⟩) ⟨j.val, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have ei : S.domRestrict v ⟨i, hi⟩ = WithLp.toLp 2 (fun x => A x ⟨i.val, hi⟩) := dif_pos hi
    have ej : S.domRestrict v ⟨j, hj⟩ = WithLp.toLp 2 (fun x => A x ⟨j.val, hj⟩) := dif_pos hj
    have hsum : (∑ x, A x ⟨j.val, hj⟩ * star (A x ⟨i.val, hi⟩)) =
        ∑ x, (Aᴴ) ⟨i.val, hi⟩ x * A x ⟨j.val, hj⟩ :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [ei, ej, PiLp.inner_apply]
    change (∑ x, A x ⟨j.val, hj⟩ * star (A x ⟨i.val, hi⟩)) = _
    rw [hsum, h]
    simp [Fin.ext_iff]
  obtain ⟨bs, hbs⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Mat k k := Matrix.of fun x j => bs j x
  have hU : Uᴴ * U = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp bs.orthonormal i j
    rw [PiLp.inner_apply] at h
    simp only [RCLike.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hsplit : p + (k - p) = k := by omega
  let e : Fin (k - p) → Fin k := fun j => Fin.cast hsplit (Fin.natAdd p j)
  have he : Function.Injective e := fun i j h => by
    simpa [e, Fin.ext_iff] using h
  let B : Mat k (k - p) := U.submatrix id e
  refine ⟨B, ?_, ?_⟩
  · have h : Bᴴ * B = (Uᴴ * U).submatrix e e := by
      ext i j
      simp [B, Matrix.mul_apply]
    change Bᴴ * B = 1
    rw [h, hU, Matrix.submatrix_one e he]
  · have hfirst : ∀ (j : Fin p) (x : Fin k),
        U x (Fin.cast hsplit (Fin.castAdd (k - p) j)) = A x j := by
      intro j x
      have hmem : Fin.cast hsplit (Fin.castAdd (k - p) j) ∈ S := by
        change j.val < p
        exact j.isLt
      change bs _ x = _
      rw [hbs _ hmem]
      simp only [v]
      rw [dif_pos (show (Fin.cast hsplit (Fin.castAdd (k - p) j)).val < p from j.isLt)]
      rfl
    have hsum : projector A + projector B = 1 := by
      rw [← hU']
      ext x y
      rw [Matrix.add_apply, projector, projector, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.mul_apply]
      rw [← Equiv.sum_comp (finCongr hsplit) (fun j => U x j * Uᴴ j y), Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [finCongr_apply, conjTranspose_apply, hfirst]
    exact eq_sub_of_add_eq' hsum

private theorem classKernel_full {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (_hk : 0 < k)
    (i j : Fin k) :
    classKernel A c (fullDrops c) i j = (z (c (min i j)) : ℂ) * projector A i j := by
  have htel : ∀ (n : ℕ) (hn : n < k),
      zHead c - ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < ⟨n, hn⟩), gap c i =
        z (c ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : Finset.univ.filter (fun i : Fin k => i < ⟨0, hn⟩) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        exact Nat.not_lt_zero _
      rw [h0, Finset.sum_empty, sub_zero]
      exact trace_zHead_eq c ⟨0, hn⟩ rfl
    | succ n ih =>
      intro hn
      have hn' : n < k := Nat.lt_of_succ_lt hn
      have h0 : Finset.univ.filter (fun i : Fin k => i < ⟨n + 1, hn⟩) =
          insert ⟨n, hn'⟩ (Finset.univ.filter (fun i : Fin k => i < ⟨n, hn'⟩)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
          Fin.ext_iff]
        omega
      rw [h0, Finset.sum_insert (by simp)]
      have hg : gap c ⟨n, hn'⟩ = z (c ⟨n, hn'⟩) - z (c ⟨n + 1, hn⟩) := by
        unfold gap
        rw [dif_pos hn]
      rw [hg]
      linear_combination ih hn'
  have ht : truncLevel (p := p) c (fullDrops c) (min i j) =
      (z (c (min i j)) : ℂ) • (1 : Mat p p) := by
    unfold truncLevel fullDrops realScale
    rw [← Finset.sum_smul, ← sub_smul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      htel (min i j).val (min i j).isLt]
  rw [classKernel, of_apply, ht, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  rfl

/-- Negating the reflection negates the pivot of the untruncated certificate. -/
theorem classPivot_compl {k p q : ℕ} (A : Mat k p) (B : Mat k q) (c : Fin k → ℝ) (hk : 0 < k)
    (hc : ∀ i, 0 < c i) (hB : projector B = 1 - projector A) :
    classPivot B c (fullDrops c) = -classPivot A c (fullDrops c) := by
  ext i j
  have hentry : ∀ {r : ℕ} (C : Mat k r), classPivot C c (fullDrops c) i j =
      (1 : Mat k k) i j -
        2 * ((c i : ℂ) * ((z (c (min i j)) : ℂ) * projector C i j) * (c j : ℂ)) := by
    intro r C
    unfold classPivot diag
    rw [two_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      classKernel_full C c hk]
    ring
  rw [Matrix.neg_apply, hentry, hentry, hB, Matrix.sub_apply]
  by_cases h : i = j
  · subst h
    have hz : (c i : ℂ) * (z (c i) : ℂ) * (c i : ℂ) = 1 := by
      have : c i * z (c i) * c i = 1 := by
        unfold z
        field_simp [(hc i).ne']
      exact_mod_cast this
    rw [min_self, Matrix.one_apply_eq]
    linear_combination (-2 : ℂ) * hz
  · rw [Matrix.one_apply_ne h]
    ring

/-- A certificate for the complementary projection gives one for `A` after negating `N`. -/
theorem cert_neg {d k p q : ℕ} (X Y : Mat d k) (A : Mat k p) (B : Mat k q) (σ : List ℝ)
    (hpq : q + p = k) (hB : projector B = 1 - projector A)
    (h : PrefixCertificateData X Y B σ) : PrefixCertificateData X Y A σ := by
  obtain ⟨N, hN, hContr, htr, hD, hmaj⟩ := h
  have hrefl : reflect A = -reflect B := by
    unfold reflect
    rw [hB, two_mul, two_mul]
    abel
  have hdiff : diff X Y (reflect A) (-N) = -diff X Y (reflect B) N := by
    rw [hrefl]
    simp only [diff, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hD' : (diff X Y (reflect A) (-N)).IsHermitian := by
    rw [hdiff]
    exact hD.neg
  have heigs : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
      (hM' : (-M).IsHermitian), eigs (-M) hM' = ((eigs M hM).map Neg.neg).reverse := by
    intro n M hM hM'
    refine List.ext_getElem (by simp [K3.eigs_length]) fun i hi hi' => ?_
    have hin : i < n := by simpa [K3.eigs_length] using hi
    have h1 := K3.lk_eigs_neg M hM hM' i hin
    have h2 : n - 1 - i < (eigs M hM).length := by
      rw [K3.eigs_length]
      omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ h2] at h1
    rw [h1, List.getElem_reverse, List.getElem_map]
    simp only [List.length_map, K3.eigs_length]
  refine ⟨-N, hN.neg, ?_, ?_, hD', ?_⟩
  · intro i
    have hi := i.isLt
    rw [K3.lk_eigs_neg N hN hN.neg i.val hi, abs_neg]
    exact hContr ⟨k - 1 - i.val, by omega⟩
  · rw [Matrix.trace_neg, htr, ← Complex.ofReal_neg]
    congr 1
    have : (q : ℝ) + (p : ℝ) = (k : ℝ) := by exact_mod_cast hpq
    linear_combination (2 : ℝ) * this
  have hE : eigs _ hD' = ((eigs _ hD).map Neg.neg).reverse := by
    have hDn : (-diff X Y (reflect B) N).IsHermitian := hD.neg
    have e : eigs _ hD' = eigs _ hDn := by
      congr 1
    rw [e, heigs _ hD hDn]
  rw [hE]
  set l := eigs _ hD with hl
  set v := signedSpectrum d σ with hv
  have hvsym : (v.map Neg.neg).reverse = v := by
    have hnn : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by
      funext x
      simp
    simp only [hv, signedSpectrum, List.map_append, List.map_replicate, neg_zero,
      List.reverse_append, List.reverse_replicate, List.map_reverse, List.map_map, hnn,
      List.map_id, List.reverse_reverse, List.append_assoc]
  obtain ⟨hlen, hsum, hpre⟩ := hmaj
  have hmirror : ∀ (w : List ℝ) (j : ℕ),
      (((w.map Neg.neg).reverse).take j).sum = (w.take (w.length - j)).sum - w.sum := by
    intro w j
    rw [List.take_reverse, List.sum_reverse, List.length_map, ← List.map_drop, sum_map_neg]
    have := congrArg List.sum (List.take_append_drop (w.length - j) w)
    rw [List.sum_append] at this
    linarith
  refine ⟨by simp [hlen], ?_, ?_⟩
  · rw [List.sum_reverse, sum_map_neg, hsum]
    conv_rhs => rw [← hvsym, List.sum_reverse, sum_map_neg]
  · intro j hj
    conv_rhs => rw [← hvsym]
    rw [hmirror, hmirror, hsum, hlen]
    exact sub_le_sub_right (hpre _ (Nat.sub_le _ _)) _

/-! ### The generic certificate -/

/-- The generic certificate from the four lane A statements and the finite hinge lemma. -/
theorem genericPrefixCertificate_of (h1 : Lemma1ClassInertia) (h2 : Formula2Counts)
    (h3 : Lemma2Coordinate) (h4 : Lemma3OneCrossing) (hL4 : Lemma4TraceFamily)
    (hHinge : FiniteHinge) : GenericPrefixCertificate := by
  intro d k p X Y A c hg
  have hg' := hg
  obtain ⟨hp, hpk, hd, hA, hP, hmono, hc⟩ := hg'
  have hk : 0 < k := by omega
  set i0 : Fin k := ⟨0, hk⟩ with hi0
  have hc0 := hc i0
  have hClassF : ∀ q : ℕ, Class c (fullDrops (p := q) c) := fun q =>
    class_fullDrops c hmono.monotone fun i => (hc i).1
  -- one side, given that the untruncated trace is not above the target
  have side : ∀ (q : ℕ) (B : Mat k q), GenericPrefix X Y B c →
      ∀ N1 : Mat k k, InverseOf (classPivot B c (fullDrops c)) N1 →
      N1.trace.re ≤ (k : ℝ) - 2 * (q : ℝ) →
      PrefixCertificateData X Y B (List.ofFn fun i => sig (c i)) := by
    intro q B hgB N1 hN1 hle
    obtain ⟨N, hcont, hfam, hlow, v, hv, hfull⟩ := hL4 X Y B c i0 hgB rfl
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 ∈ Set.Ioo v 1 := Set.nonempty_Ioo.mpr hv.2
    have hcu : c i0 ≤ u1 := hv.1.trans hu1.1.le
    have eN : N u1 = N1 :=
      (Matrix.inv_eq_right_inv (hfull u1 hu1).1).symm.trans (Matrix.inv_eq_right_inv hN1.1)
    have htc : ContinuousOn (fun u => (N u).trace.re) (Set.Icc (c i0) u1) := by
      refine (Complex.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn
        (hcont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hu1.2⟩)
    have hmem : (k : ℝ) - 2 * (q : ℝ) ∈ Set.Icc ((N u1).trace.re) ((N (c i0)).trace.re) :=
      ⟨by rw [eN]; exact hle, hlow⟩
    obtain ⟨u, hu, htr⟩ := intermediate_value_Icc' hcu htc hmem
    have huIco : u ∈ Set.Ico (c i0) 1 := ⟨hu.1, hu.2.trans_lt hu1.2⟩
    obtain ⟨Δ, V, hClass, hRec, hInv⟩ := hfam u huIco
    have hu0 : 0 < u := hc0.1.trans_le hu.1
    have hz : z u ≤ zHead c := by
      rw [trace_zHead_eq c i0 rfl]
      exact trace_z_le_z hc0.1 hu.1
    exact cert_of_exact h1 h2 h3 h4 hHinge X Y B c hgB u Δ V (N u) hz hu0 huIco.2 hClass hRec
      hInv htr
  obtain ⟨N1, hN1h, hN1, -, -⟩ := h1 X Y A c (fullDrops c) hg (hClassF p)
  by_cases hle : N1.trace.re ≤ (k : ℝ) - 2 * (p : ℝ)
  · exact side p A hg N1 hN1 hle
  obtain ⟨B, hB, hBP⟩ := exists_compl A hA hpk.le
  have hgB : GenericPrefix X Y B c :=
    ⟨by omega, by omega, hd, hB, hP, hmono, hc⟩
  have hN1' : InverseOf (classPivot B c (fullDrops c)) (-N1) := by
    rw [InverseOf, classPivot_compl A B c hk (fun i => (hc i).1) hBP, neg_mul_neg, neg_mul_neg]
    exact hN1
  have hpq : k - p + p = k := by omega
  have hle' : (-N1).trace.re ≤ (k : ℝ) - 2 * ((k - p : ℕ) : ℝ) := by
    have : ((k - p : ℕ) : ℝ) + (p : ℝ) = (k : ℝ) := by exact_mod_cast hpq
    rw [Matrix.trace_neg, Complex.neg_re]
    linarith
  exact cert_neg X Y A B _ hpq hBP (side (k - p) B hgB (-N1) hN1' hle')

/-- The shared section 5 statement. -/
theorem section5Generic : Section5Generic := fun h1 h2 h3 h4 hL4 hHinge =>
  genericPrefixCertificate_of h1 h2 h3 h4 hL4 hHinge

/-- Lane B's two ingredients filled in: only lane A's four statements remain as hypotheses. -/
theorem genericPrefixCertificate (h1 : Lemma1ClassInertia) (h2 : Formula2Counts)
    (h3 : Lemma2Coordinate) (h4 : Lemma3OneCrossing) : GenericPrefixCertificate :=
  genericPrefixCertificate_of h1 h2 h3 h4 (lemma4TraceFamily h1) finiteHinge

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
