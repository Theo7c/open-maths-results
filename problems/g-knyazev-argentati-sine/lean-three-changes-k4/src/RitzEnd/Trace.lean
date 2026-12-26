import RitzEnd.Statement

/-! The trace family (paper, sections 3 and 4): the recursion at a crossing point `u`,
its continuity in `u`, the two ends, and `Lemma4TraceFamily`. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

/-! ### One elimination step -/

/-- The update `J(V, h/l)`, written without dividing by `l`. -/
def tStep {p : ℕ} (a : Mat 1 p) (V : Mat p p) (h l : ℝ) : Mat p p :=
  V - ((l / (h + l * ((a * V * aᴴ) 0 0).re) : ℝ) : ℂ) • (V * aᴴ * a * V)

theorem tStep_zero_V {p : ℕ} (a : Mat 1 p) (h l : ℝ) : tStep a 0 h l = 0 := by
  simp [tStep]

theorem tStep_zero_l {p : ℕ} (a : Mat 1 p) (V : Mat p p) (h : ℝ) : tStep a V h 0 = V := by
  simp [tStep]

theorem minimizeStep_eq_tStep {k p : ℕ} (A : Mat k p) (i : Fin k) (V : Mat p p) (h l : ℝ)
    (hl : l ≠ 0) : minimizeStep A i V (h / l) = tStep (oneRow A i) V h l := by
  have he : ∀ w : ℝ, 1 / (h / l + w) = l / (h + l * w) := by
    intro w
    rw [div_add' _ _ _ hl, one_div_div, mul_comm w l]
  simp only [minimizeStep, tStep, realScale, he]

theorem tStep_bounds {p : ℕ} (a : Mat 1 p) {V : Mat p p} {h l : ℝ} (hV : V.PosSemidef)
    (hh : 0 < h) (hl : 0 ≤ l) : 0 ≤ tStep a V h l ∧ tStep a V h l ≤ V := by
  set w : ℝ := ((a * V * aᴴ) 0 0).re with hw
  have haVa : (a * V * aᴴ).PosSemidef := hV.mul_mul_conjTranspose_same a
  have hd : (0 : ℂ) ≤ (a * V * aᴴ) 0 0 := haVa.diag_nonneg
  have hw0 : 0 ≤ w := (Complex.nonneg_iff.mp hd).1
  have hwC : (a * V * aᴴ) 0 0 = (w : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hd).2.symm)
  have hscal : a * V * aᴴ = (w : ℂ) • (1 : Mat 1 1) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [hwC]
  set t : ℝ := l / (h + l * w) with ht
  have hden : 0 < h + l * w := add_pos_of_pos_of_nonneg hh (mul_nonneg hl hw0)
  have ht0 : 0 ≤ t := div_nonneg hl hden.le
  have htw : 0 ≤ t - t ^ 2 * w := by
    have h1 : t * w ≤ 1 := by
      rw [ht, div_mul_eq_mul_div, div_le_one hden]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ht0
    nlinarith
  have hVH : Vᴴ = V := hV.isHermitian.eq
  set Q : Mat p p := V * aᴴ * a * V with hQ
  have hQpsd : Q.PosSemidef := by
    have e : Q = (a * V)ᴴ * (a * V) := by
      rw [hQ, conjTranspose_mul, hVH]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have hstep : tStep a V h l = V - (t : ℂ) • Q := rfl
  refine ⟨?_, ?_⟩
  · set L : Mat p p := 1 - (t : ℂ) • (V * aᴴ * a) with hL
    have hLH : Lᴴ = 1 - (t : ℂ) • (aᴴ * a * V) := by
      rw [hL, conjTranspose_sub, conjTranspose_one, conjTranspose_smul]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hVH, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_assoc]
    have hQQ : V * aᴴ * a * V * (aᴴ * a * V) = (w : ℂ) • Q := by
      have e : V * aᴴ * a * V * (aᴴ * a * V) = V * aᴴ * (a * V * aᴴ) * (a * V) := by
        simp only [Matrix.mul_assoc]
      rw [e, hscal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ]
      simp only [Matrix.mul_assoc]
    have hexp : L * V * Lᴴ = V - (t : ℂ) • Q - (t : ℂ) • Q + ((t : ℂ) ^ 2 * (w : ℂ)) • Q := by
      have h1 : L * V = V - (t : ℂ) • Q := by
        rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      have h2 : V * (aᴴ * a * V) = Q := by
        rw [hQ]
        simp only [Matrix.mul_assoc]
      have h3 : Q * (aᴴ * a * V) = (w : ℂ) • Q := hQQ
      rw [h1, hLH, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.smul_mul, h2, h3]
      module
    have hsplit : tStep a V h l = L * V * Lᴴ + ((t - t ^ 2 * w : ℝ) : ℂ) • Q := by
      rw [hstep, hexp]
      push_cast
      module
    rw [hsplit]
    exact Matrix.nonneg_iff_posSemidef.mpr
      ((hV.mul_mul_conjTranspose_same L).add (hQpsd.smul (by exact_mod_cast htw)))
  · rw [hstep, Matrix.le_iff, sub_sub_cancel]
    exact hQpsd.smul (by exact_mod_cast ht0)

/-! ### Spectral truncation -/

def traceDrop {p : ℕ} (g : ℝ) (Y : Mat p p) : Mat p p :=
  cfc (fun y : ℝ => min y g) Y

theorem spectralMin_eq_traceDrop {p : ℕ} {Y : Mat p p} (hY : Y.IsHermitian) (g : ℝ) :
    spectralMin hY g = traceDrop g Y := by
  rw [traceDrop, hY.cfc_eq]
  rfl

theorem traceDrop_bounds {p : ℕ} {Y : Mat p p} {g : ℝ} (hY : 0 ≤ Y) (hg : 0 ≤ g) :
    0 ≤ traceDrop g Y ∧ traceDrop g Y ≤ algebraMap ℝ (Mat p p) g ∧ traceDrop g Y ≤ Y := by
  have hHerm : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY
  refine ⟨cfc_nonneg (fun y hy => le_min (spectrum_nonneg_of_nonneg hY hy) hg), ?_, ?_⟩
  · exact cfc_le_algebraMap _ _ _ (fun y _ => min_le_right y g) (by fun_prop) hHerm
  · conv_rhs => rw [← cfc_id' ℝ Y hHerm]
    exact cfc_mono (fun y _ => min_le_left y g) (by fun_prop) (by fun_prop)

theorem traceDrop_eq_of_le {p : ℕ} {Y : Mat p p} {g : ℝ} (hY : 0 ≤ Y)
    (h : Y ≤ algebraMap ℝ (Mat p p) g) : traceDrop g Y = Y := by
  have hHerm : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY
  have hs := (le_algebraMap_iff_spectrum_le hHerm).mp h
  unfold traceDrop
  conv_rhs => rw [← cfc_id' ℝ Y hHerm]
  exact cfc_congr (fun y hy => min_eq_left (hs y hy))

theorem traceDrop_eq_scalar {p : ℕ} {Y : Mat p p} {g : ℝ} (hY : IsSelfAdjoint Y)
    (h : algebraMap ℝ (Mat p p) g ≤ Y) : traceDrop g Y = algebraMap ℝ (Mat p p) g := by
  have hs := (algebraMap_le_iff_le_spectrum hY).mp h
  unfold traceDrop
  rw [← cfc_const g Y hY]
  exact cfc_congr (fun y hy => min_eq_right (hs y hy))

theorem traceRemainder_bounds {p : ℕ} {Y : Mat p p} {h g : ℝ}
    (hY : 0 ≤ Y) (hle : Y ≤ algebraMap ℝ (Mat p p) h) :
    0 ≤ Y - traceDrop g Y ∧ Y - traceDrop g Y ≤ algebraMap ℝ (Mat p p) (max (h - g) 0) := by
  have hHerm : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY
  have hs := (le_algebraMap_iff_spectrum_le hHerm).mp hle
  have he : Y - traceDrop g Y = cfc (fun y : ℝ => y - min y g) Y := by
    rw [traceDrop, cfc_sub (fun y : ℝ => y) (fun y : ℝ => min y g) Y, cfc_id' ℝ Y hHerm]
  rw [he]
  refine ⟨cfc_nonneg (fun y _ => sub_nonneg.mpr (min_le_left _ _)),
    cfc_le_algebraMap _ _ _ (fun y hy => ?_) (by fun_prop) hHerm⟩
  rcases le_total y g with h' | h'
  · rw [min_eq_left h', sub_self]
    exact le_max_right _ _
  · rw [min_eq_right h']
    exact le_trans (sub_le_sub_right (hs y hy) g) (le_max_left _ _)

/-! ### Scalar functions of the crossing point -/

theorem z_continuousAt {u : ℝ} (hu : u ≠ 0) : ContinuousAt z u := by
  unfold z
  exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu)

theorem sig_continuous : Continuous sig := by
  unfold sig
  fun_prop

theorem sig_lt_one {u : ℝ} (hu : u ≠ 0) : sig u < 1 := by
  unfold sig
  rw [Real.sqrt_lt' one_pos]
  have : 0 < u ^ 2 := by positivity
  linarith

theorem lam_continuousAt {u : ℝ} (hu : u ≠ 0) : ContinuousAt lam u := by
  unfold lam
  exact (continuousAt_const.mul sig_continuous.continuousAt).div
    (continuousAt_const.sub sig_continuous.continuousAt) (sub_pos.mpr (sig_lt_one hu)).ne'

theorem lam_nonneg {u : ℝ} (hu : u ≠ 0) : 0 ≤ lam u :=
  div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sub_pos.mpr (sig_lt_one hu)).le

theorem trace_lam_pos {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : 0 < lam u := by
  have h : 0 < sig u := by
    unfold sig
    apply Real.sqrt_pos.mpr
    nlinarith
  exact div_pos (mul_pos two_pos h) (sub_pos.mpr (sig_lt_one hu.ne'))

/-! ### The recursion -/

/-- `zs` are the values `z(c_r)` and `a` the rows, both indexed by `ℕ`. -/
def recV {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) (u : ℝ) : ℕ → Mat p p
  | 0 => algebraMap ℝ (Mat p p) (max (zs 0 - z u) 0)
  | r + 1 =>
    let Y := tStep (a r) (recV a zs u r) (max (zs r - z u) 0) (lam u)
    Y - traceDrop (zs r - zs (r + 1)) Y

def recY {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) (u : ℝ) (r : ℕ) : Mat p p :=
  tStep (a r) (recV a zs u r) (max (zs r - z u) 0) (lam u)

theorem recV_succ {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) (u : ℝ) (r : ℕ) :
    recV a zs u (r + 1) = recY a zs u r - traceDrop (zs r - zs (r + 1)) (recY a zs u r) := rfl

private theorem recY_bounds_aux {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) {u : ℝ} (hu : u ≠ 0)
    (r : ℕ) (hV : 0 ≤ recV a zs u r ∧
      recV a zs u r ≤ algebraMap ℝ (Mat p p) (max (zs r - z u) 0)) :
    0 ≤ recY a zs u r ∧ recY a zs u r ≤ recV a zs u r := by
  unfold recY
  rcases (le_max_right (zs r - z u) 0).lt_or_eq with h | h
  · exact tStep_bounds _ (Matrix.nonneg_iff_posSemidef.mp hV.1) h (lam_nonneg hu)
  · have hz : recV a zs u r = 0 := by
      refine le_antisymm ?_ hV.1
      have h2 := hV.2
      rwa [← h, map_zero] at h2
    rw [hz, tStep_zero_V]
    exact ⟨le_rfl, le_rfl⟩

theorem recV_bounds {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs) {u : ℝ}
    (hu : u ≠ 0) (r : ℕ) :
    0 ≤ recV a zs u r ∧ recV a zs u r ≤ algebraMap ℝ (Mat p p) (max (zs r - z u) 0) := by
  induction r with
  | zero =>
    exact ⟨algebraMap_nonneg (Mat p p) (le_max_right _ _), le_rfl⟩
  | succ r ih =>
    have hY := recY_bounds_aux a zs hu r ih
    have h := traceRemainder_bounds (g := zs r - zs (r + 1)) hY.1 (hY.2.trans ih.2)
    have hz' : zs (r + 1) ≤ zs r := hz (Nat.le_succ r)
    have he : max (max (zs r - z u) 0 - (zs r - zs (r + 1))) 0 = max (zs (r + 1) - z u) 0 := by
      rcases le_total 0 (zs r - z u) with h0 | h0
      · rw [max_eq_left h0]
        congr 1
        ring
      · rw [max_eq_right h0, max_eq_right (by linarith : 0 - (zs r - zs (r + 1)) ≤ 0),
          max_eq_right (by linarith : zs (r + 1) - z u ≤ 0)]
    rw [he] at h
    exact h

theorem recY_bounds {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs) {u : ℝ}
    (hu : u ≠ 0) (r : ℕ) :
    0 ≤ recY a zs u r ∧ recY a zs u r ≤ recV a zs u r ∧
      recY a zs u r ≤ algebraMap ℝ (Mat p p) (max (zs r - z u) 0) := by
  have hV := recV_bounds a hz hu r
  have hY := recY_bounds_aux a zs hu r hV
  exact ⟨hY.1, hY.2, hY.2.trans hV.2⟩

theorem recV_eq_zero {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs) {u : ℝ}
    (hu : u ≠ 0) (r : ℕ) (h : zs r ≤ z u) : recV a zs u r = 0 := by
  have hV := recV_bounds a hz hu r
  refine le_antisymm ?_ hV.1
  have h2 := hV.2
  rwa [max_eq_right (sub_nonpos.mpr h), map_zero] at h2

/-! ### Continuity in the crossing point -/

private theorem continuousOn_tStep {p : ℕ} (a : Mat 1 p) {S : Set ℝ} {V : ℝ → Mat p p}
    {h l : ℝ → ℝ} (hV : ContinuousOn V S) (hh : ContinuousOn h S) (hl : ContinuousOn l S)
    (hh0 : ∀ u ∈ S, 0 ≤ h u) (hl0 : ∀ u ∈ S, 0 ≤ l u)
    (hVpos : ∀ u ∈ S, 0 ≤ V u) (hVzero : ∀ u ∈ S, h u = 0 → V u = 0) :
    ContinuousOn (fun u => tStep a (V u) (h u) (l u)) S := by
  intro u0 hu0
  rcases (hh0 u0 hu0).lt_or_eq with hpos | hzero
  · have hw : ContinuousWithinAt (fun u => ((a * V u * aᴴ) 0 0).re) S u0 := by
      have hc : Continuous fun M : Mat p p => ((a * M * aᴴ) 0 0).re :=
        Complex.continuous_re.comp
          (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem 0 0)
      exact hc.continuousAt.comp_continuousWithinAt (hV u0 hu0)
    have hQ : ContinuousWithinAt (fun u => V u * aᴴ * a * V u) S u0 := by
      have hc : Continuous fun M : Mat p p => M * aᴴ * a * M :=
        ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
          continuous_id
      exact hc.continuousAt.comp_continuousWithinAt (hV u0 hu0)
    have hw0 : 0 ≤ ((a * V u0 * aᴴ) 0 0).re := by
      have hps := (Matrix.nonneg_iff_posSemidef.mp (hVpos u0 hu0)).mul_mul_conjTranspose_same a
      exact (Complex.nonneg_iff.mp (hps.diag_nonneg (i := 0))).1
    have hden : h u0 + l u0 * ((a * V u0 * aᴴ) 0 0).re ≠ 0 :=
      (add_pos_of_pos_of_nonneg hpos (mul_nonneg (hl0 u0 hu0) hw0)).ne'
    have hcoef := (hl u0 hu0).div ((hh u0 hu0).add ((hl u0 hu0).mul hw)) hden
    exact (hV u0 hu0).sub ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      hcoef).smul hQ)
  · have hV0 : V u0 = 0 := hVzero u0 hu0 hzero.symm
    have h0 : tStep a (V u0) (h u0) (l u0) = 0 := by rw [hV0, tStep_zero_V]
    change Tendsto _ _ (𝓝 (tStep a (V u0) (h u0) (l u0)))
    rw [h0]
    have hlim : Tendsto (fun u => ‖V u‖) (𝓝[S] u0) (𝓝 0) := by
      have := (hV u0 hu0).norm
      change Tendsto (fun x => ‖V x‖) (𝓝[S] u0) (𝓝 ‖V u0‖) at this
      rwa [hV0, norm_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hb : 0 ≤ tStep a (V u) (h u) (l u) ∧ tStep a (V u) (h u) (l u) ≤ V u := by
      rcases (hh0 u hu).lt_or_eq with hp | hz
      · exact tStep_bounds a (Matrix.nonneg_iff_posSemidef.mp (hVpos u hu)) hp (hl0 u hu)
      · rw [hVzero u hu hz.symm, tStep_zero_V]
        exact ⟨le_rfl, le_rfl⟩
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le hb.1 hb.2

private theorem continuousOn_traceDrop {p : ℕ} (g : ℝ) {S : Set ℝ} {Y : ℝ → Mat p p}
    (hY : ContinuousOn Y S) (hsa : ∀ u ∈ S, IsSelfAdjoint (Y u)) :
    ContinuousOn (fun u => traceDrop g (Y u)) S := by
  unfold traceDrop
  exact ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) (fun y : ℝ => min y g) univ_mem hY hsa
    (by fun_prop)

theorem continuousOn_recV_recY {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs)
    {S : Set ℝ} (hS : ∀ u ∈ S, u ≠ 0) (r : ℕ) :
    ContinuousOn (fun u => recV a zs u r) S ∧ ContinuousOn (fun u => recY a zs u r) S := by
  have hzc : ContinuousOn z S := fun u hu => (z_continuousAt (hS u hu)).continuousWithinAt
  have hlc : ContinuousOn lam S := fun u hu => (lam_continuousAt (hS u hu)).continuousWithinAt
  have hhc : ∀ r, ContinuousOn (fun u => max (zs r - z u) 0) S := fun r =>
    (continuousOn_const.sub hzc).sup continuousOn_const
  have hY : ∀ r, ContinuousOn (fun u => recV a zs u r) S →
      ContinuousOn (fun u => recY a zs u r) S := by
    intro r hV
    refine continuousOn_tStep (a r) hV (hhc r) hlc (fun u _ => le_max_right _ _)
      (fun u hu => lam_nonneg (hS u hu)) (fun u hu => (recV_bounds a hz (hS u hu) r).1) ?_
    intro u hu h0
    exact recV_eq_zero a hz (hS u hu) r (by
      have := le_max_left (zs r - z u) 0
      linarith)
  have hV : ∀ r, ContinuousOn (fun u => recV a zs u r) S := by
    intro r
    induction r with
    | zero => exact (algebraMapCLM ℝ (Mat p p)).continuous.comp_continuousOn (hhc 0)
    | succ r ih =>
      simp only [recV_succ]
      exact (hY r ih).sub (continuousOn_traceDrop _ (hY r ih)
        (fun u hu => IsSelfAdjoint.of_nonneg (recY_bounds a hz (hS u hu) r).1))
  exact ⟨hV r, hY r (hV r)⟩

/-! ### The end `u = 1` -/

private theorem lam_one : lam 1 = 0 := by simp [lam, sig]

private theorem z_one : z 1 = 1 := by simp [z]

theorem recY_at_one {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (u : ℝ) (hu : u = 1) (r : ℕ)
    (h : recV a zs u r = algebraMap ℝ (Mat p p) (zs r - 1)) :
    recY a zs u r = algebraMap ℝ (Mat p p) (zs r - 1) := by
  rw [← h, recY, hu, lam_one, tStep_zero_l]

theorem recV_at_one {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs)
    (h1 : ∀ r, 1 < zs r) (r : ℕ) : recV a zs 1 r = algebraMap ℝ (Mat p p) (zs r - 1) := by
  induction r with
  | zero => rw [recV, z_one, max_eq_left (sub_nonneg.mpr (h1 0).le)]
  | succ r ih =>
    have hY := recY_at_one a 1 rfl r ih
    have hle : algebraMap ℝ (Mat p p) (zs r - zs (r + 1)) ≤ recY a zs 1 r := by
      rw [hY]
      exact algebraMap_mono (Mat p p) (by linarith [h1 (r + 1)])
    rw [recV_succ, traceDrop_eq_scalar
      (IsSelfAdjoint.of_nonneg (recY_bounds a hz one_ne_zero r).1) hle, hY, ← map_sub]
    congr 1
    ring

/-- Close to `u = 1` every drop is the full gap. -/
theorem eventually_full_drop {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs)
    (h1 : ∀ r, 1 < zs r) {c0 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) (r : ℕ) :
    ∀ᶠ u in 𝓝[Set.Icc c0 1] (1 : ℝ),
      traceDrop (zs r - zs (r + 1)) (recY a zs u r) =
        algebraMap ℝ (Mat p p) (zs r - zs (r + 1)) := by
  have hS : ∀ u ∈ Set.Icc c0 1, u ≠ 0 := fun u hu => (hc0.trans_le hu.1).ne'
  have h1S : (1 : ℝ) ∈ Set.Icc c0 1 := ⟨hc1.le, le_rfl⟩
  have hY1 := recY_at_one a 1 rfl r (recV_at_one a hz h1 r)
  have hlim := (continuousOn_recV_recY a hz hS r).2 1 h1S
  have hε : (0 : ℝ) < zs (r + 1) - 1 := sub_pos.mpr (h1 _)
  have hnear : ∀ᶠ u in 𝓝[Set.Icc c0 1] (1 : ℝ),
      ‖recY a zs u r - algebraMap ℝ (Mat p p) (zs r - 1)‖ < zs (r + 1) - 1 := by
    have := Metric.tendsto_nhds.mp hlim _ hε
    simpa only [dist_eq_norm, hY1] using this
  filter_upwards [hnear, self_mem_nhdsWithin] with u hu huS
  have hYsa : IsSelfAdjoint (recY a zs u r) :=
    IsSelfAdjoint.of_nonneg (recY_bounds a hz (hS u huS) r).1
  refine traceDrop_eq_scalar hYsa ?_
  have hd : IsSelfAdjoint (recY a zs u r - algebraMap ℝ (Mat p p) (zs r - 1)) :=
    hYsa.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all _))
  have hlow := hd.neg_algebraMap_norm_le_self
  have hmono : -algebraMap ℝ (Mat p p) (zs (r + 1) - 1) ≤
      -algebraMap ℝ (Mat p p) ‖recY a zs u r - algebraMap ℝ (Mat p p) (zs r - 1)‖ :=
    neg_le_neg (algebraMap_mono (Mat p p) hu.le)
  have h := add_le_add_left (hmono.trans hlow) (algebraMap ℝ (Mat p p) (zs r - 1))
  have e : -algebraMap ℝ (Mat p p) (zs (r + 1) - 1) + algebraMap ℝ (Mat p p) (zs r - 1) =
      algebraMap ℝ (Mat p p) (zs r - zs (r + 1)) := by
    rw [neg_add_eq_sub, ← map_sub]
    congr 1
    ring
  rwa [e, sub_add_cancel] at h

/-! ### The trace at the lowest crossing point -/

/-- With no drops the certificate has trace at least `k - 2p`. -/
theorem trace_ge_of_gram {k p : ℕ} (F : Mat k p)
    (hG : (Fᴴ * F - 1).PosSemidef) (N : Mat k k) (hN : (1 - 2 * (F * Fᴴ)) * N = 1) :
    (k : ℝ) - 2 * (p : ℝ) ≤ N.trace.re := by
  set G : Mat p p := Fᴴ * F with hGdef
  set M : Mat p p := (2 : ℂ) • G - 1 with hM
  have hM1 : (M - 1).PosSemidef := by
    have e : M - 1 = (2 : ℂ) • (G - 1) := by rw [hM]; module
    rw [e]
    exact hG.smul (by norm_num)
  have hMpd : M.PosDef := by
    have e : M = 1 + (M - 1) := by abel
    rw [e]
    exact Matrix.PosDef.one.add_posSemidef hM1
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMpd.isUnit
  set W : Mat p p := M⁻¹ with hW
  have hMW : M * W = 1 := Matrix.mul_nonsing_inv M hdet
  have hWM : W * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWH : Wᴴ = W := hMpd.inv.isHermitian.eq
  have hGW : (2 : ℂ) • (G * W) = 1 + W := by
    have e : M * W = (2 : ℂ) • (G * W) - W := by
      rw [hM, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [hMW] at e
    exact (eq_sub_iff_add_eq.mp e).symm
  have hinv : (1 - 2 * (F * Fᴴ)) * (1 - 2 * (F * W * Fᴴ)) = 1 := by
    have h2 : ∀ X : Mat k k, 2 * X = (2 : ℂ) • X := fun X => by
      rw [two_mul, two_smul]
    have hFF : F * Fᴴ * (F * W * Fᴴ) = F * (G * W) * Fᴴ := by
      rw [hGdef]
      simp only [Matrix.mul_assoc]
    have h4 : (2 : ℂ) • (F * (G * W) * Fᴴ) = F * Fᴴ + F * W * Fᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hGW, Matrix.mul_add, Matrix.mul_one,
        Matrix.add_mul]
    rw [h2, h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hFF, h4]
    module
  have hNe : N = 1 - 2 * (F * W * Fᴴ) := by
    have hl : N * (1 - 2 * (F * Fᴴ)) = 1 := mul_eq_one_comm.mp hN
    calc N = N * ((1 - 2 * (F * Fᴴ)) * (1 - 2 * (F * W * Fᴴ))) := by rw [hinv, mul_one]
      _ = (N * (1 - 2 * (F * Fᴴ))) * (1 - 2 * (F * W * Fᴴ)) := by rw [mul_assoc]
      _ = _ := by rw [hl, one_mul]
  have hW1 : (1 - W).PosSemidef := by
    have hsq : (1 - W)ᴴ * (1 - W) + Wᴴ * (M - 1) * W = 1 - W := by
      rw [conjTranspose_sub, conjTranspose_one, hWH, Matrix.mul_sub W M 1, hWM, Matrix.mul_one,
        Matrix.sub_mul (1 : Mat p p) W W, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [← hsq]
    exact (posSemidef_conjTranspose_mul_self _).add (hM1.conjTranspose_mul_mul_same W)
  have htrW : W.trace.re ≤ (p : ℝ) := by
    have h := (Complex.nonneg_iff.mp hW1.trace_nonneg).1
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
      Complex.natCast_re] at h
    linarith
  have htr : (F * W * Fᴴ).trace = (G * W).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGdef]
  have htrGW : 2 * (G * W).trace.re = (p : ℝ) + W.trace.re := by
    have h := congrArg (fun X : Mat p p => X.trace.re) hGW
    simpa [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one] using h
  have hfin : N.trace.re = (k : ℝ) - 2 * (G * W).trace.re := by
    rw [hNe, two_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      htr, Complex.sub_re, Complex.add_re, Complex.natCast_re]
    ring
  rw [hfin, htrGW]
  linarith

/-! ### Assembly of the trace family -/

theorem trace_zHead_eq {k : ℕ} (c : Fin k → ℝ) (i : Fin k) (hi : i.val = 0) : zHead c = z (c i) := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have : i = 0 := Fin.ext hi
    simp [zHead, List.ofFn_succ, this]

theorem trace_z_le_z {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : z y ≤ z x := by
  unfold z
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hxy 2)

theorem one_lt_z {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 1 < z x := by
  unfold z
  rw [lt_div_iff₀ (by positivity), one_mul]
  nlinarith

theorem class_fullDrops {k p : ℕ} (c : Fin k → ℝ) (hc : Monotone c) (h0 : ∀ i, 0 < c i) :
    Class c (fullDrops (p := p) c) := by
  intro i
  have hg : 0 ≤ gap c i := by
    unfold gap
    split
    · exact sub_nonneg.mpr (trace_z_le_z (h0 _) (hc (by
        rw [Fin.le_def]
        exact Nat.le_succ _)))
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (by exact_mod_cast hg)
  · rw [fullDrops, sub_self]
    exact Matrix.PosSemidef.zero

/-- `Lemma4TraceFamily`, using only lane A's `Lemma1ClassInertia` for invertibility. -/
theorem lemma4TraceFamily (hLemma1 : Lemma1ClassInertia) : Lemma4TraceFamily := by
  intro d k p X Y A c i0 hg hi0
  have hg' := hg
  obtain ⟨hp, hpk, hd, hA, hP, hmono, hc⟩ := hg'
  have hk : 0 < k := by omega
  let idx : ℕ → Fin k := fun r => ⟨min r (k - 1), by omega⟩
  let zs : ℕ → ℝ := fun r => z (c (idx r))
  let a : ℕ → Mat 1 p := fun r => oneRow A (idx r)
  have hidx : ∀ i : Fin k, idx i.val = i := fun i => Fin.ext (by
    have := i.isLt
    change min i.val (k - 1) = i.val
    omega)
  have hidx0 : idx 0 = i0 := by rw [← hi0, hidx]
  have hzs : ∀ i : Fin k, zs i.val = z (c i) := fun i => by simp only [zs, hidx]
  have hz : Antitone zs := by
    intro r s hrs
    refine trace_z_le_z (hc _).1 (hmono.monotone ?_)
    rw [Fin.le_def]
    change min r (k - 1) ≤ min s (k - 1)
    omega
  have h1 : ∀ r, 1 < zs r := fun r => one_lt_z (hc _).1 (hc _).2
  have hgap : ∀ i : Fin k, gap c i = zs i.val - zs (i.val + 1) := by
    intro i
    unfold gap
    split
    · next h =>
      have e : idx (i.val + 1) = ⟨i.val + 1, h⟩ := hidx ⟨i.val + 1, h⟩
      rw [hzs]
      simp only [zs, e]
    · next h =>
      have e : idx (i.val + 1) = idx i.val := Fin.ext (by
        have := i.isLt
        change min (i.val + 1) (k - 1) = min i.val (k - 1)
        omega)
      simp only [zs, e, sub_self]
  have hgap0 : ∀ i : Fin k, 0 ≤ gap c i := fun i => by
    rw [hgap]
    exact sub_nonneg.mpr (hz (Nat.le_succ _))
  set c0 := c i0 with hc0def
  have hc0 : 0 < c0 := (hc i0).1
  have hc01 : c0 < 1 := (hc i0).2
  have hS : ∀ u ∈ Set.Icc c0 1, u ≠ 0 := fun u hu => (hc0.trans_le hu.1).ne'
  have hIco : ∀ u ∈ Set.Ico c0 1, u ∈ Set.Icc c0 1 := fun u hu => ⟨hu.1, hu.2.le⟩
  let Δ : ℝ → Fin k → Mat p p := fun u i => traceDrop (gap c i) (recY a zs u i.val)
  let V : ℝ → Fin k → Mat p p := fun u i => recV a zs u i.val
  let N : ℝ → Mat k k := fun u => (classPivot A c (Δ u))⁻¹
  have hClass : ∀ u ∈ Set.Icc c0 1, Class c (Δ u) := by
    intro u hu i
    have hY := (recY_bounds a hz (hS u hu) i.val).1
    have h := traceDrop_bounds hY (hgap0 i)
    refine ⟨Matrix.nonneg_iff_posSemidef.mp h.1, ?_⟩
    have h2 := Matrix.le_iff.mp h.2.1
    rwa [Algebra.algebraMap_eq_smul_one] at h2
  have hInv : ∀ u ∈ Set.Icc c0 1, InverseOf (classPivot A c (Δ u)) (N u) := by
    intro u hu
    obtain ⟨N', hN', hinv, -⟩ := hLemma1 X Y A c (Δ u) hg (hClass u hu)
    have e : N u = N' := Matrix.inv_eq_right_inv hinv.1
    rw [e]
    exact hinv
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · have hΔ : ∀ i : Fin k, ContinuousOn (fun u => Δ u i) (Set.Icc c0 1) := fun i =>
      continuousOn_traceDrop _ (continuousOn_recV_recY a hz hS i.val).2
        (fun u hu => IsSelfAdjoint.of_nonneg (recY_bounds a hz (hS u hu) i.val).1)
    have htrunc : ∀ j : Fin k, ContinuousOn (fun u => truncLevel c (Δ u) j) (Set.Icc c0 1) :=
      fun j => continuousOn_const.sub (continuousOn_finsetSum _ fun i _ => hΔ i)
    have hker : ContinuousOn (fun u => classKernel A c (Δ u)) (Set.Icc c0 1) := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      have hcont : Continuous fun M : Mat p p => (A * M * Aᴴ) i j :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j
      exact hcont.comp_continuousOn (htrunc (min i j))
    have hpiv : ContinuousOn (fun u => classPivot A c (Δ u)) (Set.Icc c0 1) :=
      continuousOn_const.sub
        (continuousOn_const.mul ((continuousOn_const.mul hker).mul continuousOn_const))
    intro u hu
    have hu' := hIco u hu
    have hdet : (classPivot A c (Δ u)).det ≠ 0 := by
      have h := congrArg Matrix.det (hInv u hu').1
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact left_ne_zero_of_mul_eq_one h
    have hinvc : ContinuousAt Inv.inv (classPivot A c (Δ u)) :=
      continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet)
    have hw : ContinuousWithinAt (fun u => classPivot A c (Δ u)) (Set.Ico c0 1) u :=
      (hpiv u hu').mono fun v hv => hIco v hv
    exact hinvc.tendsto.comp hw
  · intro u hu
    have hu' := hIco u hu
    have hune := hS u hu'
    have hu0 : 0 < u := hc0.trans_le hu.1
    refine ⟨Δ u, V u, hClass u hu', ⟨?_, ?_, ?_, ?_⟩, hInv u hu'⟩
    · intro i hi
      have hii : i = i0 := Fin.ext (by omega)
      have hzu : z u ≤ z (c i) := by rw [hii]; exact trace_z_le_z hc0 hu.1
      change recV a zs u i.val = _
      rw [hi, recV]
      have e : zs 0 = z (c i) := by rw [← hi, hzs]
      rw [e, max_eq_left (sub_nonneg.mpr hzu), Algebra.algebraMap_eq_smul_one]
      rfl
    · intro i hi
      have hV : recV a zs u i.val = 0 := recV_eq_zero a hz hune _ (by rw [hzs]; exact hi)
      refine ⟨hV, ?_⟩
      have hY : recY a zs u i.val = 0 := by rw [recY, hV, tStep_zero_V]
      change traceDrop (gap c i) (recY a zs u i.val) = 0
      rw [hY]
      exact traceDrop_eq_of_le le_rfl (algebraMap_nonneg (Mat p p) (hgap0 i))
    · intro i hi
      have hg0 : gap c i = 0 := by
        unfold gap
        rw [dif_neg (by omega)]
      have h := traceDrop_bounds (recY_bounds a hz hune i.val).1 (le_refl (0 : ℝ))
      change traceDrop (gap c i) (recY a zs u i.val) = 0
      rw [hg0]
      exact le_antisymm (by simpa only [map_zero] using h.2.1) h.1
    · intro i hi hzi next Yi
      have hh : max (zs i.val - z u) 0 = z (c i) - z u := by
        rw [hzs, max_eq_left (sub_nonneg.mpr hzi.le)]
      have hYi : Yi = recY a zs u i.val := by
        change minimizeStep A i (recV a zs u i.val) ((z (c i) - z u) / lam u) = _
        rw [minimizeStep_eq_tStep _ _ _ _ _ (trace_lam_pos hu0 hu.2).ne', recY, hh]
        simp only [a, hidx]
      have hb := recY_bounds a hz hune i.val
      have hsa : IsSelfAdjoint (recY a zs u i.val) := IsSelfAdjoint.of_nonneg hb.1
      have hYH : Yi.IsHermitian := by
        rw [hYi]
        exact hsa
      refine ⟨⟨hYH, ?_⟩, ?_⟩
      · change traceDrop (gap c i) (recY a zs u i.val) = _
        split
        · rw [spectralMin_eq_traceDrop, hYi]
        · next hnext =>
          rw [hYi]
          refine traceDrop_eq_of_le hb.1 (hb.2.2.trans (algebraMap_mono (Mat p p) ?_))
          rw [hh, hgap, hzs]
          have e : zs (i.val + 1) = z (c next) := hzs next
          rw [e]
          exact sub_le_sub_left (not_lt.mp hnext) _
      · change recV a zs u (i.val + 1) = _
        rw [recV_succ, hYi]
        simp only [Δ, hgap]
  · have hzc0 : ∀ r, zs r ≤ z c0 := fun r => by
      have e : zs 0 = z c0 := by simp only [zs, hidx0, hc0def]
      rw [← e]
      exact hz (Nat.zero_le r)
    have hΔ0 : ∀ i, Δ c0 i = 0 := by
      intro i
      have hV : recV a zs c0 i.val = 0 := recV_eq_zero a hz hc0.ne' _ (hzc0 _)
      have hY : recY a zs c0 i.val = 0 := by rw [recY, hV, tStep_zero_V]
      change traceDrop (gap c i) (recY a zs c0 i.val) = 0
      rw [hY]
      exact traceDrop_eq_of_le le_rfl (algebraMap_nonneg (Mat p p) (hgap0 i))
    set F : Mat k p := ((c0⁻¹ : ℝ) : ℂ) • (diag c * A) with hF
    have hDH : (diag c)ᴴ = diag c := by
      unfold diag
      rw [diagonal_conjTranspose]
      congr 1
      funext i
      simp
    have hFH : Fᴴ = ((c0⁻¹ : ℝ) : ℂ) • (Aᴴ * diag c) := by
      rw [hF, conjTranspose_smul, conjTranspose_mul, hDH, Complex.star_def, Complex.conj_ofReal]
    have hz0 : ((c0⁻¹ : ℝ) : ℂ) * ((c0⁻¹ : ℝ) : ℂ) = ((z c0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      unfold z
      rw [one_div, ← inv_pow, sq]
    have hker : classKernel A c (Δ c0) = ((z c0 : ℝ) : ℂ) • (A * Aᴴ) := by
      have ht : ∀ j, truncLevel c (Δ c0) j = ((z c0 : ℝ) : ℂ) • (1 : Mat p p) := by
        intro j
        rw [truncLevel, Finset.sum_eq_zero (fun i _ => hΔ0 i), sub_zero, trace_zHead_eq c i0 hi0]
        rfl
      ext i j
      simp only [classKernel, of_apply, ht, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hpiv : classPivot A c (Δ c0) = 1 - 2 * (F * Fᴴ) := by
      rw [classPivot, hker, hFH, hF]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz0, Matrix.mul_assoc]
    have hG : (Fᴴ * F - 1).PosSemidef := by
      set E : Mat k k := Matrix.diagonal fun i => (((c i / c0) ^ 2 - 1 : ℝ) : ℂ) with hE
      have hEpsd : E.PosSemidef := by
        refine PosSemidef.diagonal fun i => ?_
        have hle : c0 ≤ c i := by
          refine hmono.monotone ?_
          rw [Fin.le_def, hi0]
          exact Nat.zero_le _
        have h1le : (1 : ℝ) ≤ c i / c0 := (one_le_div hc0).mpr hle
        have : (0 : ℝ) ≤ (c i / c0) ^ 2 - 1 := by nlinarith
        change (0 : ℂ) ≤ (((c i / c0) ^ 2 - 1 : ℝ) : ℂ)
        exact_mod_cast this
      have hsq : ((z c0 : ℝ) : ℂ) • (diag c * diag c) = 1 + E := by
        unfold diag
        rw [hE, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, ← diagonal_smul]
        congr 1
        funext i
        have : z c0 * (c i * c i) = 1 + ((c i / c0) ^ 2 - 1) := by
          unfold z
          field_simp
          ring
        simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_one] using congrArg (fun x : ℝ => (x : ℂ)) this
      have e : Fᴴ * F - 1 = Aᴴ * E * A := by
        have h1' : Fᴴ * F = Aᴴ * (((z c0 : ℝ) : ℂ) • (diag c * diag c)) * A := by
          rw [hFH, hF]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz0, Matrix.mul_assoc]
        rw [h1', hsq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hA, add_sub_cancel_left]
      rw [e]
      exact hEpsd.conjTranspose_mul_mul_same A
    refine trace_ge_of_gram F hG (N c0) ?_
    rw [← hpiv]
    exact (hInv c0 ⟨le_rfl, hc01.le⟩).1
  · have hall : ∀ᶠ u in 𝓝[Set.Icc c0 1] (1 : ℝ), ∀ i : Fin k,
        Δ u i = fullDrops c i := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [eventually_full_drop a hz h1 hc0 hc01 i.val] with u hu
      change traceDrop (gap c i) (recY a zs u i.val) = _
      rw [hgap, hu, Algebra.algebraMap_eq_smul_one, fullDrops, hgap]
      rfl
    have hleft : ∀ᶠ u in 𝓝[<] (1 : ℝ), ∀ i : Fin k, Δ u i = fullDrops c i := by
      have : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc c0 1] (1 : ℝ) := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hc01]
        exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
      exact this hall
    obtain ⟨v, hv, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hleft
    refine ⟨max v c0, ⟨le_max_right _ _, max_lt hv hc01⟩, fun u hu => ?_⟩
    have huv : u ∈ Set.Ioo v 1 := ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
    have hfull : Δ u = fullDrops c := funext (hsub huv)
    have huS : u ∈ Set.Icc c0 1 := ⟨((le_max_right _ _).trans_lt hu.1).le, hu.2.le⟩
    rw [← hfull]
    exact hInv u huS

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
