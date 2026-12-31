import NEUMANN.SectorC1
import NEUMANN.H1
/-! The sector over `H¹`: `μ₂` and `κ₁` agree with the `C¹` values, `u_c` exists for `0 < c < 14.5`, and
`c ∫_{∂Ω} u_c = P²/A + c g(c)`. -/
open MeasureTheory Set Filter RobinDisc
open scoped Real ENNReal Topology
namespace Neumann

lemma dom_S : Dom S := ⟨S_open, S_convex, S_bdd, _, S_ne⟩
lemma P_pos : 0 < perimeter S := by rw [perim_S]; norm_num

theorem muH : muTwoH S = muTwo S := muH_gen dom_S symm_S uo_cd uo_mean uo_pos
theorem kaH : kappaH S = kappaOne S := kaH_gen dom_S symm_S ue_cd ue_mean ue_pos

/-- Existence of `u_c`, with its boundary integral. -/
theorem sol_exists {c : ℝ} (h0 : 0 < c) (hc : c < 29/2) : ∃ u, IsSolH S c u ∧ c * bdryH S u = FR c := by
  have coer : ∀ z, SS.V z → (1 - c/(29/2)) * SS.D z z ≤ SS.B c z z ∧ SS.M z z ≤ SS.D z z := fun z hz => by
    have h1 := SS_coer z hz
    have h2 := SS.M0 z
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg h0.le (by norm_num : (0:ℝ) ≤ 29/2))
    rw [Sys.B]
    constructor
    · have e : c/(29/2) * (29/2 * SS.M z z) = c * SS.M z z := by ring
      linarith
    · linarith
  set d := 1 - c/(29/2) with hd
  have d0 : 0 < d := by rw [hd, sub_pos, div_lt_one (by norm_num)]; exact hc
  obtain ⟨z, hV, hmin, hE, hC⟩ := Sys.min_seq (S := SS) (SS_lowc hc.le) fun z hz =>
    (mul_nonneg d0.le (SS.D0 z)).trans (coer z hz).1
  -- the minimising sequence is Cauchy
  have t0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hVs : ∀ n m, SS.V (z n - z m) := fun n m => by
    have := Sys.V_comb (hV n) (hV m) 1 (-1)
    rwa [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
  have hD : ∀ n m, SS.D (z n - z m) (z n - z m) ≤ 2/d * (1/((n:ℝ)+1) + 1/((m:ℝ)+1)) := fun n m => by
    have h1 := (coer _ (hVs n m)).1.trans (hC n m)
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
  have cau : ∀ {E : Type} [NormedAddCommGroup E] (F : ℕ → E),
      (∀ n m, ‖F n - F m‖^2 ≤ 2/d * (1/((n:ℝ)+1) + 1/((m:ℝ)+1))) → CauchySeq F := fun F hF => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have t1 : Tendsto (fun n : ℕ => 4/d * (1/((n:ℝ)+1))) atTop (𝓝 0) := by simpa using t0.const_mul (4/d)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t1.eventually (gt_mem_nhds (pow_pos hε 2)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hF m n).trans_lt ?_)
    have a := hN m hm
    have b := hN n hn
    have e : 2/d * (1/((m:ℝ)+1) + 1/((n:ℝ)+1)) = (4/d * (1/((m:ℝ)+1)) + 4/d * (1/((n:ℝ)+1)))/2 := by ring
    rw [e]; linarith
  have c1 := cau (fun n => (cont_memLp dom_S (cd (z n)).continuous).toLp (z n).1) fun n m => by
    rw [toLp_M dom_S symm_S]; exact (coer _ (hVs n m)).2.trans (hD n m)
  have c2 := cau (fun n => (cont_memLp dom_S (grad_cont (cd (z n)))).toLp (gradient (z n).1)) fun n m => by
    rw [toLp_D dom_S symm_S]; exact hD n m
  obtain ⟨v, hv, tv⟩ := limit_H1 dom_S c1 c2
  -- add the constant
  set k := SS.l SS.e / (c * SS.M SS.e SS.e) with hk
  obtain ⟨hu, tu⟩ := add_const_H1 dom_S hv tv k
  let w : ℕ → C1 := fun n => z n + k • SS.e
  have hwz : ∀ n, (w n).1 = fun x => (z n).1 x + k := fun n => by
    ext x; change (z n).1 x + k * 1 = _; rw [mul_one]
  have tw : TendstoH1 S (fun n => (w n).1) (fun x => v x + k) := by simp only [hwz]; exact tu
  have wcd := fun n => cd (w n)
  have eqC : ∀ p : C1, dirH S (fun x => v x + k) p.1 - c * mass S (fun x => v x + k) p.1 = -bdryH S p.1 :=
    fun p => by
      have hp := c1_memH1 dom_S (cd p)
      have tp := tendsto_const_H1 dom_S (cd p)
      have s1 := dir_tendsto dom_S hu hp wcd (fun _ => cd p) tw tp
      have s2 := mass_tendsto dom_S hu hp wcd (fun _ => cd p) tw tp
      have s3 := (s1.sub (s2.const_mul c)).add_const (bdry S p.1)
      obtain ⟨q, hq, hfull⟩ := Sys.to_full (S := SS) h0 p
      have s4 : Tendsto (fun n => (dir S (w n).1 p.1 - c * mass S (w n).1 p.1 + bdry S p.1)^2) atTop (𝓝 0) := by
        have b1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1) * SS.B c q q) atTop (𝓝 0) := by
          simpa using t0.mul_const (SS.B c q q)
        refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) b1
        have := hE n q hq
        rw [← hfull (z n) (hV n)] at this
        exact this
      have s5 := tendsto_nhds_unique (s3.pow 2) s4
      have s6 := pow_eq_zero_iff (two_ne_zero) |>.1 s5
      rw [bdryH_c1 dom_S (cd p)]; linarith
  refine ⟨fun x => v x + k, ⟨hu, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := exists_c1 dom_S hp
    have r1 := dirH_tendsto dom_S hu hp (fun n => cd (f n)) hf
    have r2 := massH_tendsto dom_S hu hp (fun n => cd (f n)) hf
    have r3 := (bdry_tendsto dom_S P_pos hp (fun n => cd (f n)) hf).neg
    refine tendsto_nhds_unique ((r1.sub (r2.const_mul c)).congr fun n => ?_) r3
    rw [eqC (f n), bdryH_c1 dom_S (cd (f n))]
  · -- the boundary integral
    obtain ⟨-, -, -, t4⟩ := lims dom_S symm_S hu tw
    obtain ⟨t1, t2, -, t3⟩ := lims dom_S symm_S hv tv
    have a1 : Tendsto (fun n => SS.B c (z n) (z n)) atTop (𝓝 (dirH S v v - c * mass S v v)) :=
      t1.sub (t2.const_mul c)
    have a2 : Tendsto (fun n => SS.Ph c (z n)) atTop (𝓝 (SS.gR c)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hmin n).1) fun n => (hmin n).2
      simpa using t0.const_add (SS.gR c)
    have a3 := tendsto_nhds_unique a2 (a1.add (t3.const_mul 2))
    have a4 : (dirH S v v - c * mass S v v + bdryH S v)^2 = 0 := by
      refine tendsto_nhds_unique ((a1.add t3).pow 2) ?_
      have b1 := t0.mul a1
      rw [zero_mul] at b1
      exact squeeze_zero (fun _ => sq_nonneg _) (fun n => hE n _ (hV n)) b1
    have a5 := pow_eq_zero_iff (two_ne_zero) |>.1 a4
    have a6 : bdryH S (fun x => v x + k) = bdryH S v + k * SS.l SS.e := by
      refine tendsto_nhds_unique t4 ((t3.add_const _).congr fun n => ?_)
      change _ = SS.l (z n + k • SS.e)
      rw [map_add, map_smul, smul_eq_mul]
    have a7 : SS.gR c = bdryH S v := by linarith
    rw [a6, FR, a7, hk, SS_A, SS_P]
    field_simp; ring

end Neumann
