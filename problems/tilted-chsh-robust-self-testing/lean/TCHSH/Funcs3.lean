import TCHSH.Funcs2
/-! Correctness of the checker's functions, third part, and of whole programs. -/
open Finset
namespace TCHSH
open Eval

theorem c0_le {K L : Finset ℕ} {z : ℕ → ℝ} (g0 : Geo K L z) {t : TM} {X : ℝ} (h : Good K z t X) (h0 : t.e = 0)
    (hm : 1 ≤ 2 * c0 t - t.a) : ((2 * c0 t - t.a : ℕ) : ℝ) ≤ X * 2 ^ 60 := by
  obtain ⟨-, f, hf, ha, he⟩ := h
  have hd : c0 t = (f 0 + 2 ^ 159).toNat - 2 ^ 159 := by
    obtain ⟨N, hN⟩ := exists_range K
    have h1 := dig_pk hN hf.lt (mem_range.mp (hN g0.zero))
    rw [← hf.nat, if_pos g0.zero] at h1
    have h2 : Nat.land t.U S = dig 160 t.U 0 := by
      rw [S_eq]; unfold dig; rw [Nat.mul_zero, pow_zero, Nat.div_one]; exact Nat.and_two_pow_sub_one_eq_mod _ _
    rw [← h1, ← h2, ← H_eq]; rfl
  have h1 : ev K z f = f 0 + ev (K.erase 0) z f := by
    unfold ev; rw [← add_sum_erase K _ g0.zero, g0.one, mul_one]
  have h2 := abs_ev_le (fun i hi => g0.le i (g0.sub (mem_of_mem_erase hi))) f (A := K.erase 0)
  rw [cast_natAbs] at h2
  have h3 := add_sum_erase K (fun m => (f m).natAbs) g0.zero
  rw [ha] at h3; beta_reduce at h3
  set r := ∑ m ∈ K.erase 0, (f m).natAbs
  rw [h0, Nat.cast_zero] at he
  have h4 := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  have h5 : ((2 * c0 t - t.a : ℕ) : ℤ) ≤ f 0 - r := by omega
  have h6 : ((2 * c0 t - t.a : ℕ) : ℝ) ≤ f 0 - r := by exact_mod_cast h5
  rw [h4, h1]; linarith [(abs_le.mp h2).1]

section
variable {K L : Finset ℕ} {c : Cst} {z : ℕ → ℝ} {k : TM → Bool} (hc : CstFor K L c) (g0 : Geo K L z)
include hc g0

theorem sqrtStep_ok {x three : TM} {X T : ℝ} (hx : Good K z x X) (h3 : Good K z three T) : ∀ (n : ℕ) (r : TM), r.e = 0 →
    (∃ R, Good K z r R) → Eval.sqrtStep c x three n r k = true → ∃ r', r'.e = 0 ∧ (∃ R, Good K z r' R) ∧ k r' = true := by
  intro n
  induction n with
  | zero => intro r h0 hr h; exact ⟨r, h0, hr, h⟩
  | succ n ih =>
    rintro r h0 ⟨R, hr⟩ h
    obtain ⟨_, h1, h⟩ := mul_ok hc g0 hr hr h
    obtain ⟨_, h1, h⟩ := mul_ok hc g0 hx h1 h
    obtain ⟨_, h1, h⟩ := sub_ok hc h3 h1 h
    obtain ⟨_, h1, h⟩ := mul_ok hc g0 hr h1 h
    obtain ⟨_, h1, h⟩ := scale_ok hc g0 (r := 1 / 2) (by norm_num) h1 h
    exact ih _ rfl h1.exact h

omit hc in
theorem Good.abs_le' {t : TM} {X : ℝ} (h : Good K z t X) : |X| ≤ ((t.e + t.a : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := h.abs_le g0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)] at h1
  rw [le_div_iff₀ (by positivity)]; push_cast; linarith

theorem sqrt_ok {x : TM} {X : ℝ} {y0 : ℕ} (hx : Good K z x X) (h : Eval.sqrt c x y0 k = true) :
    ∃ r, Good K z r (√X) ∧ k r = true := by
  unfold Eval.sqrt at h
  obtain ⟨_, h3, -, h⟩ := con_ok hc g0 h
  obtain ⟨_, h1, -, h⟩ := con_ok hc g0 h
  obtain ⟨y, -, ⟨Y, hy⟩, h⟩ := sqrtStep_ok hc g0 hx h3 3 _ rfl h1.exact h
  obtain ⟨r, hr, h⟩ := mul_ok hc g0 hx hy h
  obtain ⟨R, hR⟩ := hr.exact
  obtain ⟨_, ht, h⟩ := mul_ok hc g0 hR hR h
  obtain ⟨d, hd, h⟩ := sub_ok hc ht hx h
  simp only [force_eq] at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : 1 ≤ 2 * c0 (exact r) - (exact r).a := Nat.le_of_ble_eq_true hb
  have h4 := c0_le g0 hR rfl hb
  have h5 := hd.abs_le' g0
  change k ⟨r.U, Nat.add (Nat.div (Nat.mul (Nat.add d.e d.a) O) (2 * c0 (exact r) - (exact r).a)) 1, r.a⟩ = true at h
  generalize 2 * c0 (exact r) - (exact r).a = m at *
  rw [O_eq] at h
  have hm : (0 : ℝ) < m := by exact_mod_cast hb
  have h6 := sqrt_near (m := (m : ℝ) / 2 ^ 60) (by positivity) (by rw [div_le_iff₀ (by positivity)]; exact h4) h5
  refine ⟨_, hR.near rfl ?_, h⟩
  have h7 : (d.e + d.a) * 2 ^ 60 < ((d.e + d.a) * 2 ^ 60 / m + 1) * m := by
    have := Nat.lt_div_mul_add (a := (d.e + d.a) * 2 ^ 60) (b := m) hb; linarith
  show _ ≤ (((d.e + d.a) * 2 ^ 60 / m + 1 : ℕ) : ℝ)
  generalize (d.e + d.a) * 2 ^ 60 / m + 1 = D at *
  have h8 : ((d.e + d.a : ℕ) : ℝ) * 2 ^ 60 ≤ D * m := by exact_mod_cast h7.le
  calc _ ≤ ((d.e + d.a : ℕ) : ℝ) / 2 ^ 60 / (m / 2 ^ 60) * 2 ^ 60 := by gcongr
    _ = ((d.e + d.a : ℕ) : ℝ) * 2 ^ 60 / m := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ hm]; exact h8

theorem poly_ok (hK : ∀ s ∈ slots, s ∈ K) : ∀ (l : List (ℕ × Bool × ℕ)) (r : TM), r.e = 0 → (∃ R, Good K z r R) →
    Eval.poly c l r k = true → ∃ r', r'.e = 0 ∧ (∃ R, Good K z r' R) ∧ k r' = true := by
  intro l
  induction l with
  | nil => intro r h0 hr h; exact ⟨r, h0, hr, h⟩
  | cons q l ih =>
    rintro r h0 ⟨R, hr⟩ h
    obtain ⟨t, ht, he, h⟩ := addm_ok hc hK hr h
    exact ih t (he.trans h0) ⟨_, ht⟩ h

theorem asin_ok (hK : ∀ s ∈ slots, s ∈ K) {x : TM} {X : ℝ} {l : List (ℕ × Bool × ℕ)} (hx : Good K z x X)
    (h : Eval.asin c x l k = true) : ∃ r, Good K z r (Real.arcsin X) ∧ k r = true := by
  unfold Eval.asin at h
  obtain ⟨_, h1, -, h⟩ := con_ok hc g0 h
  obtain ⟨r, h0, ⟨R, hr⟩, h⟩ := poly_ok hc g0 hK l _ rfl h1.exact h
  obtain ⟨hb, h⟩ := need_iff h
  have hb : r.a ≤ 1037629354146162278 := Nat.le_of_ble_eq_true hb
  obtain ⟨_, ht, h⟩ := sin_ok hc g0 hr h
  obtain ⟨d, hd, h⟩ := sub_ok hc ht hx h
  obtain ⟨hb', h⟩ := need_iff h
  have hb' : 20 * (d.e + d.a) ≤ O := Nat.le_of_ble_eq_true hb'
  rw [O_eq] at hb'; simp only [force_eq] at h
  have h1 := hr.abs_le' g0
  rw [h0, zero_add] at h1
  have h2 := hd.abs_le' g0
  have h3 : |R| ≤ 9 / 10 := h1.trans (by
    rw [div_le_iff₀ (by positivity)]
    have : (r.a : ℝ) ≤ 1037629354146162278 := by exact_mod_cast hb
    refine this.trans (by norm_num))
  have h4 := arcsin_near h3 (by
    rw [div_le_iff₀ (by positivity)]
    have : 20 * ((d.e + d.a : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hb'
    linarith) h2
  refine ⟨_, hr.near h0 ?_, h⟩
  show _ ≤ ((2 * (d.e + d.a) : ℕ) : ℝ)
  calc _ ≤ 2 * (((d.e + d.a : ℕ) : ℝ) / 2 ^ 60) * 2 ^ 60 := by gcongr
    _ = _ := by push_cast; field_simp

theorem var_ok (hK : ∀ s ∈ slots, s ∈ K) {s m r : ℕ} (h : Eval.var c s m r k = true) :
    ∃ t, Good K z t ((m : ℝ) / 2 ^ 60 + (r : ℝ) / 2 ^ 60 * z s) ∧ k t = true := by
  unfold Eval.var at h
  obtain ⟨_, h1, -, h⟩ := con_ok hc g0 h
  obtain ⟨t, ht, -, h⟩ := addm_ok hc hK h1 h
  exact ⟨t, ht, h⟩
end

/-- what one step of a program means for real numbers -/
inductive Sem (env : List ℝ) : Op → ℝ → Prop
  | add {i j X Y} : env[i]? = some X → env[j]? = some Y → Sem env (.add i j) (X + Y)
  | sub {i j X Y} : env[i]? = some X → env[j]? = some Y → Sem env (.sub i j) (X - Y)
  | mul {i j X Y} : env[i]? = some X → env[j]? = some Y → Sem env (.mul i j) (X * Y)
  | scale {i n X} {m d : ℕ} (r : ℝ) : |r * 2 ^ 60 - m| ≤ (d : ℝ) → env[i]? = some X → Sem env (.scale i n m d) (X * sg n r)
  | addc {i n X} {m d : ℕ} (r : ℝ) : |r * 2 ^ 60 - m| ≤ (d : ℝ) → env[i]? = some X → Sem env (.addc i n m d) (X + sg n r)
  | sin {i X} : env[i]? = some X → Sem env (.sin i) (Real.sin X)
  | cos {i X} : env[i]? = some X → Sem env (.cos i) (Real.cos X)
  | sinc {i X} : env[i]? = some X → Sem env (.sinc i) (Real.sinc X)
  | inv {i X} : env[i]? = some X → Sem env (.inv i) X⁻¹
  | sqrt {i h X} : env[i]? = some X → Sem env (.sqrt i h) (√X)
  | asin {i h X} : env[i]? = some X → Sem env (.asin i h) (Real.arcsin X)

/-- the result of a whole program -/
inductive Run : List ℝ → List Op → ℝ → Prop
  | nil {X env} : Run (X :: env) [] X
  | cons {env o l X Y} : Sem env o X → Run (X :: env) l Y → Run env (o :: l) Y

theorem get_ok {K : Finset ℕ} {z : ℕ → ℝ} {env : List TM} {env' : List ℝ} (h : List.Forall₂ (Good K z) env env') :
    ∀ {i : ℕ} {X : ℝ}, env'[i]? = some X → Good K z (Eval.get env i) X := by
  induction h with
  | nil => intro i X h; simp at h
  | cons h1 _ ih =>
    intro i X h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact h1
    | succ i => rw [List.getElem?_cons_succ] at h; exact ih h

section
variable {K L : Finset ℕ} {c : Cst} {z : ℕ → ℝ} (hc : CstFor K L c) (g0 : Geo K L z) (hK : ∀ s ∈ slots, s ∈ K)
include hc g0 hK

theorem step_ok {sq hs} {env : List TM} {env' : List ℝ} (he : List.Forall₂ (Good K z) env env') {k : TM → Bool} {o : Op} {X : ℝ}
    (hs' : Sem env' o X) (h : Eval.step c sq hs env k o = true) : ∃ r, Good K z r X ∧ k r = true := by
  cases hs' with
  | add h1 h2 => exact add_ok hc (get_ok he h1) (get_ok he h2) h
  | sub h1 h2 => exact sub_ok hc (get_ok he h1) (get_ok he h2) h
  | mul h1 h2 => exact mul_ok hc g0 (get_ok he h1) (get_ok he h2) h
  | scale r hr h1 => exact scale_ok hc g0 hr (get_ok he h1) h
  | addc r hr h1 => exact addc_ok hc g0 hr (get_ok he h1) h
  | sin h1 => exact sin_ok hc g0 (get_ok he h1) h
  | cos h1 => exact cos_ok hc g0 (get_ok he h1) h
  | sinc h1 => exact sinc_ok hc g0 (get_ok he h1) h
  | inv h1 => exact inv_ok hc g0 (get_ok he h1) h
  | sqrt h1 => exact sqrt_ok hc g0 (get_ok he h1) h
  | asin h1 => exact asin_ok hc g0 hK (get_ok he h1) h

theorem run_ok {sq hs} {k : TM → Bool} : ∀ {l : List Op} {env : List TM} {env' : List ℝ} {X : ℝ}, List.Forall₂ (Good K z) env env' →
    Run env' l X → Eval.run c sq hs k l env = true → ∃ r, Good K z r X ∧ k r = true := by
  intro l
  induction l with
  | nil =>
    intro env env' X he hr h
    cases hr; cases he with | cons h1 _ => exact ⟨_, h1, h⟩
  | cons o l ih =>
    intro env env' X he hr h
    cases hr with
    | cons h1 h2 =>
      obtain ⟨r, hr, h⟩ := step_ok hc g0 hK he h1 h
      exact ih (.cons hr he) h2 h
end

/-- a successful box check describes the program's value at every point of the box -/
theorem checkBox_ok {prog b sq hs p} (h : checkBox prog b sq hs p = true) {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    {V : ℝ} (hV : Run [((nth (0, 0) b 2).1 : ℝ) / 2 ^ 60 + ((nth (0, 0) b 2).2 : ℝ) / 2 ^ 60 * t,
      ((nth (0, 0) b 1).1 : ℝ) / 2 ^ 60 + ((nth (0, 0) b 1).2 : ℝ) / 2 ^ 60 * y,
      ((nth (0, 0) b 0).1 : ℝ) / 2 ^ 60 + ((nth (0, 0) b 0).2 : ℝ) / 2 ^ 60 * x] prog V) :
    ∃ r, Good K6 (mono x y t) r V ∧ p r = true := by
  unfold checkBox at h
  obtain ⟨c, hc, e⟩ := withCst_ok fun c => vars c b fun env => Eval.run c sq hs p prog env
  rw [e] at h
  have g0 := geo hx hy ht
  have hK : ∀ s ∈ slots, s ∈ K6 := fun s h => List.mem_toFinset.mpr h
  unfold vars at h
  obtain ⟨_, h1, h⟩ := var_ok hc g0 hK h
  obtain ⟨_, h2, h⟩ := var_ok hc g0 hK h
  obtain ⟨_, h3, h⟩ := var_ok hc g0 hK h
  rw [show mono x y t 196 = x by simp [mono]] at h1
  rw [show mono x y t 14 = y by simp [mono]] at h2
  rw [show mono x y t 1 = t by simp [mono]] at h3
  exact run_ok hc g0 hK (.cons h3 (.cons h2 (.cons h1 .nil))) hV h
end TCHSH
#print axioms TCHSH.checkBox_ok
