import SII11.Block
import SII11.Abs

/-! # Section 3: the uncountable ring `RR`, with limits along ultrafilters

The blocks are `V_{p,q}` for ALL pairs `p, q ≥ 1` (index `(m, n)` for `p = m+1`, `q = n+1`).
"Eventually" is taken along a filter for which both orders `p < q`, `q < p` are always met and
sequences depending on `p` only, or on `q` only, with values in a finite field, are eventually
constant with the same value. -/

set_option linter.unusedSectionVars false

namespace SII11
open Filter Matrix

/-- A nonprincipal ultrafilter on `ℕ`. -/
noncomputable def W : Ultrafilter ℕ := hyperfilter ℕ

/-- The filter on pairs. -/
noncomputable def FF : Filter (ℕ × ℕ) :=
  (W : Filter ℕ).curry W ⊔ map Prod.swap ((W : Filter ℕ).curry W)

theorem ev_iff {P : ℕ × ℕ → Prop} : (∀ᶠ n in FF, P n) ↔
    (∀ᶠ a in (W : Filter ℕ), ∀ᶠ b in (W : Filter ℕ), P (a, b)) ∧
    (∀ᶠ a in (W : Filter ℕ), ∀ᶠ b in (W : Filter ℕ), P (b, a)) := by
  rw [FF, eventually_sup, eventually_map, eventually_curry_iff, eventually_curry_iff]; rfl

theorem ev_fst {P : ℕ → Prop} (h : ∀ᶠ a in (W : Filter ℕ), P a) : ∀ᶠ n in FF, P n.1 :=
  ev_iff.2 ⟨h.mono fun _ ha => Eventually.of_forall fun _ => ha, Eventually.of_forall fun _ => h⟩

theorem ev_snd {P : ℕ → Prop} (h : ∀ᶠ a in (W : Filter ℕ), P a) : ∀ᶠ n in FF, P n.2 :=
  ev_iff.2 ⟨Eventually.of_forall fun _ => h, h.mono fun _ ha => Eventually.of_forall fun _ => ha⟩

theorem W_gt (k : ℕ) : ∀ᶠ a in (W : Filter ℕ), k < a := by
  have h : (W : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  exact h (eventually_gt_atTop k)

theorem FF_lt {P : ℕ × ℕ → Prop} (h : ∀ᶠ n in FF, P n) : ∃ n, P n ∧ n.1 < n.2 := by
  obtain ⟨a, ha⟩ := (ev_iff.1 h).1.exists
  obtain ⟨b, hb, hab⟩ := (ha.and (W_gt a)).exists
  exact ⟨(a, b), hb, hab⟩

theorem FF_gt {P : ℕ × ℕ → Prop} (h : ∀ᶠ n in FF, P n) : ∃ n, P n ∧ n.2 < n.1 := by
  obtain ⟨a, ha⟩ := (ev_iff.1 h).2.exists
  obtain ⟨b, hb, hab⟩ := (ha.and (W_gt a)).exists
  exact ⟨(b, a), hb, hab⟩

variable (F : Type*) [Field F]

/-- The product of all `End V_{p,q}`. -/
abbrev Q := ∀ n : ℕ × ℕ, Matrix (Bas (n.1 + 1) (n.2 + 1)) (Bas (n.1 + 1) (n.2 + 1)) F
/-- Sequences of vectors in `F^1, F^2, ..`. -/
abbrev Vc := ∀ m : ℕ, Fin (m + 1) → F
/-- The product of all `End F^m`. -/
abbrev PP := ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) F
/-- `U` and `U*`. -/
abbrev UU := Vc F × Vc F × F
/-- Block-diagonal data. -/
abbrev BB := PP F × PP F × F

/-- Eventual equality. -/
def cn : RingCon (Q F) where
  r a b := ∀ᶠ n in FF, a n = b n
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun h => h.mono fun _ => Eq.symm,
    fun h h' => (h.and h').mono fun _ hh => hh.1.trans hh.2⟩
  add' h h' := (h.and h').mono fun _ hh => congrArg₂ (· + ·) hh.1 hh.2
  mul' h h' := (h.and h').mono fun _ hh => congrArg₂ (· * ·) hh.1 hh.2

/-- `Q` modulo eventual equality. -/
abbrev TT := (cn F).Quotient

/-- The quotient map. -/
def pr : Q F →ₐ[F] TT F := (cn F).mkₐ F

variable {F}

theorem pr_eq {a b : Q F} : pr F a = pr F b ↔ ∀ᶠ n in FF, a n = b n := RingCon.eq (cn F)

theorem pr_surj (t : TT F) : ∃ a, pr F a = t := Quotient.exists_rep t

/-- The `n`-th vector of `(f, g, c)`. -/
def vec (u : UU F) (n : ℕ × ℕ) : Bas (n.1 + 1) (n.2 + 1) → F :=
  Sum.elim (u.1 n.1) (Sum.elim (u.2.1 n.2) fun _ => u.2.2)

theorem vec_add (u v : UU F) (n) : vec (u + v) n = vec u n + vec v n := by
  ext (i | i | i) <;> rfl
theorem vec_smul (c : F) (u : UU F) (n) : vec (c • u) n = c • vec u n := by
  ext (i | i | i) <;> rfl

/-- The products `u v`. -/
def out : UU F →ₗ[F] UU F →ₗ[F] Q F :=
  LinearMap.mk₂ F (fun u v n => vecMulVec (vec u n) (vec v n))
    (fun _ _ _ => by funext n; simp [vec_add, add_vecMulVec])
    (fun _ _ _ => by funext n; simp [vec_smul, smul_vecMulVec])
    (fun _ _ _ => by funext n; simp [vec_add, vecMulVec_add])
    (fun _ _ _ => by funext n; simp [vec_smul, vecMulVec_smul])

theorem out_apply (u v : UU F) (n) : out u v n = vecMulVec (vec u n) (vec v n) := rfl

/-- The products `u v` modulo eventual equality. -/
def mu : UU F →ₗ[F] UU F →ₗ[F] TT F := out.compr₂ (pr F).toLinearMap

theorem mu_apply (u v : UU F) : mu u v = pr F (out u v) := rfl

section Lim
variable [Finite F]

theorem exists_lim (g : ℕ → F) : ∃ c, ∀ᶠ m in (W : Filter ℕ), g m = c := by
  obtain ⟨c, hc⟩ := (W.map g).eq_pure_of_finite
  refine ⟨c, ?_⟩
  have : ({c} : Set F) ∈ W.map g := by rw [hc]; exact Set.mem_singleton c
  exact this

theorem lim_unique {g : ℕ → F} {c d : F} (h : ∀ᶠ m in (W : Filter ℕ), g m = c)
    (h' : ∀ᶠ m in (W : Filter ℕ), g m = d) : c = d := by
  obtain ⟨m, h1, h2⟩ := (h.and h').exists
  exact h1.symm.trans h2

/-- The eventual value. -/
noncomputable def lm : (ℕ → F) →ₗ[F] F where
  toFun g := (exists_lim g).choose
  map_add' f g := lim_unique (exists_lim _).choose_spec
    (((exists_lim f).choose_spec.and (exists_lim g).choose_spec).mono fun _ h =>
      congrArg₂ (· + ·) h.1 h.2)
  map_smul' c f := lim_unique (exists_lim _).choose_spec
    ((exists_lim f).choose_spec.mono fun _ h => congrArg (c * ·) h)

theorem lm_spec (g : ℕ → F) : ∀ᶠ m in (W : Filter ℕ), g m = lm g := (exists_lim g).choose_spec

/-- The pairing `<v, u>`. -/
noncomputable def bt : UU F →ₗ[F] UU F →ₗ[F] F :=
  LinearMap.mk₂ F (fun v u => lm (fun m => v.1 m ⬝ᵥ u.1 m) + lm (fun m => v.2.1 m ⬝ᵥ u.2.1 m)
      + v.2.2 * u.2.2)
    (fun v v' u => by
      have h1 : (fun m => (v + v').1 m ⬝ᵥ u.1 m)
        = (fun m => v.1 m ⬝ᵥ u.1 m) + fun m => v'.1 m ⬝ᵥ u.1 m := by
          funext m; simp [add_dotProduct]
      have h2 : (fun m => (v + v').2.1 m ⬝ᵥ u.2.1 m)
        = (fun m => v.2.1 m ⬝ᵥ u.2.1 m) + fun m => v'.2.1 m ⬝ᵥ u.2.1 m := by
          funext m; simp [add_dotProduct]
      rw [h1, h2, map_add, map_add]; simp only [Prod.snd_add]; ring)
    (fun c v u => by
      have h1 : (fun m => (c • v).1 m ⬝ᵥ u.1 m) = c • fun m => v.1 m ⬝ᵥ u.1 m := by
          funext m; simp [smul_dotProduct]
      have h2 : (fun m => (c • v).2.1 m ⬝ᵥ u.2.1 m) = c • fun m => v.2.1 m ⬝ᵥ u.2.1 m := by
          funext m; simp [smul_dotProduct]
      rw [h1, h2, map_smul, map_smul]; simp only [Prod.smul_snd, smul_eq_mul]; ring)
    (fun v u u' => by
      have h1 : (fun m => v.1 m ⬝ᵥ (u + u').1 m)
        = (fun m => v.1 m ⬝ᵥ u.1 m) + fun m => v.1 m ⬝ᵥ u'.1 m := by
          funext m; simp [dotProduct_add]
      have h2 : (fun m => v.2.1 m ⬝ᵥ (u + u').2.1 m)
        = (fun m => v.2.1 m ⬝ᵥ u.2.1 m) + fun m => v.2.1 m ⬝ᵥ u'.2.1 m := by
          funext m; simp [dotProduct_add]
      rw [h1, h2, map_add, map_add]; simp only [Prod.snd_add]; ring)
    (fun c v u => by
      have h1 : (fun m => v.1 m ⬝ᵥ (c • u).1 m) = c • fun m => v.1 m ⬝ᵥ u.1 m := by
          funext m; simp [dotProduct_smul]
      have h2 : (fun m => v.2.1 m ⬝ᵥ (c • u).2.1 m) = c • fun m => v.2.1 m ⬝ᵥ u.2.1 m := by
          funext m; simp [dotProduct_smul]
      rw [h1, h2, map_smul, map_smul]; simp only [Prod.smul_snd, smul_eq_mul]; ring)

theorem bt_apply (v u : UU F) : bt v u = lm (fun m => v.1 m ⬝ᵥ u.1 m)
    + lm (fun m => v.2.1 m ⬝ᵥ u.2.1 m) + v.2.2 * u.2.2 := rfl

theorem vec_dot (v u : UU F) (n) : vec v n ⬝ᵥ vec u n
    = v.1 n.1 ⬝ᵥ u.1 n.1 + v.2.1 n.2 ⬝ᵥ u.2.1 n.2 + v.2.2 * u.2.2 := by
  simp [vec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- The paper's (3). -/
theorem dot_ev (v u : UU F) : ∀ᶠ n in FF, vec v n ⬝ᵥ vec u n = bt v u := by
  filter_upwards [ev_fst (lm_spec fun m => v.1 m ⬝ᵥ u.1 m),
    ev_snd (lm_spec fun m => v.2.1 m ⬝ᵥ u.2.1 m)] with n h1 h2
  rw [vec_dot, bt_apply, h1, h2]

theorem mu_mul (u v u' v' : UU F) : mu u v * mu u' v' = bt v u' • mu u v' := by
  rw [mu_apply, mu_apply, mu_apply, ← map_mul, ← map_smul, pr_eq]
  filter_upwards [dot_ev v u'] with n h
  rw [Pi.mul_apply, Pi.smul_apply, out_apply, out_apply, out_apply, vecMulVec_mul_vecMulVec, h,
    vecMulVec_smul]

theorem exists_dot_one {n : ℕ} (f : Fin n → F) : ∃ g : Fin n → F, f ≠ 0 → g ⬝ᵥ f = 1 := by
  by_cases h : f = 0
  · exact ⟨0, fun h' => absurd h h'⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨Pi.single i (f i)⁻¹, fun _ => by simpa using inv_mul_cancel₀ hi⟩

theorem ev_zero (f : Vc F) (h : ∀ g : Vc F, lm (fun m => g m ⬝ᵥ f m) = 0) :
    ∀ᶠ m in (W : Filter ℕ), f m = 0 := by
  choose g hg using fun m => exists_dot_one (f m)
  filter_upwards [lm_spec fun m => g m ⬝ᵥ f m] with m hm
  by_contra h0
  rw [h g, hg m h0] at hm
  exact one_ne_zero hm

theorem vec_ev_zero (u : UU F) (h : ∀ v, bt v u = 0) : ∀ᶠ n in FF, vec u n = 0 := by
  have hc : u.2.2 = 0 := by simpa [bt_apply, ← Pi.zero_def] using h (0, 0, 1)
  have h1 := ev_zero u.1 fun g => by simpa [bt_apply, ← Pi.zero_def] using h (g, 0, 0)
  have h2 := ev_zero u.2.1 fun g => by simpa [bt_apply, ← Pi.zero_def] using h (0, g, 0)
  filter_upwards [ev_fst h1, ev_snd h2] with n h1 h2
  ext (i | i | i)
  · exact congrFun h1 i
  · exact congrFun h2 i
  · exact hc

theorem bt_comm (u v : UU F) : bt u v = bt v u := by
  rw [bt_apply, bt_apply, mul_comm]
  simp only [dotProduct_comm]

theorem mu_zero_left (u : UU F) (h : ∀ v, bt v u = 0) (v) : mu u v = 0 := by
  rw [mu_apply, ← map_zero (pr F), pr_eq]
  filter_upwards [vec_ev_zero u h] with n hn
  rw [out_apply, hn, zero_vecMulVec]; rfl

theorem mu_zero_right (v : UU F) (h : ∀ u, bt v u = 0) (u) : mu u v = 0 := by
  rw [mu_apply, ← map_zero (pr F), pr_eq]
  filter_upwards [vec_ev_zero v fun u => by rw [bt_comm]; exact h u] with n hn
  rw [out_apply, hn, vecMulVec_zero]; rfl

end Lim

/-! ### The block-diagonal part -/

/-- `s^A + t^B + c e e^*`. -/
def dg (b : BB F) : Q F := fun n =>
  fromBlocks (b.1 n.1) 0 0 (fromBlocks (b.2.1 n.2) 0 0 (diagonal fun _ => b.2.2))

/-- `dg` as an algebra map. -/
def GG : BB F →ₐ[F] Q F where
  toFun := dg
  map_one' := by funext n; simp [dg, fromBlocks_one]
  map_mul' a b := by funext n; simp [dg, fromBlocks_multiply]
  map_zero' := by funext n; simp [dg, fromBlocks_zero]
  map_add' a b := by funext n; simp [dg, fromBlocks_add]
  commutes' c := by
    funext n
    ext (i | i | i) (j | j | j) <;>
      simp [dg, Matrix.algebraMap_matrix_apply, Pi.algebraMap_apply]

theorem GG_apply (b : BB F) (n) : GG b n =
  fromBlocks (b.1 n.1) 0 0 (fromBlocks (b.2.1 n.2) 0 0 (diagonal fun _ => b.2.2)) := rfl

theorem GG_left (b : BB F) (u : UU F) : ∃ u', ∀ v, ((pr F).comp GG) b * mu u v = mu u' v := by
  refine ⟨(fun m => b.1 m *ᵥ u.1 m, fun m => b.2.1 m *ᵥ u.2.1 m, b.2.2 * u.2.2), fun v => ?_⟩
  rw [mu_apply, mu_apply, AlgHom.comp_apply, ← map_mul]
  congr 1
  funext n
  rw [Pi.mul_apply, out_apply, out_apply, mul_vecMulVec]
  congr 1
  ext (i | i | i) <;>
    simp [GG_apply, vec, mulVec, dotProduct, Fintype.sum_sum_type]

theorem GG_right (b : BB F) (v : UU F) : ∃ v', ∀ u, mu u v * ((pr F).comp GG) b = mu u v' := by
  refine ⟨(fun m => v.1 m ᵥ* b.1 m, fun m => v.2.1 m ᵥ* b.2.1 m, v.2.2 * b.2.2), fun u => ?_⟩
  rw [mu_apply, mu_apply, AlgHom.comp_apply, ← map_mul]
  congr 1
  funext n
  rw [Pi.mul_apply, out_apply, out_apply, vecMulVec_mul]
  congr 1
  ext (i | i | i) <;>
    simp [GG_apply, vec, vecMul, dotProduct, Fintype.sum_sum_type]

theorem isRegular_prod {A B : Type*} [Ring A] [Ring B] (h : IsRegular A) (h' : IsRegular B) :
    IsRegular (A × B) := fun r => by
  obtain ⟨z, hz⟩ := h r.1
  obtain ⟨z', hz'⟩ := h' r.2
  exact ⟨(z, z'), Prod.ext hz hz'⟩

theorem isRegular_field : IsRegular F := fun r => ⟨r⁻¹, by by_cases h : r = 0 <;> simp [h]⟩

theorem isRegular_BB : IsRegular (BB F) :=
  isRegular_prod (isRegular_pi fun _ => isRegular_matrix F _)
    (isRegular_prod (isRegular_pi fun _ => isRegular_matrix F _) isRegular_field)

variable [Finite F]

variable (F) in
/-- The ring `T`. -/
noncomputable def SS : Subalgebra F (TT F) := bigAlg ((pr F).comp GG) mu_mul GG_left GG_right

variable (F) in
/-- The big ring: everything that is eventually of the form `G + J0`. -/
noncomputable def RR : Subalgebra F (Q F) := (SS F).comap (pr F)

theorem mem_RR {r : Q F} : r ∈ RR F ↔ pr F r ∈ SS F := Iff.rfl

theorem mem_RR_of_ev {r : Q F} (h : ∀ᶠ n in FF, r n = 0) : r ∈ RR F := by
  rw [mem_RR, show pr F r = 0 by rw [← map_zero (pr F), pr_eq]; exact h]
  exact zero_mem _

theorem GG_mem (b : BB F) : GG b ∈ RR F := ⟨b, 0, zero_mem _, by simp⟩

theorem out_mem (u v : UU F) : out u v ∈ RR F :=
  ⟨0, mu u v, Submodule.subset_span ⟨u, v, rfl⟩, by simp [mu_apply]⟩

theorem RR_regular : IsRegular (RR F) := by
  rintro ⟨r, hr⟩
  obtain ⟨⟨t, ht⟩, hz⟩ := bigAlg_regular ((pr F).comp GG) isRegular_BB mu_mul mu_zero_left
    mu_zero_right GG_left GG_right ⟨pr F r, hr⟩
  obtain ⟨z, rfl⟩ := pr_surj t
  have hz1 : pr F r * pr F z * pr F r = pr F r := congrArg Subtype.val hz
  rw [← map_mul, ← map_mul, pr_eq] at hz1
  have hreg : ∀ n, ∃ z', (r n - r n * z n * r n) * z' * (r n - r n * z n * r n)
      = r n - r n * z n * r n ∧ (r n - r n * z n * r n = 0 → z' = 0) := by
    intro n
    by_cases h : r n - r n * z n * r n = 0
    · exact ⟨0, by simp [h], fun _ => rfl⟩
    · obtain ⟨z', h'⟩ := isRegular_matrix F _ (r n - r n * z n * r n)
      exact ⟨z', h', fun h0 => absurd h0 h⟩
  choose z' h1 h2 using hreg
  have hz' : z' ∈ RR F := mem_RR_of_ev <| hz1.mono fun n hn => h2 n (by
    have : r n * z n * r n = r n := hn
    rw [this, sub_self])
  exact ⟨_, reg_step (R := RR F) (z := ⟨z, ht⟩) (z' := ⟨z', hz'⟩) (Subtype.ext (funext h1))⟩

/-- Step 7, first half: the corner coefficient of an element of `RR` is eventually constant. -/
theorem corner_ev {w : Q F} (hw : w ∈ RR F) :
    ∃ c, ∀ᶠ n in FF, w n (.inl (Fin.last n.1)) bp = c := by
  obtain ⟨b, j, hj, h⟩ := hw
  obtain ⟨r, u, v, rfl⟩ := mem_rk.1 hj
  simp only [mu_apply, AlgHom.comp_apply, ← map_sum, ← map_add] at h
  change pr F w = _ at h
  rw [pr_eq] at h
  refine ⟨lm fun m => ∑ i, (u i).1 m (Fin.last m) * (v i).2.2, ?_⟩
  filter_upwards [h, ev_fst (lm_spec fun m => ∑ i, (u i).1 m (Fin.last m) * (v i).2.2)]
    with n h1 h2
  rw [h1, ← h2]
  simp [GG_apply, bp, out_apply, vecMulVec_apply, vec, Matrix.sum_apply]

/-! ### The elements `x` and `y` -/

variable (F) in
/-- `x`. -/
def XX : Q F := fun n => pm F (xf (n.1 + 1) (n.2 + 1))
variable (F) in
/-- `y`. -/
def YY : Q F := fun n => pm F (yf (n.1 + 1) (n.2 + 1))

/-- The shift on `F^m`. -/
def upS (F : Type*) [Field F] : PP F := fun _ => Matrix.of fun i j => if (j : ℕ) + 1 = i then 1 else 0
/-- The down shift on `F^m`. -/
def dnS (F : Type*) [Field F] : PP F := fun _ => Matrix.of fun i j => if (i : ℕ) + 1 = j then 1 else 0
/-- The last basis vector. -/
def ls (F : Type*) [Field F] : Vc F := fun m i => if (i : ℕ) = m then 1 else 0

theorem XX_mem : XX F ∈ RR F := by
  have : XX F = GG (upS F, upS F, 0) + out (0, 0, 1) (ls F, ls F, 0) := by
    funext n
    ext i j
    rw [Pi.add_apply, Matrix.add_apply, GG_apply, out_apply, vecMulVec_apply]
    simp only [XX, pm_apply]
    rcases j with j | j | j <;> rcases i with i | i | i
    · simp [xf, pA_eq_a, vec, upS]
    · simp [xf, pA_ne_b, vec]
    · have := pA_eq_bp (p := n.1 + 1) (q := n.2 + 1) (h := j + 1)
      simp only [bp] at this
      simp [xf, vec, ls, this]
    · simp [xf, pB_ne_a, vec]
    · simp [xf, pB_eq_b, vec, upS]
    · have := pB_eq_bp (p := n.1 + 1) (q := n.2 + 1) (h := j + 1)
      simp only [bp] at this
      simp [xf, vec, ls, this]
    all_goals simp [xf, vec]
  rw [this]; exact add_mem (GG_mem _) (out_mem _ _)

theorem YY_mem : YY F ∈ RR F := by
  have : YY F = GG (dnS F, dnS F, 0) + out (ls F, 0, 0) (0, 0, 1) := by
    funext n
    ext i j
    rw [Pi.add_apply, Matrix.add_apply, GG_apply, out_apply, vecMulVec_apply]
    simp only [YY, pm_apply]
    rcases j with j | j | j <;> rcases i with i | i | i
    · by_cases h : (j : ℕ) = 0
      · simp [yf, vec, dnS, h]
      · have : (j : ℕ) - 1 = i ↔ (i : ℕ) + 1 = j := by omega
        simp [yf, pA_eq_a, vec, dnS, h, this]
    · by_cases h : (j : ℕ) = 0 <;> simp [yf, pA_ne_b, vec, h]
    · have h1 := pA_eq_bp (p := n.1 + 1) (q := n.2 + 1) (h := j - 1)
      simp only [bp] at h1
      have h2 : ¬ (j : ℕ) - 1 = n.1 + 1 := by omega
      by_cases h : (j : ℕ) = 0 <;> simp [yf, vec, h, h1, h2]
    · by_cases h : (j : ℕ) = 0 <;> simp [yf, pB_ne_a, vec, h]
    · by_cases h : (j : ℕ) = 0
      · simp [yf, vec, dnS, h]
      · have : (j : ℕ) - 1 = i ↔ (i : ℕ) + 1 = j := by omega
        simp [yf, pB_eq_b, vec, dnS, h, this]
    · have h1 := pB_eq_bp (p := n.1 + 1) (q := n.2 + 1) (h := j - 1)
      simp only [bp] at h1
      have h2 : ¬ (j : ℕ) - 1 = n.2 + 1 := by omega
      by_cases h : (j : ℕ) = 0 <;> simp [yf, vec, h, h1, h2]
    · simp [yf, vec, ls, pA_eq_a, eq_comm]
    · simp [yf, vec, pA_ne_b]
    · have h1 := pA_eq_bp (p := n.1 + 1) (q := n.2 + 1) (h := n.1)
      simp only [bp] at h1
      simp [yf, vec, h1]
  rw [this]; exact add_mem (GG_mem _) (out_mem _ _)

/-- Step 7: no `w` in `RR` satisfies (1) and (2). -/
theorem no_inverse {w : Q F} (hw : w ∈ RR F) (h1 : XX F * w * XX F = XX F)
    (h2 : ∀ j, 1 ≤ j → XX F ^ (j - 1) * w ^ j * XX F ^ j = w * XX F ^ j) : False := by
  obtain ⟨c, hc⟩ := corner_ev hw
  obtain ⟨n, hn, hlt⟩ := FF_lt hc
  obtain ⟨m, hm, hgt⟩ := FF_gt hc
  have a1 := lemma3_lt hlt (congrFun (h2 (n.2 + 1) (by omega)) n)
  have b1 := lemma3_gt hgt (congrFun (h2 (m.1 + 1) (by omega)) m)
  have b2 := lemma3_sum (congrFun h1 m)
  rw [b1, add_zero, hm] at b2
  rw [hn, b2] at a1
  exact one_ne_zero a1

end SII11
