import TwoCapQuick

/-! Finer sphere meshes, for positive `N` dividing both `23040` and `2^20`, that is `N ∣ 512`. A separate base angle `π/46080`, used
for the mesh only: the parameter angles stay multiples of `π/2880`, handled by `TwoCapAngles` as before.
The table `mkMesh N` is proved correct for every admissible `N` at once, so no cell has to check it. -/

namespace TwoCap

/-- the base angle `π/46080` of the fine mesh -/
def arcF0 : Arc := ⟨1152921501927403816, 78602641628313, 1000⟩

lemma arcF0_ok : arcF0.Ok (Real.pi / 46080) := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  set x := Real.pi / 46080 with hx
  have x1 : 3.14159265358979323846 / 46080 < x := by rw [hx]; linarith
  have x2 : x < 3.14159265358979323847 / 46080 := by rw [hx]; linarith
  have x0 : 0 < x := lt_trans (by norm_num) x1
  have hx1 : |x| ≤ 1 := by rw [abs_of_pos x0]; linarith
  have c := Real.cos_bound hx1
  have s := Real.sin_bound hx1
  rw [abs_of_pos x0] at c s
  have q1 : (3.14159265358979323846 / 46080) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) x1.le 2
  have q2 : x ^ 2 ≤ (3.14159265358979323847 / 46080) ^ 2 := pow_le_pow_left₀ x0.le x2.le 2
  have q3 : (3.14159265358979323846 / 46080) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) x1.le 3
  have q4 : x ^ 3 ≤ (3.14159265358979323847 / 46080) ^ 3 := pow_le_pow_left₀ x0.le x2.le 3
  have q5 : x ^ 4 ≤ (3.14159265358979323847 / 46080) ^ 4 := pow_le_pow_left₀ x0.le x2.le 4
  have q6 : x ^ 5 ≤ (3.14159265358979323847 / 46080) ^ 5 := pow_le_pow_left₀ x0.le x2.le 5
  rw [abs_le] at c s
  unfold Arc.Ok
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (arcF0.z - Complex.exp ((x : ℝ) * Complex.I)).re =
      (1152921501927403816 : ℝ) / 1152921504606846976 - Real.cos x := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]; simp [Arc.z, arcF0, P60]
  have e2 : (arcF0.z - Complex.exp ((x : ℝ) * Complex.I)).im =
      (78602641628313 : ℝ) / 1152921504606846976 - Real.sin x := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; simp [Arc.z, arcF0, P60]
  rw [e1, e2]
  have f1 : |(1152921501927403816 : ℝ) / 1152921504606846976 - Real.cos x| ≤
      800 / 1152921504606846976 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [c.1, c.2]
  have f2 : |(78602641628313 : ℝ) / 1152921504606846976 - Real.sin x| ≤
      200 / 1152921504606846976 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [s.1, s.2]
  refine (add_le_add f1 f2).trans ?_
  norm_num [arcF0, P60]

/-- enclosure of `cos (kπ/46080)`, `sin (kπ/46080)`, for `k < 2^16` -/
def arcF (k : ℕ) : Arc := arcF0.pow 16 k

/-- the cosine rounded down and up to units `2^-20` -/
def cosF (k : ℕ) : ℤ × ℤ :=
  let A := arcF k
  ((A.c - A.e) / 1099511627776, -((-(A.c + A.e)) / 1099511627776))

lemma cosF_ok {k : ℕ} (hk : k < 2 ^ 16) :
    ((cosF k).1 : ℝ) ≤ 1048576 * Real.cos (k * (Real.pi / 46080)) ∧
      1048576 * Real.cos (k * (Real.pi / 46080)) ≤ (cosF k).2 := by
  have h := Arc.pow_ok 16 k arcF0 _ hk arcF0_ok
  change (arcF k).Ok _ at h
  unfold cosF
  set a := (k : ℝ) * (Real.pi / 46080)
  generalize arcF k = A at *
  have k1 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at k1
  simp only [Arc.z, P60_real] at k1
  rw [abs_le] at k1
  have h1 : (((A.c - A.e) / 1099511627776 : ℤ) : ℝ) * 1099511627776 ≤ A.c - A.e := by
    exact_mod_cast Int.ediv_mul_le (A.c - A.e) (by norm_num : (1099511627776 : ℤ) ≠ 0)
  have h2 : (((-(A.c + A.e)) / 1099511627776 : ℤ) : ℝ) * 1099511627776 ≤ -(A.c + A.e) := by
    exact_mod_cast Int.ediv_mul_le (-(A.c + A.e)) (by norm_num : (1099511627776 : ℤ) ≠ 0)
  obtain ⟨k3, k4⟩ := k1
  refine ⟨?_, ?_⟩
  · simp only []; linarith
  · simp only []; push_cast at h2 ⊢; linarith

/-- the sphere mesh: bounds for `S √(1-(i/N)²)` and for `S cos(πj/(2N))` -/
structure Mesh where
  lo : Array ℤ
  hi : Array ℤ
  C : Array (ℤ × ℤ)

/-- `z`-edge `i` in units `1/S` -/
def medge (N i : ℕ) : ℤ := (1048576 / N : ℕ) * i

def mkMesh (N : ℕ) : Mesh where
  lo := Array.ofFn fun i : Fin (N + 1) => isq (1048576 ^ 2 - medge N i ^ 2)
  hi := Array.ofFn fun i : Fin (N + 1) => isqUp (1048576 ^ 2 - medge N i ^ 2)
  C := Array.ofFn fun j : Fin (2 * N + 1) => cosF (j * (23040 / N))

/-- what the proof needs of a mesh -/
structure Mesh.Ok (M : Mesh) (N : ℕ) : Prop where
  edge : ∀ i < N + 1, 0 ≤ M.lo[i]! ∧ 0 ≤ M.hi[i]! ∧ M.lo[i]! ^ 2 ≤ 1048576 ^ 2 - medge N i ^ 2 ∧
    1048576 ^ 2 - medge N i ^ 2 ≤ M.hi[i]! ^ 2
  cos : ∀ j < 2 * N + 1, (M.C[j]!.1 : ℝ) ≤ 1048576 * Real.cos (Real.pi * (j / (2 * N : ℕ))) ∧
    1048576 * Real.cos (Real.pi * (j / (2 * N : ℕ))) ≤ M.C[j]!.2

lemma isq_ok {x : ℤ} (hx : 0 ≤ x) : 0 ≤ isq x ∧ isq x ^ 2 ≤ x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  have := Nat.sqrt_le' n
  simp only [isq, Int.toNat_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

lemma isqUp_ok {x : ℤ} (hx : 0 ≤ x) : 0 ≤ isqUp x ∧ x ≤ isqUp x ^ 2 := by
  have h0 := (isq_ok hx).1
  unfold isqUp
  simp only []
  split_ifs with h
  · exact ⟨h0, by rw [sq, h]⟩
  · refine ⟨by omega, ?_⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have := (Nat.lt_succ_sqrt' n).le
    simp only [isq, Int.toNat_natCast]
    exact_mod_cast this

theorem mkMesh_ok {N : ℕ} (hN : 0 < N) (h1 : 1048576 % N = 0) (h2 : 23040 % N = 0) :
    (mkMesh N).Ok N := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero h2
  constructor
  · intro i hi
    have hx : 0 ≤ (1048576 : ℤ) ^ 2 - medge N i ^ 2 := by
      have e : 1048576 / N = u := by rw [hu]; exact Nat.mul_div_cancel_left _ hN
      have hle : u * i ≤ 1048576 := by
        rw [hu, mul_comm N u]; exact Nat.mul_le_mul_left _ (by omega)
      have hle' : medge N i ≤ 1048576 := by unfold medge; rw [e]; exact_mod_cast hle
      have h0 : 0 ≤ medge N i := by unfold medge; positivity
      have := pow_le_pow_left₀ h0 hle' 2
      linarith
    have a := isq_ok hx
    have b := isqUp_ok hx
    simp only [mkMesh, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi,
      dite_true, Option.getD_some]
    exact ⟨a.1, b.1, a.2, b.2⟩
  · intro j hj
    have hvv : 23040 / N = v := by rw [hv]; exact Nat.mul_div_cancel_left _ hN
    have hlt : j * v < 2 ^ 16 := by nlinarith
    have h := cosF_ok hlt
    have hv' : (23040 : ℝ) = N * v := by exact_mod_cast hv
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have e : ((j * v : ℕ) : ℝ) * (Real.pi / 46080) = Real.pi * (j / (2 * N : ℕ)) := by
      have h11 : (46080 : ℝ) = 2 * (N * v) := by rw [← hv']; norm_num
      have hv0 : (v : ℝ) ≠ 0 := by
        rintro h0; rw [h0] at hv'; norm_num at hv'
      rw [h11]; push_cast; field_simp
    rw [e] at h
    simp only [mkMesh, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj,
      dite_true, Option.getD_some, hvv]
    exact h

/-! One stored table per mesh size, shared by all cells. -/
def mesh64 : Mesh := mkMesh 64
def mesh128 : Mesh := mkMesh 128
def mesh256 : Mesh := mkMesh 256
def mesh512 : Mesh := mkMesh 512

def meshOf (N : ℕ) : Mesh :=
  if N = 512 then mesh512 else if N = 256 then mesh256 else if N = 128 then mesh128
  else if N = 64 then mesh64 else mkMesh N

lemma meshOf_eq (N : ℕ) : meshOf N = mkMesh N := by
  unfold meshOf mesh512 mesh256 mesh128 mesh64
  split_ifs with h1 h2 h3 h4
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [h4]
  · rfl

end TwoCap

#print axioms TwoCap.mkMesh_ok
