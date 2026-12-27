import TwoCapHoles

/-! The accepted-cell check again, arranged so that evaluation is faster, and proved to imply the
original one. Nothing is replaced behind Lean's back: `Tree.cellsQ_eq` and `Tree.excl_of` are ordinary theorems. -/

namespace TwoCap

/-- what one row needs of a shell -/
structure RSh where
  a : ℤ
  k1 : ℤ
  k0 : ℤ
  lo : ℤ
  hi : ℤ
  cs : Option ℤ

def mkRSh (T : Tables) (z0 : ℤ) (l : ℕ) : RSh :=
  let k := if T.b[l]! ≤ z0 then 524288 else 0
  ⟨T.a[l]!, 524288 - k, 0 - k, T.r2l[l]!, T.r2h[l]!, T.cs[l]!⟩

@[inline] def stepQ (cM Qm : ℤ) (s : RSh) : ℤ :=
  let k := (if s.a ≤ cM then s.k1 else s.k0) +
    (Qm * (if 0 < Qm then s.hi else s.lo) + 1048575) / 1048576
  (k * (if 0 < k then s.hi else s.lo) + 1048575) / 1048576

lemma ce_eq (x : ℤ) : ce x = (x + 1048575) / 1048576 := by unfold ce; omega

lemma stepQ_eq (T : Tables) (z0 cM Qm : ℤ) (l : ℕ) :
    stepQ cM Qm (mkRSh T z0 l) = slope T z0 cM Qm l := by
  simp only [stepQ, mkRSh, slope, scale, ce_eq]
  by_cases h : T.a[l]! ≤ cM <;> simp only [h, ite_true, ite_false]

def loopDQ (cM Qm : ℤ) : List RSh → ℤ → ℤ → ℤ
  | [], _, best => best
  | s :: t, cum, best =>
    let c := cum + stepQ cM Qm s
    loopDQ cM Qm t c (if best ≤ c then c else best)

def loopCQ (cM cm Qm : ℤ) : List RSh → ℤ → ℤ
  | [], cum => cum
  | s :: t, cum =>
    if below cm s.cs then loopDQ cM Qm (s :: t) cum cum else loopCQ cM cm Qm t (cum + stepQ cM Qm s)

lemma loopDQ_eq (T : Tables) (z0 cM Qm : ℤ) : ∀ (n l : ℕ) (cum best : ℤ),
    loopDQ cM Qm ((List.range' l n).map (mkRSh T z0)) cum best =
      loopD (slope T z0 cM Qm) n l cum best := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro l cum best
    simp only [List.range'_succ, List.map_cons, loopDQ, loopD, stepQ_eq, ih, max_def]

lemma loopCQ_eq (T : Tables) (z0 cM cm Qm : ℤ) : ∀ (n l : ℕ) (cum : ℤ),
    loopCQ cM cm Qm ((List.range' l n).map (mkRSh T z0)) cum =
      loopC (slope T z0 cM Qm) (fun l => below cm T.cs[l]!) n l cum := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro l cum
    have h := loopDQ_eq T z0 cM Qm (n + 1) l cum cum
    simp only [List.range'_succ, List.map_cons] at h
    simp only [List.range'_succ, List.map_cons, loopCQ, loopC, stepQ_eq, ih, h]
    rfl

/-- `best`, with everything that is constant along a row passed in -/
def bestQ (T : Tables) (K z0 z1 bz u0l u0h u1l u1h : ℤ) (sh : List RSh) (x0 x1 : ℤ) : ℤ :=
  let v0l := u0l + lowMul T.s00 T.s01 x0
  let v0h := u0h + highMul T.s00 T.s01 x1
  let v1l := u1l + lowMul T.s10 T.s11 x0
  let v1h := u1h + highMul T.s10 T.s11 x1
  let p0 := if 0 ≤ x0 then x0 * z0 else x0 * z1
  let p1 := if 0 ≤ x1 then x1 * z1 else x1 * z0
  loopCQ (max (max v0h v1h) (max (-v0l) (-v1l)) + T.ex)
    (if 0 < v0l ∧ 0 < v1l then min v0l v1l
      else if v0h < 0 ∧ v1h < 0 then min (-v0h) (-v1h) else 0)
    (K + ce (if 0 < T.A then T.A * sqHigh x0 x1 else T.A * sqLow x0 x1) + bz
      + ce (if 0 < T.C then T.C * ce p1 else T.C * fl p0)) sh 0

lemma bestQ_eq (T : Tables) (m : ℕ) (z0 z1 x0 x1 : ℤ) :
    bestQ T T.K z0 z1 (ce (if 0 < T.B then T.B * ce (z1 * z1) else T.B * fl (z0 * z0)))
      (fl (T.c00 * z0)) (ce (T.c01 * z1)) (fl (T.c10 * z0)) (ce (T.c11 * z1))
      ((List.range' 0 (reach T z0 m 0)).map (mkRSh T z0)) x0 x1 = best T m z0 z1 x0 x1 := by
  simp only [bestQ, loopCQ_eq]
  rfl

lemma bestQ_fun (T : Tables) (m : ℕ) (z0 z1 : ℤ) :
    bestQ T T.K z0 z1 (ce (if 0 < T.B then T.B * ce (z1 * z1) else T.B * fl (z0 * z0)))
      (fl (T.c00 * z0)) (ce (T.c01 * z1)) (fl (T.c10 * z0)) (ce (T.c11 * z1))
      ((List.range' 0 (reach T z0 m 0)).map (mkRSh T z0)) = best T m z0 z1 := by
  funext x0 x1; exact bestQ_eq T m z0 z1 x0 x1

namespace Cert

def sumQ (f : ℤ → ℤ → ℤ) (lo hi : ℤ) (C : Array (ℤ × ℤ)) : ℕ → ℤ
  | 0 => 0
  | j + 1 => sumQ f lo hi C j + f (lowMul lo hi C[j + 1]!.1) (highMul lo hi C[j]!.2)

def rowQ (c : Cert) (i : ℕ) : ℤ :=
  let T := c.T
  let z0 := c.edge i
  let z1 := c.edge (i + 1)
  let sh := (List.range' 0 (reach T z0 c.m 0)).map (mkRSh T z0)
  let K := T.K
  let bz := ce (if 0 < T.B then T.B * ce (z1 * z1) else T.B * fl (z0 * z0))
  let a := fl (T.c00 * z0)
  let b := ce (T.c01 * z1)
  let a' := fl (T.c10 * z0)
  let b' := ce (T.c11 * z1)
  sumQ (bestQ T K z0 z1 bz a b a' b' sh) c.lo[i + 1]! c.hi[i]! c.C (2 * c.N)

lemma rowQ_eq (c : Cert) : c.rowQ = c.row := by
  funext i
  have key : ∀ n, sumQ (best c.T c.m (c.edge i) (c.edge (i + 1))) c.lo[i + 1]! c.hi[i]! c.C n =
      sumTo (c.cell i) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumQ, sumTo, ih, cell]
  simp only [rowQ, row]
  rw [bestQ_fun, key]

/-- `okB` with the faster rows -/
def okQ (c : Cert) : Bool :=
  c.paramCheck && decide (∀ l < c.m, c.shellCheck l = true) &&
  decide (∀ i < c.N + 1, c.edgeCheck i = true) &&
  decide (∀ j < 2 * c.N + 1, cosCheck (j * (5760 / c.N)) c.C[j]! = true) &&
  decide ((4 * sumTo c.rowQ c.N : ℚ) / (c.N * (2 * c.N) * 1048576) < c.rhs c.m)

lemma okQ_eq (c : Cert) : c.okQ = c.okB := by
  have h : sumTo c.rowQ c.N = c.tot := by rw [rowQ_eq]; rfl
  unfold okQ okB; rw [h]

end Cert

/-- the accepted cells not in `H`, faster -/
def Tree.cellsQ (H : List Box) : Tree → Box → Bool
  | acc N m A B C, b => decide (b ∈ H) || (decide (0 < b.i0) && (mkCert b N m A B C).okQ)
  | emp, _ => true
  | cutL x s t, b => s.cellsQ H { b with l1 := x } && t.cellsQ H { b with l0 := x }
  | cutD x s t, b => s.cellsQ H { b with D1 := x } && t.cellsQ H { b with D0 := x }
  | cutA x s t, b => s.cellsQ H { b with i1 := x } && t.cellsQ H { b with i0 := x }

theorem Tree.cellsQ_eq (H : List Box) : ∀ (T : Tree) (b : Box), T.cellsQ H b = T.cellsBut H b := by
  intro T
  induction T with
  | acc N m A B C => intro b; simp only [cellsQ, cellsBut, check, Cert.okQ_eq]
  | emp => intro b; rfl
  | cutL x s t hs ht => intro b; simp only [cellsQ, cellsBut, hs, ht]
  | cutD x s t hs ht => intro b; simp only [cellsQ, cellsBut, hs, ht]
  | cutA x s t hs ht => intro b; simp only [cellsQ, cellsBut, hs, ht]

theorem Tree.excl_of {H : List Box} (hH : ∀ b ∈ H, Excl b) {T : Tree} {b : Box}
    (h1 : T.cover b = true) (h2 : T.cellsQ H b = true) : Excl b :=
  Tree.sound_but hH T b h1 (by rwa [← cellsQ_eq])

end TwoCap

#print axioms TwoCap.Tree.excl_of
