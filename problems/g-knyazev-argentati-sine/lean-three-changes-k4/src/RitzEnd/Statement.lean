import RitzK3.Statement
import RitzK3.Foundations
import RitzK3.Spectral
import RitzK3.LinksA
import RitzK3.LinksB

/-! Shared interfaces for the endpoint certificate. -/

namespace OMA.S_g_knyazev_argentati_sine

open Matrix
open scoped ComplexOrder

namespace Endpoint

abbrev Mat (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ

noncomputable section

def sig (c : ℝ) : ℝ := Real.sqrt (1 - c ^ 2)

def signedSpectrum (d : ℕ) (σ : List ℝ) : List ℝ :=
  let s := σ.filter fun x => decide (0 < x)
  s ++ List.replicate (d - 2 * s.length) 0 ++ s.reverse.map Neg.neg

def spectralVector (d : ℕ) {k : ℕ} (c : Fin k → ℝ) : List ℝ :=
  signedSpectrum d (List.ofFn fun i => sig (c i))

def Majorized (l v : List ℝ) : Prop :=
  l.length = v.length ∧ l.sum = v.sum ∧
    ∀ j ≤ v.length, (l.take j).sum ≤ (v.take j).sum

def diag {k : ℕ} (c : Fin k → ℝ) : Mat k k := Matrix.diagonal fun i => (c i : ℂ)

def reflection {k : ℕ} (a : Fin k → ℂ) : Mat k k :=
  1 - Matrix.of (fun i j => 2 * a i * star (a j))

def diff {d k : ℕ} (X Y : Mat d k) (M N : Mat k k) : Mat d d :=
  X * M * Xᴴ - Y * N * Yᴴ

def Isometry {d k : ℕ} (X : Mat d k) : Prop := Xᴴ * X = 1

def Principal {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) : Prop :=
  Isometry X ∧ Isometry Y ∧ Xᴴ * Y = diag c ∧
    Monotone c ∧ (∀ i, 0 ≤ c i) ∧ ∀ i, c i ≤ 1

def Certificate {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (a : Fin k → ℂ) : Prop :=
  ∃ (N : Mat k k) (hN : N.IsHermitian),
    (∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) ∧
    N.trace = (((k : ℝ) - 2 : ℝ) : ℂ) ∧
    ∃ hD : (diff X Y (reflection a) N).IsHermitian,
      Majorized (eigs _ hD) (spectralVector d c) ∧
      ∀ i : Fin k, (eigs _ hD).getD i.val 0 ≤ sig (c i)

def PrincipalCertificate : Prop :=
  ∀ {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (a : Fin k → ℂ),
    2 ≤ k → k ≤ d → Principal X Y c → (∑ i, ‖a i‖ ^ 2) = 1 →
    Certificate X Y c a

def change {d k : ℕ} {A : Mat d d} {X Y : Mat d k}
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (i : Fin k) : ℝ :=
  (eigs _ hX).getD i.val 0 - (eigs _ hY).getD i.val 0

def rhs {d k : ℕ} {A : Mat d d} {X Y : Mat d k}
    (hA : A.IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

def Compatible {k : ℕ} (δ : Fin k → ℝ) : Prop :=
  ∃ (s : ℝ) (minority : Option (Fin k)),
    (s = 1 ∨ s = -1) ∧
    (∀ i : Fin k, minority = some i → i.val = 0 ∨ i.val + 1 = k) ∧
    ∀ i, 0 ≤ (if minority = some i then -s else s) * δ i

/-- Zero-based index corresponding to the last p positions, for p = 1 or k-1. -/
def phi {k : ℕ} (δ : Fin k → ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin k, if i.val < k - p then δ i else -δ i

def RegistryEndpoint : Prop :=
  ∀ {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian),
    2 ≤ k → Isometry X → Isometry Y →
    |phi (change hX hY) 1| ≤ rhs hA hM k ∧
    |phi (change hX hY) (k - 1)| ≤ rhs hA hM k ∧
    |∑ i : Fin k, change hX hY i| ≤ rhs hA hM k ∧
    (Compatible (change hX hY) →
      topSum ((List.finRange k).map fun i => |change hX hY i|) k ≤ rhs hA hM k)


/-! Matrix-valued truncation for the all-prefix paper. -/

def projector {k p : ℕ} (A : Mat k p) : Mat k k := A * Aᴴ

def reflect {k p : ℕ} (A : Mat k p) : Mat k k := 1 - 2 * projector A

def z (u : ℝ) : ℝ := 1 / u ^ 2

def lam (u : ℝ) : ℝ := 2 * sig u / (1 - sig u)

def below {k : ℕ} (c : Fin k → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i => c i < u).card

def above (l : List ℝ) (t : ℝ) : ℕ := (l.filter fun x => decide (t < x)).length

def formIndex {ι : Type*} (F : (ι → ℂ) → ℝ) : ℕ :=
  sSup {n | ∃ S : Submodule ℂ (ι → ℂ), Module.finrank ℂ S = n ∧
    ∀ x ∈ S, x ≠ 0 → 0 < F x}

def form {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (B *ᵥ x)).re

def realScale {k : ℕ} (r : ℝ) (B : Mat k k) : Mat k k := (r : ℂ) • B

def zHead {k : ℕ} (c : Fin k → ℝ) : ℝ := ((List.ofFn fun i => z (c i))).headD 0

def gap {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then z (c i) - z (c ⟨i.val + 1, h⟩) else 0

def Class {k p : ℕ} (c : Fin k → ℝ) (Δ : Fin k → Mat p p) : Prop :=
  ∀ i, (Δ i).PosSemidef ∧ (realScale (gap c i) 1 - Δ i).PosSemidef

def truncLevel {k p : ℕ} (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (j : Fin k) : Mat p p :=
  realScale (zHead c) 1 - ∑ i ∈ Finset.univ.filter (fun i => i < j), Δ i

def classKernel {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) : Mat k k :=
  Matrix.of fun i j => (A * truncLevel c Δ (min i j) * Aᴴ) i j

def classPivot {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) : Mat k k :=
  1 - 2 * (diag c * classKernel A c Δ * diag c)

def InverseOf {k : ℕ} (B N : Mat k k) : Prop := B * N = 1 ∧ N * B = 1

def GenericPrefix {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) : Prop :=
  1 ≤ p ∧ p < k ∧ 2 * k ≤ d ∧ Isometry A ∧ Principal X Y c ∧ StrictMono c ∧
    ∀ i, 0 < c i ∧ c i < 1

def Contraction {k : ℕ} (N : Mat k k) (hN : N.IsHermitian) : Prop :=
  ∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1

def IndexSplit {k : ℕ} (N : Mat k k) (hN : N.IsHermitian) (p : ℕ) : Prop :=
  above (eigs N hN) 0 = k - p ∧ above ((eigs N hN).map Neg.neg) 0 = p

def Lemma1ClassInertia : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p),
    GenericPrefix X Y A c → Class c Δ →
    ∃ (N : Mat k k) (hN : N.IsHermitian),
      InverseOf (classPivot A c Δ) N ∧ Contraction N hN ∧ IndexSplit N hN p

def shiftedZ {k : ℕ} (c : Fin k → ℝ) (u : ℝ) : Mat k k :=
  diag fun i => z (c i) - z u

def shiftedG {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ) :
    Mat k k := classKernel A c Δ - realScale (z u) (projector A)

def plusForm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ) :
    Mat k k := realScale (1 + sig u) (shiftedZ c u) - realScale (2 * sig u) (shiftedG A c Δ u)

def minusForm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ) :
    Mat k k := realScale (1 / lam u) (shiftedZ c u) + shiftedG A c Δ u

def Formula2Counts : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (N : Mat k k) (hN : N.IsHermitian) (hD : (diff X Y (reflect A) N).IsHermitian),
    GenericPrefix X Y A c → Class c Δ → InverseOf (classPivot A c Δ) N →
    IndexSplit N hN p →
    above (eigs _ hD) 0 = k ∧ above ((eigs _ hD).map Neg.neg) 0 = k ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      above (eigs _ hD) (sig u) = formIndex (form (plusForm A c Δ u)) ∧
      above ((eigs _ hD).map Neg.neg) (sig u) = formIndex (form (minusForm A c Δ u))

def Lemma2Coordinate : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p),
    GenericPrefix X Y A c → Class c Δ →
    ∀ u : ℝ, 0 < u → u < 1 → formIndex (form (plusForm A c Δ u)) ≤ below c u

def oneRow {k p : ℕ} (A : Mat k p) (i : Fin k) : Mat 1 p := Matrix.of fun _ j => A i j

def minimizeStep {k p : ℕ} (A : Mat k p) (i : Fin k) (V : Mat p p) (b : ℝ) : Mat p p :=
  let a := oneRow A i
  V - realScale (1 / (b + ((a * V * aᴴ) 0 0).re)) (V * aᴴ * a * V)

def spectralMin {p : ℕ} {B : Mat p p} (hB : B.IsHermitian) (g : ℝ) : Mat p p :=
  let U := (hB.eigenvectorUnitary : Mat p p)
  U * diag (fun i => min (hB.eigenvalues i) g) * Uᴴ

/-- State and drops at a fixed crossing threshold. The last drop is zero. -/
def Recursion {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (uStar : ℝ)
    (Δ V : Fin k → Mat p p) : Prop :=
  (∀ i : Fin k, i.val = 0 → V i = realScale (z (c i) - z uStar) 1) ∧
  (∀ i : Fin k, z (c i) ≤ z uStar → V i = 0 ∧ Δ i = 0) ∧
  (∀ i : Fin k, i.val + 1 = k → Δ i = 0) ∧
  ∀ (i : Fin k) (hi : i.val + 1 < k), z uStar < z (c i) →
    let next : Fin k := ⟨i.val + 1, hi⟩
    let Y := minimizeStep A i (V i) ((z (c i) - z uStar) / lam uStar)
    (∃ hY : Y.IsHermitian,
      Δ i = if z uStar < z (c next) then spectralMin hY (gap c i) else Y) ∧
    V next = Y - Δ i

def Lemma3OneCrossing : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ)
    (uStar : ℝ) (Δ V : Fin k → Mat p p),
    GenericPrefix X Y A c → z uStar ≤ zHead c → 0 < uStar → uStar < 1 →
    Class c Δ → Recursion A c uStar Δ V →
    ∀ u : ℝ, 0 < u → u < 1 →
      (u < uStar → formIndex (form (minusForm A c Δ u)) ≤ below c u) ∧
      (uStar < u → below c u ≤ formIndex (form (minusForm A c Δ u)))

def fullDrops {k p : ℕ} (c : Fin k → ℝ) (i : Fin k) : Mat p p := realScale (gap c i) 1

def Lemma4TraceFamily : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (i : Fin k),
    GenericPrefix X Y A c → i.val = 0 →
    ∃ (N : ℝ → Mat k k),
      ContinuousOn N (Set.Ico (c i) 1) ∧
      (∀ u ∈ Set.Ico (c i) 1, ∃ Δ V : Fin k → Mat p p,
        Class c Δ ∧ Recursion A c u Δ V ∧ InverseOf (classPivot A c Δ) (N u)) ∧
      (k : ℝ) - 2 * (p : ℝ) ≤ (N (c i)).trace.re ∧
      ∃ v ∈ Set.Ico (c i) 1, ∀ u ∈ Set.Ioo v 1, InverseOf (classPivot A c (fullDrops c)) (N u)

def countGap (b s : List ℝ) (t : ℝ) : ℤ := (above b t : ℤ) - (above s t : ℤ)

def FiniteHinge : Prop :=
  ∀ (b s : List ℝ), b.length = s.length → b.SortedGE → s.SortedGE →
    (∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) →
    b.sum ≤ s.sum →
    (∀ x y : ℝ, 0 < x → x < y → y < 1 → 0 < countGap b s y → 0 ≤ countGap b s x) →
    ∀ j ≤ s.length, (b.take j).sum ≤ (s.take j).sum

def PrincipalChange : Prop :=
  ∀ {d k : ℕ} (X Y : Mat d k), Isometry X → Isometry Y →
    ∃ (U V : Mat k k) (c : Fin k → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Principal (X * U) (Y * V) c

def ProjectionSpectrum : Prop :=
  ∀ {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ)
    (hD : (X * Xᴴ - Y * Yᴴ).IsHermitian),
    Principal X Y c → eigs _ hD = spectralVector d c

def TraceToRegistry : Prop :=
  PrincipalCertificate → PrincipalChange → ProjectionSpectrum → RegistryEndpoint


/-- The full registry goal is recorded for comparison. -/
def RegistryTarget : Prop :=
  ∀ (d k : ℕ) (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k,
      topSum ((List.finRange k).map fun i =>
        |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

/-- For s = 1 this is the upper estimate. For s = -1, it is the reflected
estimate, with the individual bounds on the spectrum of -D. -/
def FrameCertificate : Prop :=
  ∀ {d k : ℕ} (X Y : Mat d k) (a : Fin k → ℂ)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (s : ℝ),
    2 ≤ k → k ≤ d → Isometry X → Isometry Y → (∑ i, ‖a i‖ ^ 2) = 1 →
    (s = 1 ∨ s = -1) →
    ∃ (N : Mat k k) (hN : N.IsHermitian),
      (∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) ∧
      N.trace = ((s * ((k : ℝ) - 2) : ℝ) : ℂ) ∧
      let D := diff X Y ((s : ℂ) • reflection a) N
      ∃ (hD : D.IsHermitian) (hSide : ((s : ℂ) • D).IsHermitian),
        Majorized (eigs D hD) (signedSpectrum d (sines X Y hM)) ∧
        ∀ i : Fin k, (eigs _ hSide).getD i.val 0 ≤ (sines X Y hM).getD i.val 0

def TransportCertificate : Prop := PrincipalCertificate → PrincipalChange → FrameCertificate


def PrefixCertificateData {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (σ : List ℝ) : Prop :=
  ∃ (N : Mat k k) (hN : N.IsHermitian),
    Contraction N hN ∧
    N.trace = (((k : ℝ) - 2 * (p : ℝ) : ℝ) : ℂ) ∧
    ∃ hD : (diff X Y (reflect A) N).IsHermitian,
      Majorized (eigs _ hD) (signedSpectrum d σ)

def GenericPrefixCertificate : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ),
    GenericPrefix X Y A c → PrefixCertificateData X Y A (List.ofFn fun i => sig (c i))

def PrincipalPrefixCertificate : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ),
    1 ≤ p → p < k → k ≤ d → Isometry A → Principal X Y c →
    PrefixCertificateData X Y A (List.ofFn fun i => sig (c i))

def RegistryPrefix : Prop :=
  ∀ {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian),
    Isometry X → Isometry Y →
    ∀ p : ℕ, 1 ≤ p → p < k → |phi (change hX hY) p| ≤ rhs hA hM k

def Section5Generic : Prop :=
  Lemma1ClassInertia → Formula2Counts → Lemma2Coordinate → Lemma3OneCrossing →
    Lemma4TraceFamily → FiniteHinge → GenericPrefixCertificate

def Section5AllAngles : Prop := GenericPrefixCertificate → PrincipalPrefixCertificate

def Section5Corollary : Prop := PrincipalPrefixCertificate → PrincipalChange → RegistryPrefix

theorem frame_of_certificate (hTransport : TransportCertificate) (hCert : PrincipalCertificate)
    (hPrincipal : PrincipalChange) : FrameCertificate :=
  hTransport hCert hPrincipal

theorem endpoint_of_certificate (hTrace : TraceToRegistry) (hCert : PrincipalCertificate)
    (hPrincipal : PrincipalChange) (hProjection : ProjectionSpectrum) : RegistryEndpoint :=
  hTrace hCert hPrincipal hProjection

end
end Endpoint
end OMA.S_g_knyazev_argentati_sine
