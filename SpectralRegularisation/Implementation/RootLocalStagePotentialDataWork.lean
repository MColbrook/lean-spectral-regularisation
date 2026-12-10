module

public import SpectralRegularisation.Implementation.RootOldPolePhysicalSourceWork
public import SpectralRegularisation.Implementation.RootPhaseParametersMathWork

@[expose] public section

/-! Exact intended approved parameter/point fields, with each structure
field written separately. Existing accepted Solution exports supply the
older collision, weighted-phase, norm and correction mathematics. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix WithLp NLADegreeOneStationaryCount
open scoped BigOperators Matrix.Norms.L2Operator

def paperM (n depth : ℕ) : ℕ :=
  NLARootPhaseParameters.phaseM n (if n < 2^20 then 2 else depth)

def paperK (n : ℕ) : ℕ := NLARootPhaseParameters.phaseK n

structure Parameters where
  n : ℕ
  depth : ℕ
  L : ℕ
  delta : ℝ
  radius : ℝ
  order : 2 ≤ n
  delta_positive : 0 < delta
  delta_half : delta < 1/2
  level_positive : 1 ≤ L
  level_cover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L
  level_minimal : ∀ l : ℕ,l < L → (2:ℝ)^l < 64*(n:ℝ)/delta
  radius_positive : 0 < radius
  radius_dyadic : ∃ j : ℤ,radius=(2:ℝ)^j
  radius_feasible : radius^2 ≤ delta^2*(paperM n depth:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(L:ℝ))
  radius_next : delta^2*(paperM n depth:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(L:ℝ)) < (2*radius)^2

def accelerated (p : Parameters) : Prop := p.depth ≤ 1 ∧ 2^20 ≤ p.n
def d (p : Parameters) : ℕ := p.n*(p.n-1)
def T (p : Parameters) : ℕ := 2^16*p.n^2*p.L
def nu (p : Parameters) : ℝ := (2:ℝ)^24*(p.n:ℝ)^2*(p.L:ℝ)/p.delta^2
def eta (p : Parameters) : ℝ := p.delta/((2:ℝ)^30*(p.n:ℝ)^2*(p.L:ℝ))
def G0 (p : Parameters) : ℝ := (p.delta/(8*(p.n:ℝ)))^(d p)/16
def H (p : Parameters) : ℝ := (2:ℝ)^((256*p.n*p.L)^8)
def M (p : Parameters) : ℝ := (2:ℝ)^20*(p.n:ℝ)/p.radius
def Q (p : Parameters) : ℝ := 32*M p
def Qterm (p : Parameters) : ℝ := (2:ℝ)^12/p.radius

structure Point (n : ℕ) where
  B : CMatrix n
  E : CMatrix n

def frob {n : ℕ} (A : CMatrix n) : ℝ := Real.sqrt (frobeniusSquared A)
def potential (p : Parameters) (x : Point p.n) : ℝ :=
  Real.log ‖x.B.charpoly.discr‖-nu p*frobeniusSquared x.E
def proxyError {n : ℕ} (Bseed : CMatrix n) (x : Point n) : ℝ := frob (x.B-Bseed-x.E)
def pointOfWords (n : ℕ) (s : MachineState) (bAddress eAddress : ℕ) : Point n :=
  ⟨NLAMatrixMemoryRefinement.readMatrix s.memory bAddress n,
    NLAMatrixMemoryRefinement.readMatrix s.memory eAddress n⟩
def seedOfWords (n : ℕ) (initial : MachineState) : CMatrix n :=
  NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 91086) n
def initializedPoint (n : ℕ) (final : MachineState) : Point n :=
  ⟨NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 21) n,0⟩
def rowOuter {n : ℕ} (u vrow : Fin n → ℂ) : CMatrix n := fun i j=>u i*vrow j
def coefficient (p : Parameters) (E F0 : CMatrix p.n) : ℂ :=
  ((2*nu p*p.radius:ℝ):ℂ)*Matrix.trace (Eᴴ*F0)
def phasePoint (p : Parameters) (x : Point p.n) (F F0 : CMatrix p.n) (z : ℂ) : Point p.n :=
  ⟨x.B+((p.radius:ℂ)*z) • F,x.E+((p.radius:ℂ)*z) • F0⟩
def corrected {n : ℕ} (x : Point n) (C : CMatrix n) : Point n := ⟨x.B+C,x.E⟩

/- This is an explicit mathematical postcondition of the existing weighted
phase theorem/program, never a supplied potential-gain certificate. -/
structure PhaseChoice (p : Parameters) (x : Point p.n) (F F0 : CMatrix p.n)
    (A : ℕ) (c0 z : ℂ) : Prop where
  close : ‖c0-coefficient p x.E F0‖ ≤ 1/100
  budget : 1+|c0.re|+|c0.im| ≤ (A:ℝ)
  radius : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*((2*p.n+64*A:ℕ):ℝ))
  weighted : ∀ w : ℂ,‖w‖=1 →
    (9/10:ℝ)*‖(x.B+((p.radius:ℂ)*w) • F).charpoly.discr*
      Complex.exp (-(coefficient p x.E F0)*w)‖ ≤
    ‖(x.B+((p.radius:ℂ)*z) • F).charpoly.discr*
      Complex.exp (-(coefficient p x.E F0)*z)‖

end NLARootLocalStagePotential
end
