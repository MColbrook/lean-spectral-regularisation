module

public import SpectralRegularisation.Implementation.StructuredInverseSchurCallerWork
public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinRootWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Ordinary retained first-phase arrays plus the second child's ordinary
inverse. All addresses are runtime Nat registers, not encoded matrix oracles. -/
structure Data where
  n : ℕ
  w : ℕ
  k : ℕ
  t : ℕ
  p : ℕ
  q : ℕ
  lu : ℕ
  rv : ℕ
  us : ℕ
  vs : ℕ
  schur : ℕ
  leftNodes : ℕ
  rightNodes : ℕ
  base : ℕ
  output : ℕ

def squareWords (d : Data) : ℕ := 2*d.n*d.n
def thinWords (d : Data) : ℕ := 2*d.n*d.w
def zeroBase (d : Data) : ℕ := d.base
def negativeBase (d : Data) : ℕ := d.base+squareWords d
def syntheticBase (d : Data) : ℕ := negativeBase d+squareWords d

/-- The same checked Schur code is reused on [[S,Q],[P,-K]], with swapped
node halves. Its unused last Schur block is -K-(PT)Q. -/
def syntheticData (d : Data) : NLAStructuredInverseSchurProgram.Data :=
  ⟨d.n,d.w,d.t,d.q,d.p,negativeBase d,d.us,d.lu,d.vs,d.rv,d.rightNodes,d.leftNodes,syntheticBase d⟩

def joinData (d : Data) : NLAStructuredInverseBlockJoinProgram.Data :=
  ⟨d.n,d.k,NLAStructuredInverseSchurProgram.correction (syntheticData d),
    NLAStructuredInverseSchurProgram.lowerSolve (syntheticData d),
    NLAStructuredInverseSchurProgram.upperSolve (syntheticData d),d.t,
    NLAStructuredInverseSchurProgram.liveEnd (syntheticData d),d.output⟩

def rawSpans (d : Data) : List (ℕ × ℕ) :=
  [(d.k,squareWords d),(d.t,squareWords d),(d.p,squareWords d),(d.q,squareWords d),
    (d.schur,squareWords d),(d.lu,thinWords d),(d.rv,thinWords d),(d.us,thinWords d),(d.vs,thinWords d),
    (d.leftNodes,2*d.n),(d.rightNodes,2*d.n),(d.output,2*(d.n+d.n)*(d.n+d.n))]

def Layout (d : Data) : Prop := ∀ span ∈ rawSpans d, span.1+span.2 ≤ d.base

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 4600 = d.n
  w_eq : s.indices 4601 = d.w
  k_eq : s.indices 4602 = d.k
  t_eq : s.indices 4603 = d.t
  p_eq : s.indices 4604 = d.p
  q_eq : s.indices 4605 = d.q
  lu_eq : s.indices 4606 = d.lu
  rv_eq : s.indices 4607 = d.rv
  us_eq : s.indices 4608 = d.us
  vs_eq : s.indices 4609 = d.vs
  schur_eq : s.indices 4610 = d.schur
  leftNodes_eq : s.indices 4611 = d.leftNodes
  rightNodes_eq : s.indices 4612 = d.rightNodes
  base_eq : s.indices 4613 = d.base
  output_eq : s.indices 4614 = d.output

def allocationArguments : List Assignment := [
  .literal 4620 0,.literal 4621 2,.mul 4622 4600 4600,.mul 4622 4622 4621,
  .add 4623 4613 4620,.add 4624 4623 4622,.add 4625 4624 4622,
  .add 0 4622 4620,.add 16 4623 4620,
  .add 4200 4600 4620,.add 4201 4601 4620,.add 4202 4603 4620,.add 4203 4605 4620,
  .add 4204 4604 4620,.add 4205 4624 4620,.add 4206 4608 4620,.add 4207 4606 4620,
  .add 4208 4609 4620,.add 4209 4607 4620,.add 4210 4612 4620,.add 4211 4611 4620,.add 4212 4625 4620]

def negateArguments : List Assignment := [
  .add 0 4622 4620,.add 15 4623 4620,.add 16 4602 4620,.add 17 4624 4620]

def joinArguments : List Assignment := [
  .add 4500 4600 4620,.add 4501 4602 4620,.add 4502 4236 4620,.add 4503 4235 4620,
  .add 4504 4234 4620,.add 4505 4603 4620,.add 4506 4237 4243,.add 4507 4614 4620]

def prefixSources : List Program := [program allocationArguments,NLAMemoryZero.zeroProgram,
  program negateArguments,NLARealWordSubtract.subtractProgram]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  prefixSources++[NLAStructuredInverseSchurProgram.schurProgram scheme,
    program joinArguments,NLAStructuredInverseBlockJoinProgram.joinProgram scheme]

def afterChildProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def afterChildClock (q R : ℕ) (d : Data) : ℕ :=
  NLAStructuredInverseSchurProgram.schurClock q R (syntheticData d)+
    NLAStructuredInverseBlockJoinProgram.joinClock d.n+26*d.n*d.n+allocationArguments.length+31

structure Caches (d : Data) (s : MachineState) : Prop extends Inputs d s where
  zero : s.indices 4620 = 0
  words_eq : s.indices 4622 = squareWords d
  zeroBase_eq : s.indices 4623 = zeroBase d
  negative_eq : s.indices 4624 = negativeBase d
  synthetic_eq : s.indices 4625 = syntheticBase d

end NLAStructuredInverseAfterChildProgram
