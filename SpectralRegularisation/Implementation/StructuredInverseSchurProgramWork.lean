module

public import SpectralRegularisation.Implementation.LiveSchurUpdateRootWork
public import SpectralRegularisation.Implementation.StoredStructuredProductCallerWork
public import SpectralRegularisation.Implementation.ThinNodeMaterializeClientWork
public import SpectralRegularisation.Implementation.RealWordSubtractRectWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Ordinary data after the first recursive child has produced K=M^-1.
The mathematical client establishes that identity; it is not a RAM opcode. -/
structure Data where
  n : ℕ
  w : ℕ
  k : ℕ
  b : ℕ
  c : ℕ
  lowerRight : ℕ
  u1 : ℕ
  u2 : ℕ
  v1 : ℕ
  v2 : ℕ
  leftNodes : ℕ
  rightNodes : ℕ
  base : ℕ

def thinWords (d : Data) : ℕ := 2*d.n*d.w
def squareWords (d : Data) : ℕ := 2*d.n*d.n
def leftFactor (d : Data) : ℕ := d.base
def rightFactor (d : Data) : ℕ := leftFactor d+thinWords d
def schurU (d : Data) : ℕ := rightFactor d+thinWords d
def schurV (d : Data) : ℕ := schurU d+thinWords d
def upperSolve (d : Data) : ℕ := schurV d+thinWords d
def lowerSolve (d : Data) : ℕ := upperSolve d+squareWords d
def correction (d : Data) : ℕ := lowerSolve d+squareWords d
def schurBase (d : Data) : ℕ := correction d+squareWords d
def liveEnd (d : Data) : ℕ := schurBase d+squareWords d

def liveData (d : Data) : NLAStructuredSchurUpdateProgram.Data :=
  ⟨d.n,d.w,d.k,d.b,d.c,d.u1,d.u2,d.v1,d.v2,schurU d,schurV d⟩
def upperData (d : Data) : NLAThinNodeMaterializeProgram.Data :=
  ⟨d.n,d.w,leftFactor d,schurV d,d.leftNodes,d.rightNodes,upperSolve d⟩
def lowerData (d : Data) : NLAThinNodeMaterializeProgram.Data :=
  ⟨d.n,d.w,schurU d,rightFactor d,d.rightNodes,d.leftNodes,lowerSolve d⟩
def correctionData (d : Data) : NLAStoredStructuredProductProgram.Data :=
  ⟨d.n,d.w,lowerSolve d,d.b,schurU d,rightFactor d,d.u1,d.v2,d.rightNodes,d.rightNodes,correction d⟩

def allocationArguments : List Assignment := [
  .literal 4240 0,.literal 4241 2,
  .mul 4242 4200 4201,.mul 4242 4242 4241,
  .mul 4243 4200 4200,.mul 4243 4243 4241,
  .add 4230 4212 4240,.add 4231 4230 4242,.add 4232 4231 4242,.add 4233 4232 4242,
  .add 4234 4233 4242,.add 4235 4234 4243,.add 4236 4235 4243,.add 4237 4236 4243,
  .add 1850 4200 4240,.add 1851 4201 4240,.add 1852 4202 4240,.add 1853 4203 4240,
  .add 1854 4204 4240,.add 1855 4206 4240,.add 1856 4207 4240,.add 1857 4208 4240,
  .add 1858 4209 4240,.add 1859 4232 4240,.add 1860 4233 4240,
  .add 2400 4230 4240,.add 2401 4231 4240]

def upperArguments : List Assignment := [
  .add 2100 4200 4240,.add 2101 4201 4240,.add 2102 4230 4240,.add 2103 4233 4240,
  .add 2104 4210 4240,.add 2105 4211 4240,.add 2106 4234 4240]
def lowerArguments : List Assignment := [
  .add 2100 4200 4240,.add 2101 4201 4240,.add 2102 4232 4240,.add 2103 4231 4240,
  .add 2104 4211 4240,.add 2105 4210 4240,.add 2106 4235 4240]
def correctionArguments : List Assignment := [
  .add 3500 4200 4240,.add 3501 4201 4240,.add 3502 4235 4240,.add 3503 4203 4240,
  .add 3504 4232 4240,.add 3505 4231 4240,.add 3506 4206 4240,.add 3507 4209 4240,
  .add 3508 4211 4240,.add 3509 4211 4240,.add 3510 4236 4240]
def subtractionArguments : List Assignment := [
  .add 0 4243 4240,.add 15 4205 4240,.add 16 4236 4240,.add 17 4237 4240]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,NLALiveSchurUpdateProgram.liveProgram scheme,
  program upperArguments,NLAThinNodeMaterializeProgram.materializeProgram scheme,
  program lowerArguments,NLAThinNodeMaterializeProgram.materializeProgram scheme,
  program correctionArguments,NLAStoredStructuredProductProgram.structuredProductProgram scheme,
  program subtractionArguments,NLARealWordSubtract.subtractProgram]

def schurProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def schurClock (q R : ℕ) (d : Data) : ℕ :=
  NLALiveSchurUpdateProgram.liveClock q R (liveData d)+
    NLAThinNodeMaterializeProgram.materializeClock q R (upperData d)+
    NLAThinNodeMaterializeProgram.materializeClock q R (lowerData d)+
    NLAStoredStructuredProductProgram.productClock q R (correctionData d)+
    18*d.n*d.n+allocationArguments.length+46

def Layout (d : Data) : Prop :=
  d.k+squareWords d ≤ d.base ∧ d.b+squareWords d ≤ d.base ∧
    d.c+squareWords d ≤ d.base ∧ d.lowerRight+squareWords d ≤ d.base ∧
    d.u1+thinWords d ≤ d.base ∧ d.u2+thinWords d ≤ d.base ∧
    d.v1+thinWords d ≤ d.base ∧ d.v2+thinWords d ≤ d.base ∧
    d.leftNodes+2*d.n ≤ d.base ∧ d.rightNodes+2*d.n ≤ d.base

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 4200 = d.n
  w_eq : s.indices 4201 = d.w
  k_eq : s.indices 4202 = d.k
  b_eq : s.indices 4203 = d.b
  c_eq : s.indices 4204 = d.c
  lowerRight_eq : s.indices 4205 = d.lowerRight
  u1_eq : s.indices 4206 = d.u1
  u2_eq : s.indices 4207 = d.u2
  v1_eq : s.indices 4208 = d.v1
  v2_eq : s.indices 4209 = d.v2
  leftNodes_eq : s.indices 4210 = d.leftNodes
  rightNodes_eq : s.indices 4211 = d.rightNodes
  base_eq : s.indices 4212 = d.base

structure Caches (d : Data) (s : MachineState) : Prop extends Inputs d s where
  leftFactor_eq : s.indices 4230 = leftFactor d
  rightFactor_eq : s.indices 4231 = rightFactor d
  schurU_eq : s.indices 4232 = schurU d
  schurV_eq : s.indices 4233 = schurV d
  upperSolve_eq : s.indices 4234 = upperSolve d
  lowerSolve_eq : s.indices 4235 = lowerSolve d
  correction_eq : s.indices 4236 = correction d
  schurBase_eq : s.indices 4237 = schurBase d
  zero : s.indices 4240 = 0
  thin_eq : s.indices 4242 = thinWords d
  square_eq : s.indices 4243 = squareWords d

end NLAStructuredInverseSchurProgram
