module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorRootWork
public import SpectralRegularisation.Implementation.StructuredProductNumeratorRuntimeWork
public import SpectralRegularisation.Implementation.EqualThinNodeCallWork
public import SpectralRegularisation.Implementation.DiagonalProductMatrixWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

structure Data where
  n : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  ua : ℕ
  va : ℕ
  ub : ℕ
  vb : ℕ
  nodeA : ℕ
  nodeC : ℕ
  output : ℕ

def squareWords (d : Data) : ℕ := 2*d.n*d.n
def thinWords (d : Data) : ℕ := 2*d.n*d.w
def freshBase (d : Data) : ℕ := d.a+d.b+d.ua+d.va+d.ub+d.vb+d.nodeA+d.nodeC+d.output+
  2*squareWords d+4*thinWords d+4*d.n
def diagonalBase (d : Data) : ℕ := freshBase d+squareWords d
def localEnd (d : Data) : ℕ := diagonalBase d+2*d.n
def numeratorData (d : Data) : NLAStructuredProductNumeratorProgram.Data :=
  ⟨d.n,d.w,d.a,d.b,d.ua,d.va,d.ub,d.vb,freshBase d⟩

def allocationArguments : List Assignment := [
  .literal 3580 0,.literal 3581 2,
  .mul 3582 3500 3500,.mul 3582 3582 3581,
  .mul 3583 3500 3501,.mul 3583 3583 3581,.mul 3584 3500 3581,
  .add 3590 3502 3503,.add 3590 3590 3504,.add 3590 3590 3505,
  .add 3590 3590 3506,.add 3590 3590 3507,.add 3590 3590 3508,
  .add 3590 3590 3509,.add 3590 3590 3510,
  .add 3590 3590 3582,.add 3590 3590 3582,
  .add 3590 3590 3583,.add 3590 3590 3583,.add 3590 3590 3583,.add 3590 3590 3583,
  .add 3590 3590 3584,.add 3590 3590 3584,.add 3591 3590 3582,
  .add 3000 3500 3580,.add 3001 3501 3580,.add 3002 3502 3580,
  .add 3003 3503 3580,.add 3004 3504 3580,.add 3005 3505 3580,
  .add 3006 3506 3580,.add 3007 3507 3580,.add 3008 3590 3580]

def diagonalArguments : List Assignment := [
  .add 2000 3500 3580,.add 2001 3502 3580,.add 2002 3503 3580,.add 2003 3591 3580]
def completionArguments : List Assignment := [
  .add 0 3500 3580,.add 20 3590 3580,.add 21 3508 3580,
  .add 22 3509 3580,.add 23 3510 3580,.add 24 3591 3580]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,NLAStructuredProductNumeratorProgram.numeratorProgram scheme,
  program diagonalArguments,NLADiagonalProductProgram.diagonalProgram,
  program completionArguments,NLANodewiseCompleteProgram.completeProgram]

/-- Computes the numerator and the true ordinary AB diagonal, then performs
actual node comparisons/guarded divisions. No product or diagonal table input. -/
def structuredProductProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def productClock (q R : ℕ) (d : Data) : ℕ :=
  NLAStructuredProductNumeratorProgram.numeratorClock q R (numeratorData d)+
    (18*d.n*d.n+15*d.n+6)+NLANodewiseCompleteRoot.rootClock d.n+allocationArguments.length+16

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 3500 = d.n
  w_eq : s.indices 3501 = d.w
  a_eq : s.indices 3502 = d.a
  b_eq : s.indices 3503 = d.b
  ua_eq : s.indices 3504 = d.ua
  va_eq : s.indices 3505 = d.va
  ub_eq : s.indices 3506 = d.ub
  vb_eq : s.indices 3507 = d.vb
  nodeA_eq : s.indices 3508 = d.nodeA
  nodeC_eq : s.indices 3509 = d.nodeC
  output_eq : s.indices 3510 = d.output

structure Caches (d : Data) (s : MachineState) : Prop extends Inputs d s where
  zero : s.indices 3580 = 0
  fresh_eq : s.indices 3590 = freshBase d
  diagonal_eq : s.indices 3591 = diagonalBase d

end NLAStoredStructuredProductProgram
