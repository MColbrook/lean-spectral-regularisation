module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateProductsWork
public import SpectralRegularisation.Implementation.ThinNodeMaterializeThinCallWork
public import SpectralRegularisation.Implementation.RealWordAddRectWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-! Actual product-displacement numerator. For ordinary structured A,B,
the result is U_A*(V_A*B)+(A*U_B)*V_B. The four matrix products are
complete checked skinny/dense/thin programs; no square dense fallback or
matrix-product instruction occurs. Original arrays may alias the output. -/

structure Data where
  n : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  ua : ℕ
  va : ℕ
  ub : ℕ
  vb : ℕ
  output : ℕ

def thinWords (d : Data) : ℕ := 2*d.n*d.w
def squareWords (d : Data) : ℕ := 2*d.n*d.n
def freshBase (d : Data) : ℕ :=
  d.a+d.b+d.ua+d.va+d.ub+d.vb+d.output+2*squareWords d+4*thinWords d
def aubBase (d : Data) : ℕ := freshBase d+thinWords d
def firstBase (d : Data) : ℕ := aubBase d+thinWords d
def secondBase (d : Data) : ℕ := firstBase d+squareWords d
def temporaryEnd (d : Data) : ℕ := secondBase d+squareWords d

def allocationArguments : List Assignment := [
  .literal 3030 0,.literal 3031 2,
  .mul 3032 3000 3001,.mul 3032 3032 3031,
  .mul 3033 3000 3000,.mul 3033 3033 3031,
  .add 3020 3002 3003,.add 3020 3020 3004,.add 3020 3020 3005,
  .add 3020 3020 3006,.add 3020 3020 3007,.add 3020 3020 3008,
  .add 3020 3020 3033,.add 3020 3020 3033,
  .add 3020 3020 3032,.add 3020 3020 3032,.add 3020 3020 3032,.add 3020 3020 3032,
  .add 3021 3020 3032,.add 3022 3021 3032,.add 3023 3022 3033]

def rightArguments : List Assignment := [
  .add 1700 3000 3030,.add 1701 3001 3030,.add 1702 3003 3030,
  .add 1703 3005 3030,.add 1704 3020 3030]
def leftArguments : List Assignment := [
  .add 1600 3000 3030,.add 1601 3001 3030,.add 1602 3002 3030,
  .add 1603 3006 3030,.add 1604 3021 3030]
def firstArguments : List Assignment := [
  .add 1600 3000 3030,.add 1601 3001 3030,.add 1602 3004 3030,
  .add 1603 3020 3030,.add 1604 3022 3030]
def secondArguments : List Assignment := [
  .add 1600 3000 3030,.add 1601 3001 3030,.add 1602 3021 3030,
  .add 1603 3007 3030,.add 1604 3023 3030]
def additionArguments : List Assignment := [
  .add 0 3033 3030,.add 15 3022 3030,.add 16 3023 3030,.add 17 3008 3030]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,
  program rightArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme,
  program leftArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program firstArguments,NLAUniformThinProductProgram.thinProductProgram scheme,
  program secondArguments,NLAUniformThinProductProgram.thinProductProgram scheme,
  program additionArguments,NLARealWordAdd.addProgram]

def numeratorProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def numeratorClock (q R : ℕ) (d : Data) : ℕ :=
  NLASkinnyDenseProgram.rootClock q R d.n d.w+NLADenseSkinnyRoot.rootClock q R d.n d.w+
    2*NLAUniformThinProductRoot.rootClock q R d.n d.w+18*d.n*d.n+allocationArguments.length+42

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 3000 = d.n
  w_eq : s.indices 3001 = d.w
  a_eq : s.indices 3002 = d.a
  b_eq : s.indices 3003 = d.b
  ua_eq : s.indices 3004 = d.ua
  va_eq : s.indices 3005 = d.va
  ub_eq : s.indices 3006 = d.ub
  vb_eq : s.indices 3007 = d.vb
  output_eq : s.indices 3008 = d.output

structure Caches (d : Data) (s : MachineState) : Prop extends Inputs d s where
  fresh_eq : s.indices 3020 = freshBase d
  aub_eq : s.indices 3021 = aubBase d
  first_eq : s.indices 3022 = firstBase d
  second_eq : s.indices 3023 = secondBase d
  zero : s.indices 3030 = 0
  thin_eq : s.indices 3032 = thinWords d
  square_eq : s.indices 3033 = squareWords d

end NLAStructuredProductNumeratorProgram
