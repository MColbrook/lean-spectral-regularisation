module

public import SpectralRegularisation.Implementation.SourceGramAllocationWork
public import SpectralRegularisation.Implementation.SourceAuxiliaryNodeValuesWork
public import SpectralRegularisation.Implementation.StoredStructuredProductClientWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout

/-- All original addresses and all destinations are ordinary index words.
The allocation preceding these lists derives them from six input words. -/
def tableArguments : List Assignment := [
  .add 7400 8000 8010,.add 7401 8016 8010,.add 7402 8017 8010]
def adjointArguments : List Assignment := [
  .add 1500 8000 8010,.add 1501 8000 8010,.add 1502 8002 8010,.add 1503 8018 8010]
def thinArguments : List Assignment := [
  .add 7500 8000 8010,.add 7501 8001 8010,.add 7502 8002 8010,
  .add 7503 8003 8010,.add 7504 8019 8010,.add 7505 8020 8010]
def negativeArguments : List Assignment := [
  .add 0 8014 8010,.add 15 8004 8010,.add 17 8021 8010]
def leftStackArguments : List Assignment := [
  .add 7700 8001 8010,.add 7701 8000 8010,.add 7702 8021 8010,
  .add 7703 8020 8010,.add 7704 8022 8010]
def leftGeneratorArguments : List Assignment := [
  .add 1500 8027 8010,.add 1501 8000 8010,.add 1502 8022 8010,.add 1503 8023 8010]
def rightGeneratorArguments : List Assignment := [
  .add 7700 8001 8010,.add 7701 8000 8010,.add 7702 8020 8010,
  .add 7703 8004 8010,.add 7704 8024 8010]
def negativeAdjointArguments : List Assignment := [
  .add 1500 8001 8010,.add 1501 8000 8010,.add 1502 8021 8010,.add 1503 8025 8010]
def productArguments : List Assignment := [
  .add 3500 8000 8010,.add 3501 8001 8010,.add 3502 8018 8010,
  .add 3503 8002 8010,.add 3504 8025 8010,.add 3505 8019 8010,
  .add 3506 8003 8010,.add 3507 8004 8010,.add 3508 8017 8010,
  .add 3509 8017 8010,.add 3510 8026 8010]

def productData (n w y u v anchor : ℕ) : NLAStoredStructuredProductProgram.Data :=
  ⟨n,w,adjointY n w y u v anchor,y,negativeAdjointV n w y u v anchor,
    adjointU n w y u v anchor,u,v,rightNodes n w y u v anchor,
    rightNodes n w y u v anchor,gram n w y u v anchor⟩

/-- ONE finite code, depending only on the fixed rational multiplication
scheme. It materializes auxiliary nodes, adjoints, both thin Gram generators,
and the ordinary Gram matrix. No product or Gram table is a runtime input. -/
def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,
  program tableArguments,NLASourceAuxiliaryTablesProgram.tablesProgram,
  program adjointArguments,NLARectangularConjugateTranspose.transposeProgram,
  program thinArguments,NLASourceGramThinProgram.thinProgram scheme,
  program negativeArguments,NLASourceWordNegation.negateProgram,
  program leftStackArguments,NLASourceRowStackProgram.stackProgram,
  program leftGeneratorArguments,NLARectangularConjugateTranspose.transposeProgram,
  program rightGeneratorArguments,NLASourceRowStackProgram.stackProgram,
  program negativeAdjointArguments,NLARectangularConjugateTranspose.transposeProgram,
  program productArguments,NLAStoredStructuredProductProgram.structuredProductProgram scheme]

def gramProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

/-- Honest natural clock before any width cap or exponent estimate. -/
def clock (q R n w y u v anchor : ℕ) : ℕ :=
  (18*n+22)+80*(n+n+1)^2+NLASourceGramThinProgram.clock q R n w+
  (7*(2*n*w)+7)+(24*w*n+28)+80*(w+w+n+1)^2+
  (24*w*n+28)+80*(w+n+1)^2+
  NLAStoredStructuredProductProgram.productClock q R (productData n w y u v anchor)+95

end NLASourceGramProgram
