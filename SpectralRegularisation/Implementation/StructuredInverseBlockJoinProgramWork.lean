module

public import SpectralRegularisation.Implementation.PositiveInverseOutputAssemblyWork
public import SpectralRegularisation.Implementation.StructuredSchurUpdateWordsWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Ordinary already computed blocks. The scratch base is a charged allocator
result, not a prepared block assembly or inverse. -/
structure Data where
  n : ℕ
  k : ℕ
  correction : ℕ
  upper : ℕ
  lower : ℕ
  childInverse : ℕ
  scratch : ℕ
  output : ℕ

def Layout (d : Data) : Prop :=
  d.k+2*d.n*d.n ≤ d.scratch ∧ d.correction+2*d.n*d.n ≤ d.scratch ∧
  d.upper+2*d.n*d.n ≤ d.scratch ∧ d.lower+2*d.n*d.n ≤ d.scratch ∧
  d.childInverse+2*d.n*d.n ≤ d.scratch ∧ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ d.scratch

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 4500 = d.n
  k_eq : s.indices 4501 = d.k
  correction_eq : s.indices 4502 = d.correction
  upper_eq : s.indices 4503 = d.upper
  lower_eq : s.indices 4504 = d.lower
  childInverse_eq : s.indices 4505 = d.childInverse
  scratch_eq : s.indices 4506 = d.scratch
  output_eq : s.indices 4507 = d.output

def controlsArguments : List Assignment := [
  .literal 1110 0,.literal 1111 1,.literal 1112 2,
  .add 1102 4500 1110,.mul 1100 1102 1112,.literal 1101 0,
  .mul 1070 1100 1100,.add 1200 4506 1110,.literal 1201 0,.literal 1202 0]

def copyArguments (sourceIndex offset : ℕ) : List Assignment := [
  .mul 0 1102 1102,.mul 0 0 1112,.add 15 sourceIndex 1110]++
  NLAUniformPositiveInverseProgram.slotAssignments 16 offset

def copySources (sourceIndex offset : ℕ) : List Program :=
  [program (copyArguments sourceIndex offset),copyWordsProgram]

def prepareSources : List Program := [program controlsArguments]++
  copySources 4501 12++copySources 4505 20++copySources 4503 22++
  copySources 4504 24++copySources 4502 26

def cropArguments : List Assignment := [
  .mul 0 1100 1100,.mul 0 0 1112,.add 16 4507 1110]++
  NLAUniformPositiveInverseProgram.slotAssignments 15 2

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  prepareSources++NLAUniformPositiveInverseProgram.sources scheme 13++
  [program cropArguments,copyWordsProgram]

def joinProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def joinClock (n : ℕ) : ℕ := 320*((n+n)*(n+n)+1)+108*n*n+110

def workspaceEnd (d : Data) : ℕ := d.scratch+28*(d.n+d.n)*(d.n+d.n)

end NLAStructuredInverseBlockJoinProgram
