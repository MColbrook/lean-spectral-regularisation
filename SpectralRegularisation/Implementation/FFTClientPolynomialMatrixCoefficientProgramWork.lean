module

/- Attributed source port of PolynomialMatrixCoefficientProgramWork; original pinned source SHA256 16fecf34e957f573d538a41e85529dec6d89039ebb415ead755aa45d5822811e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationCallerWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork

@[expose] public section

/-! A fixed coefficient-matrix product controller. All table addresses are
computed by charged Nat instructions. Scalar workspaces are reused only
after their values have been copied below the next live-output boundary. -/
noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 10013 0,.add 10000 0 10013,.add 10001 1 10013,
  .add 10002 15 10013,.add 10003 16 10013,.add 10004 17 10013,
  .literal 10014 1,.literal 10015 2,.mul 10005 10000 10000,
  .mul 10018 10015 10001,.add 10006 10018 10014,
  .mul 10019 10005 10006,.mul 10016 10015 10019,
  .add 10007 10004 10013,.add 10008 10007 10016,
  .add 10009 10008 10016,.add 10010 10009 10016,
  .add 10021 10010 10016,.mul 10020 10015 10006,
  .add 10011 10021 10020,.add 10012 10011 10020]

def leftAssignments : List Assignment := [
  .add 0 10005 10013,.add 1 10001 10013,.add 2 10006 10013,
  .add 15 10002 10013,.add 16 10007 10013,.add 18 10011 10013,.add 17 10012 10013]

def rightAssignments : List Assignment := [
  .add 0 10005 10013,.add 1 10001 10013,.add 2 10006 10013,
  .add 15 10003 10013,.add 16 10008 10013,.add 18 10011 10013,.add 17 10012 10013]

def pointAssignments : List Assignment := [
  .add 0 10000 10013,.add 1 10006 10013,.add 15 10007 10013,
  .add 16 10008 10013,.add 17 10009 10013]

def interpolationAssignments : List Assignment := [
  .add 0 10005 10013,.add 1 10006 10013,.add 15 10009 10013,.add 16 10010 10013]

def returnAssignments : List Assignment := [
  .add 0 10000 10013,.add 1 10006 10013,.add 16 10010 10013]

variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,
  (NLANaturalIndexCode.program leftAssignments).length,
  (NLAFFTClientPolynomialArrayEvaluationProgram.arrayProgram K).length,
  (NLANaturalIndexCode.program rightAssignments).length,
  (NLAFFTClientPolynomialArrayEvaluationProgram.arrayProgram K).length,
  (NLANaturalIndexCode.program pointAssignments).length,
  (NLAPolynomialMatrixPointProgram.pointProgram scheme).length,
  (NLANaturalIndexCode.program interpolationAssignments).length,
  (NLAFFTClientPolynomialArrayInterpolationProgram.arrayProgram K).length,
  (NLANaturalIndexCode.program returnAssignments).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => call K scheme 1 2 (NLANaturalIndexCode.program leftAssignments)
  | 2 => call K scheme 2 3 (NLAFFTClientPolynomialArrayEvaluationProgram.arrayProgram K)
  | 3 => call K scheme 3 4 (NLANaturalIndexCode.program rightAssignments)
  | 4 => call K scheme 4 5 (NLAFFTClientPolynomialArrayEvaluationProgram.arrayProgram K)
  | 5 => call K scheme 5 6 (NLANaturalIndexCode.program pointAssignments)
  | 6 => call K scheme 6 7 (NLAPolynomialMatrixPointProgram.pointProgram scheme)
  | 7 => call K scheme 7 8 (NLANaturalIndexCode.program interpolationAssignments)
  | 8 => call K scheme 8 9 (NLAFFTClientPolynomialArrayInterpolationProgram.arrayProgram K)
  | 9 => call K scheme 9 10 (NLANaturalIndexCode.program returnAssignments)
  | _ => [.halt]

def coefficientProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 11).flatMap (block K scheme)

def beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 11).take b).flatMap (block K scheme)

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 11).drop (b+1)).flatMap (block K scheme)

def callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address K scheme b) s with pc:=address K scheme next}

theorem block_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<11) :
    (block K scheme b).length=(blockLengths K scheme).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<11) :
    coefficientProgram K scheme=beforeBlocks K scheme b++block K scheme b++afterBlocks K scheme b := by
  interval_cases b <;>
    simp [coefficientProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem block_lengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (List.range 11).map (fun j => (block K scheme j).length) = blockLengths K scheme := by
  change [(block K scheme 0).length,(block K scheme 1).length,(block K scheme 2).length,(block K scheme 3).length,(block K scheme 4).length,(block K scheme 5).length,(block K scheme 6).length,(block K scheme 7).length,(block K scheme 8).length,(block K scheme 9).length,(block K scheme 10).length] = blockLengths K scheme
  rw [block_length K scheme 0 (by decide),block_length K scheme 1 (by decide),block_length K scheme 2 (by decide),block_length K scheme 3 (by decide),block_length K scheme 4 (by decide),block_length K scheme 5 (by decide),block_length K scheme 6 (by decide),block_length K scheme 7 (by decide),block_length K scheme 8 (by decide),block_length K scheme 9 (by decide),block_length K scheme 10 (by decide)]
  rfl

theorem beforeBlocks_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<11) :
    (beforeBlocks K scheme b).length=address K scheme b := by
  change (((List.range 11).take b).flatMap (block K scheme)).length =
    ((blockLengths K scheme).take b).sum
  rw [List.length_flatMap,List.map_take,block_lengths K scheme]

theorem program_at_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ)
    (kernel : Program) (hb : b<11) (hBlock : block K scheme b=call K scheme b next kernel) :
    coefficientProgram K scheme=embedProgram (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
      (.copy 0 0 (address K scheme next)) := by
  rw [program_split K scheme b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length K scheme b hb]

theorem execute_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ)
    (kernel : Program) (hb : b<11) (hBlock : block K scheme b=call K scheme b next kernel)
    (s result : MachineState) (hpc : s.pc=address K scheme b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (coefficientProgram K scheme) (ticks+1) s=some (callResult K scheme b next result) := by
  let initial : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks K scheme b).length initial=s := by
    cases s
    simp_all only [initial,relocateState,beforeBlocks_length K scheme b hb,Nat.add_zero]
  have hEmbed := embedProgram_execute (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) ticks initial result he
  rw [hStart,←program_at_call K scheme b next kernel hb hBlock] at hEmbed
  have hAt := embedProgram_halt_target (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) result hh
  rw [←program_at_call K scheme b next kernel hb hBlock,beforeBlocks_length K scheme b hb] at hAt
  change (coefficientProgram K scheme)[address K scheme b+result.pc]?=
    some (.copy 0 0 (address K scheme next)) at hAt
  have hStep : execute (coefficientProgram K scheme) 1 (relocateState (address K scheme b) result)=
      some (callResult K scheme b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length K scheme b hb] using hStep

theorem program_halted (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc=address K scheme 10) : Halted (coefficientProgram K scheme) s := by
  rw [Halted,hpc,program_split K scheme 10 (by decide),←beforeBlocks_length K scheme 10 (by decide)]
  simp [block]

end NLAFFTClientPolynomialMatrixCoefficientProgram
