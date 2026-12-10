module

/- Attributed source port of BatchedCoreTwoProductProgramWork; original pinned source SHA256 86fe49990b2dcab30abf39497f5d846817389fa8475aeb6fc5c6edca7791e4ad. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyCodeWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyClockWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientCallerWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialJoinCorrectnessWork

@[expose] public section

/-! Executable two-product lower/leaf controller. Channels and physical
width stay separate from the coefficient precision. The U chunk-row count
is computed by the ordinary covering loop. All polynomials are ghost views
of input words; none is a runtime input. Correctness is proved separately. -/
noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def setupAssignments : List Assignment := [
  .literal 18030 0,.literal 18031 1,.literal 18032 2,.literal 18033 3,
  .add 18000 0 18030,.add 18001 1 18030,.add 18002 2 18030,.add 18003 3 18030,
  .add 18004 4 18030,.add 18005 5 18030,.add 18006 6 18030,.add 18007 7 18030,.add 18008 8 18030,
  .add 18009 15 18030,.add 18010 16 18030,.add 18011 17 18030,
  .add 18012 18 18030,.add 18013 19 18030,.add 18014 20 18030,
  .mul 18016 18032 18004,.mul 18017 18033 18004,
  .mul 18018 18001 18005,.mul 18019 18001 18003,.mul 18020 18002 18003,
  .mul 18021 18003 18016,.mul 18022 18001 18021,.mul 18023 18002 18021]

def coverAssignments : List Assignment := [.add 1600 18005 18030,.add 1601 18004 18030]

def bufferAssignments : List Assignment := [
  .add 18015 1611 18030,.add 18040 18013 18030,
  .mul 18041 18015 18001,.mul 18042 18041 18004,.mul 18043 18032 18042,
  .add 18044 18040 18043,.mul 18045 18019 18004,.mul 18046 18032 18045,
  .add 18047 18044 18046,.mul 18048 18003 18002,.mul 18049 18048 18016,
  .mul 18050 18032 18049,.add 18051 18047 18050,
  .mul 18052 18015 18003,.mul 18053 18001 18002,.add 18054 18052 18053,
  .mul 18055 18054 18016,.mul 18056 18032 18055,.add 18057 18051 18056,
  .mul 18058 18015 18002,.mul 18059 18058 18017,.mul 18060 18032 18059,
  .add 18061 18057 18060]

def lowerAssignments : List Assignment := [
  .add 18024 18016 18030,.add 18025 18015 18030,.add 18026 18001 18030,
  .add 18027 18003 18030,.add 18028 18016 18030,.add 18029 18016 18030,
  .add 18034 18017 18030,.add 18065 18040 18030,.add 18066 18044 18030,
  .add 18067 18051 18030,.add 18068 18047 18030,.add 18069 18003 18030]

def leafAssignments : List Assignment := [
  .add 18024 18004 18030,.add 18025 18001 18030,.add 18026 18003 18030,
  .add 18027 18002 18030,.add 18028 18004 18030,.add 18029 18004 18030,
  .add 18034 18016 18030,.add 18065 18044 18030,.add 18066 18047 18030,
  .add 18067 18040 18030,.add 18068 18051 18030,.add 18069 18001 18030]

def weightAssignments : List Assignment := [
  .add 0 18015 18030,.add 1 18015 18030,.add 2 18001 18030,
  .add 3 18004 18030,.add 4 18004 18030,.literal 5 0,.literal 6 0,
  .add 7 18004 18030,.add 8 18005 18030,.add 9 18005 18030,
  .add 10 18001 18030,.literal 11 0,.add 15 18009 18030,.add 16 18040 18030]

def leftAssignments : List Assignment := [
  .add 0 18001 18030,.add 1 18001 18030,.add 2 18003 18030,
  .add 3 18004 18030,.add 4 18004 18030,.literal 5 0,.literal 6 0,
  .add 7 18021 18030,.add 8 18016 18030,.add 9 18022 18030,
  .add 10 18003 18030,.literal 11 0,.add 15 18010 18030,.add 16 18044 18030]

def rightAssignments : List Assignment := [
  .add 0 18003 18030,.add 1 18003 18030,.add 2 18002 18030,
  .add 3 18004 18030,.add 4 18024 18030,.literal 5 0,.literal 6 0,
  .add 7 18016 18030,.add 8 18021 18030,.add 9 18021 18030,
  .add 10 18002 18030,.literal 11 0,.add 15 18011 18030,.add 16 18047 18030]

def firstAssignments : List Assignment := [
  .add 0 18000 18030,.add 1 18025 18030,.add 2 18026 18030,.add 3 18027 18030,
  .add 4 18004 18030,.add 5 18028 18030,.add 15 18065 18030,.add 16 18066 18030,
  .add 17 18051 18030,.add 18 18014 18030]

def secondAssignments : List Assignment := [
  .add 0 18000 18030,.add 1 18015 18030,.add 2 18069 18030,.add 3 18002 18030,
  .add 4 18029 18030,.add 5 18034 18030,.add 15 18067 18030,.add 16 18068 18030,
  .add 17 18057 18030,.add 18 18014 18030]

def joinAssignments : List Assignment := [
  .add 0 18015 18030,.add 1 18002 18030,.add 2 18034 18030,.add 3 18006 18030,
  .add 4 18004 18030,.add 5 18007 18030,.add 15 18057 18030,.add 16 18012 18030]

def returnAssignments : List Assignment := [.add 17 18061 18030]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program setupAssignments).length,(program coverAssignments).length,NLANaturalTileCover.coverProgram.length,
  (program bufferAssignments).length,1,(program lowerAssignments).length,(program leafAssignments).length,
  (program weightAssignments).length,NLABatchedPolynomialWindowProgram.panelProgram.length,
  (program leftAssignments).length,NLABatchedPolynomialWindowProgram.panelProgram.length,
  (program rightAssignments).length,NLABatchedPolynomialWindowProgram.panelProgram.length,
  (program firstAssignments).length,(NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme).length,
  (program secondAssignments).length,(NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme).length,
  (program joinAssignments).length,NLABatchedPolynomialJoinProgram.joinProgram.length,
  (program returnAssignments).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program setupAssignments)
  | 1 => call K scheme 1 2 (program coverAssignments)
  | 2 => call K scheme 2 3 NLANaturalTileCover.coverProgram
  | 3 => call K scheme 3 4 (program bufferAssignments)
  | 4 => [.indexBranchLT 18008 18031 (address K scheme 5) (address K scheme 6)]
  | 5 => call K scheme 5 7 (program lowerAssignments)
  | 6 => call K scheme 6 7 (program leafAssignments)
  | 7 => call K scheme 7 8 (program weightAssignments)
  | 8 => call K scheme 8 9 NLABatchedPolynomialWindowProgram.panelProgram
  | 9 => call K scheme 9 10 (program leftAssignments)
  | 10 => call K scheme 10 11 NLABatchedPolynomialWindowProgram.panelProgram
  | 11 => call K scheme 11 12 (program rightAssignments)
  | 12 => call K scheme 12 13 NLABatchedPolynomialWindowProgram.panelProgram
  | 13 => call K scheme 13 14 (program firstAssignments)
  | 14 => call K scheme 14 15 (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme)
  | 15 => call K scheme 15 16 (program secondAssignments)
  | 16 => call K scheme 16 17 (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme)
  | 17 => call K scheme 17 18 (program joinAssignments)
  | 18 => call K scheme 18 19 NLABatchedPolynomialJoinProgram.joinProgram
  | 19 => call K scheme 19 20 (program returnAssignments)
  | _ => [.halt]

def twoProductProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 21).flatMap (block K scheme)

theorem twoProductProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (twoProductProgram K scheme).length=
      2*(NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme).length+532 := by
  simp [twoProductProgram,List.range_succ,block,call,program_length,
    setupAssignments,coverAssignments,bufferAssignments,lowerAssignments,leafAssignments,
    weightAssignments,leftAssignments,rightAssignments,firstAssignments,secondAssignments,
    joinAssignments,returnAssignments,NLANaturalTileCover.coverProgram_length,
    NLABatchedPolynomialWindowExecution.panelProgram_length,NLABatchedPolynomialJoinProgram.joinProgram_length,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,two_mul]

end NLAFFTClientBatchedCoreTwoProductProgram

