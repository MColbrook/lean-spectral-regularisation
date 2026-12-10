module

public import SpectralRegularisation.Implementation.IndividualPhysicalSignsTranslatedWork
public import SpectralRegularisation.Implementation.IndividualPhysicalSignsFramesWork
public import SpectralRegularisation.Implementation.IndividualRealComplexPackExecutionWork
public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdExecutionWork
public import SpectralRegularisation.Implementation.IndividualCoordinateMapExecutionWork
public import SpectralRegularisation.Implementation.IndividualMatrixVectorWork
public import SpectralRegularisation.Implementation.RootSeedColumnTransposeExactWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One fixed physical sign-and-coordinate program. Every setup, marshalling,
word copy, transpose, guard, product and chain transfer is ordinary code.
The six vector outputs and old-prefix frame are proved by subsequent stages. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def protectedIndices : List ℕ :=
  [0,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,4500]

def saveAssignments : List Assignment :=
  protectedIndices.zipIdx.map (fun entry=>.add (110940+entry.2) entry.1 110910)

def layoutAssignments : List Assignment := [
  .add 110000 0 110910,
  .mul 110005 110000 110000,
  .mul 110006 110005 110912,
  .mul 110007 110000 110912,
  .add 110004 110000 110911,
  .mul 110008 110004 110004,
  .mul 110020 110913 110008,
  .add 110021 110020 110006,
  .add 110022 110021 110006,
  .add 110023 110022 110000,
  .add 110900 31 110910,
  .add 110026 110900 110020,
  .add 110027 110900 110021,
  .add 110028 110900 110022,
  .add 110024 110900 110023,
  .add 110025 110024 110910,
  .add 110010 110025 110006,
  .add 110011 110010 110007,
  .add 110012 110011 110007,
  .add 110013 110012 110007,
  .add 110014 110013 110007,
  .add 110015 110014 110007,
  .add 110016 110015 110007,
  .literal 110032 4,.literal 110033 12,.literal 110034 3,
  .mul 110035 110032 110005,
  .mul 110036 110033 110000,
  .add 110037 110035 110036,
  .add 110038 110037 110034,
  .add 110030 110900 110038,
  .add 110031 110030 110000]

def headerAssignments : List Assignment :=
  [.literal 110910 0,.literal 110911 1,.literal 110912 2,.literal 110913 10000]++
    saveAssignments++layoutAssignments

def copySetup (sourceSlot outputSlot countSlot : ℕ) : List Assignment :=
  [.add 0 countSlot 110910,.add 15 sourceSlot 110910,.add 16 outputSlot 110910]

def transposeSetup (sourceSlot outputSlot : ℕ) : List Assignment :=
  [.add 3200 110000 110910,.add 3201 110000 110910,
    .add 3202 sourceSlot 110910,.add 3203 outputSlot 110910]

def selectorSetup : List Assignment :=
  [.add 0 110000 110910,.add 12 110000 110910,
    .add 24 110020 110910,.add 25 110021 110910,.add 26 110022 110910]

def packSetup (sourceSlot outputSlot : ℕ) : List Assignment :=
  [.add 110300 110000 110910,.add 110301 sourceSlot 110910,.add 110302 outputSlot 110910]

def productSetup (matrixSlot vectorSlot outputSlot : ℕ) : List Assignment :=
  [.add 47000 110000 110910,.literal 47001 1,
    .add 47002 matrixSlot 110910,.add 47003 vectorSlot 110910,.add 47004 outputSlot 110910]

def mapSetup (sourceSlot : ℕ) : List Assignment :=
  [.add 110200 110000 110910,.add 110201 sourceSlot 110910,.add 110202 sourceSlot 110910]

def sigmaProgram : Program := [.literal 191 1 1,.halt]

def restoreAssignments : List Assignment :=
  protectedIndices.zipIdx.map (fun entry=>.add entry.1 (110940+entry.2) 110910)++
    [.add 31 110016 110910]

def sources : List Program := [
  program headerAssignments,
  program (copySetup 110002 110026 110006),copyWordsProgram,
  program (transposeSetup 110001 110027),NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program (copySetup 110003 110028 110000),copyWordsProgram,
  program selectorSetup,NLAIndividualPhysicalSigns.translatedProgram,
  program (transposeSetup 110002 110025),NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program (packSetup 110030 110010),NLAIndividualRealComplexPack.packProgram,
  program (packSetup 110031 110011),NLAIndividualRealComplexPack.packProgram,
  NLAIndividualCoordinateThreshold.thresholdProgram,sigmaProgram,
  program (productSetup 110002 110010 110012),NLAOrdinaryRectangularProductProgram.matrixProgram,
  program (productSetup 110027 110011 110013),NLAOrdinaryRectangularProductProgram.matrixProgram,
  program (mapSetup 110012),NLAIndividualCoordinateMap.mapProgram,
  program (mapSetup 110013),NLAIndividualCoordinateMap.mapProgram,
  program (productSetup 110001 110012 110014),NLAOrdinaryRectangularProductProgram.matrixProgram,
  program (productSetup 110025 110013 110015),NLAOrdinaryRectangularProductProgram.matrixProgram,
  program restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def individualProgram : Program := chainCode sources 0 size++[.halt]

def fixedClock (n : ℕ) : ℕ :=
  163+(20*n^2+18)+2*(17*n+5)+2*(8*n+6)+4*(19+n*(18*n+32))

theorem assignment_lengths : headerAssignments.length=58 ∧ restoreAssignments.length=23 ∧
    selectorSetup.length=5 ∧ sources.length=30 := by decide

theorem compiled_length : (chainCode sources 0 size).length=size := chainCode_length sources 0 size

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute individualProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program headerAssignments::_)≠[];exact List.cons_ne_nil _ _) initial final ticks hp h

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted individualProgram s := by
  change (chainCode sources 0 size++[.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using instruction_at_prefix (chainCode sources 0 size) [] .halt

theorem sigma_correct (s : MachineState) (hp : s.pc=0) :
    execute sigmaProgram 1 s=some {s with pc:=1,registers:=Function.update s.registers 191 1} ∧
      Halted sigmaProgram {s with pc:=1,registers:=Function.update s.registers 191 1} := by
  simp [execute,step,sigmaProgram,hp,Halted]

theorem allocation_bound (n : ℕ) :
    NLAIndividualPhysicalSigns.arenaLength n+2*(n*n)+12*n ≤ 10020*(n+1)^2 := by
  have h:=(NLAIndividualPhysicalSigns.arena_layout n).2.2.2.2
  nlinarith only [h,Nat.zero_le n,Nat.zero_le (n*n)]

theorem quadratic_clock (n copyY copyWeights transposeX transposeY signs : ℕ)
    (hCY : copyY ≤ 12*n^2+6) (hCW : copyWeights ≤ 6*n+6)
    (hTX : transposeX ≤ n*(11*n+21)+16) (hTY : transposeY ≤ n*(11*n+21)+16)
    (hSigns : signs ≤ 1700*n^2) :
    fixedClock n+copyY+copyWeights+transposeX+transposeY+2*signs ≤ 20000*(n+1)^2 := by
  unfold fixedClock
  nlinarith only [hCY,hCW,hTX,hTY,hSigns,Nat.zero_le n,Nat.zero_le (n*n)]

end NLAIndividualAllocatedDirectionsProgram
end
