module

public import SpectralRegularisation.Implementation.RootSeedStagesWork
public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularProductCallerWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLARootSeedStages

/-- ABI n0,H15,K16,W17,X18,Y19. Genuine layout H,K,W,X,Y in that order.
W stores powers as rows; one final DOWNtranspose produces the column basis K.
The rectangular product always writes high Y, followed by genuine DOWNcopy to X. -/
def captureProgram : Program := [
  .indexLiteral 60009 0 1,.indexLiteral 60007 1 2,.indexLiteral 60008 2 3,
  .indexAdd 60000 0 60009 4,
  .indexAdd 60001 15 60009 5,
  .indexAdd 60002 16 60009 6,
  .indexAdd 60003 17 60009 7,
  .indexAdd 60004 18 60009 8,
  .indexAdd 60005 19 60009 9,
  .indexLiteral 60006 0 10,.halt]

def fillSetupProgram : Program := [
  .literal 8 0 1,.literal 9 0 2,
  .indexAdd 0 60000 60009 3,.indexAdd 16 60004 60009 4,.halt]

def firstOneProgram : Program := [.literal 0 1 1,.write 60004 0 2,.halt]

def headerSources : List Program := [captureProgram,fillSetupProgram,NLAComplexConstantFill.fillProgram,firstOneProgram]

def headerProgram : Program := stagesProgram headerSources

def rowSetupProgram : Program := [
  .indexMul 60010 60000 60006 1,
  .indexMul 60010 60008 60010 2,
  .indexAdd 60010 60003 60010 3,
  .indexAdd 0 60000 60009 4,
  .indexAdd 15 60004 60009 5,
  .indexAdd 16 60010 60009 6,.halt]

def productSetupProgram : Program := [
  .indexAdd 47000 60000 60009 1,
  .indexAdd 47001 60007 60009 2,
  .indexAdd 47002 60001 60009 3,
  .indexAdd 47003 60004 60009 4,
  .indexAdd 47004 60005 60009 5,.halt]

def downSetupProgram : Program := [
  .indexAdd 0 60000 60009 1,
  .indexAdd 15 60005 60009 2,
  .indexAdd 16 60004 60009 3,.halt]

def advanceProgram : Program := [.indexAdd 60006 60006 60007 1,.halt]

def bodySources : List Program := [
  rowSetupProgram,NLAComplexArrayCopy.copyProgram,
  productSetupProgram,NLAOrdinaryRectangularProductProgram.matrixProgram,
  downSetupProgram,NLAComplexArrayCopy.copyProgram,advanceProgram]

def bodyProgram : Program := stagesProgram bodySources

def loopHaltPc : ℕ := 1+bodyProgram.length

def loopBefore : Program := [.indexBranchLT 60006 60000 1 loopHaltPc]

def loopProgram : Program := embedProgram loopBefore bodyProgram [.halt] (.copy 0 0 0)

def transposeSetupProgram : Program := [
  .indexAdd 3200 60000 60009 1,
  .indexAdd 3201 60000 60009 2,
  .indexAdd 3202 60003 60009 3,
  .indexAdd 3203 60002 60009 4,.halt]

def restoreProgram : Program := [
  .indexAdd 0 60000 60009 1,
  .indexAdd 15 60001 60009 2,
  .indexAdd 16 60002 60009 3,
  .indexAdd 17 60003 60009 4,
  .indexAdd 18 60004 60009 5,
  .indexAdd 19 60005 60009 6,.halt]

def tailSources : List Program := [transposeSetupProgram,NLAOrdinaryRectangularTransposeProgram.transposeProgram,restoreProgram]

def tailProgram : Program := stagesProgram tailSources

def krylovSources : List Program := [headerProgram,loopProgram,tailProgram]

def krylovProgram : Program := stagesProgram krylovSources

end NLARootSeedKrylovMachine
end
