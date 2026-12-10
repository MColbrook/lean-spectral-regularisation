module

public import SpectralRegularisation.Implementation.DiscriminantPhaseLayoutWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPadProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLADiscriminantPhaseLayout

def prepareAssignments : List Assignment := [
  .literal 34581 1,.add 34582 40500 40500,.add 34583 34582 34581,
  .add 34584 0 34580,.add 34585 16 34580,.add 34586 17 34580,
  .add 0 34583 34580,.add 16 34585 34580,.add 17 34586 34580]

def finishAssignments : List Assignment := [
  .literal 34587 2,.mul 34588 34583 34587,.add 17 34586 34588,.add 0 34583 34580]

def kernelStop (layout : Layout) : Instruction := .indexLiteral 34580 0 layout.size

def kernelPrefix (layout : Layout) : Program := layout.kernel.map (relocateInstruction 0 (kernelStop layout))

def chooseStop (layout : Layout) : Instruction :=
  .indexBranchLT 34584 34583 (layout.size+10) (layout.size+11)

def preparation (layout : Layout) : Program :=
  (program prepareAssignments).map (relocateInstruction layout.size (chooseStop layout))

def chooseCount (layout : Layout) : Program := [
  .indexAdd 1 34584 34580 (layout.size+12),.indexAdd 1 34583 34580 (layout.size+12)]

def beforePadding (layout : Layout) : Program := kernelPrefix layout++preparation layout++chooseCount layout

def paddingStop (layout : Layout) : Instruction := .indexAdd 16 34586 34580 (layout.size+53)

def padding (layout : Layout) : Program :=
  NLAPolynomialPadCopy.padCopyProgram.map (relocateInstruction (layout.size+12) (paddingStop layout))

def beforeFinish (layout : Layout) : Program := beforePadding layout++padding layout

def finishBlock (layout : Layout) : Program :=
  (program finishAssignments).map (relocateInstruction (layout.size+53) .halt)

def paddedKernel (layout : Layout) : Program := beforeFinish layout++finishBlock layout

theorem kernelPrefix_length (layout : Layout) : (kernelPrefix layout).length=layout.size := by
  simp only [kernelPrefix,List.length_map];exact layout.length_eq

theorem preparation_length (layout : Layout) : (preparation layout).length=10 := by
  simp only [preparation,List.length_map,NLANaturalIndexCode.program_length];rfl

theorem beforePadding_length (layout : Layout) : (beforePadding layout).length=layout.size+12 := by
  simp [beforePadding,kernelPrefix_length,preparation_length,chooseCount] <;> omega

theorem beforeFinish_length (layout : Layout) : (beforeFinish layout).length=layout.size+53 := by
  simp only [beforeFinish,List.length_append,beforePadding_length,padding,List.length_map,
    NLAPolynomialPadCopy.padCopyProgram_length] <;> omega

theorem paddedKernel_length (layout : Layout) : (paddedKernel layout).length=layout.size+58 := by
  simp only [paddedKernel,List.length_append,beforeFinish_length,finishBlock,List.length_map,NLANaturalIndexCode.program_length]
  rfl

theorem as_kernel_embed (layout : Layout) : paddedKernel layout=
    embedProgram [] layout.kernel (preparation layout++chooseCount layout++padding layout++finishBlock layout) (kernelStop layout) := by
  simp [paddedKernel,beforeFinish,beforePadding,kernelPrefix,embedProgram,List.append_assoc]

theorem as_prepare_embed (layout : Layout) : paddedKernel layout=
    embedProgram (kernelPrefix layout) (program prepareAssignments)
      (chooseCount layout++padding layout++finishBlock layout) (chooseStop layout) := by
  simp only [paddedKernel,beforeFinish,beforePadding,embedProgram,kernelPrefix_length,preparation,List.append_assoc]

theorem as_padding_embed (layout : Layout) : paddedKernel layout=
    embedProgram (beforePadding layout) NLAPolynomialPadCopy.padCopyProgram (finishBlock layout) (paddingStop layout) := by
  simp only [paddedKernel,beforeFinish,embedProgram,beforePadding_length,padding]

theorem as_finish_embed (layout : Layout) : paddedKernel layout=
    embedProgram (beforeFinish layout) (program finishAssignments) [] .halt := by
  simp only [paddedKernel,embedProgram,beforeFinish_length,finishBlock,List.append_nil]

end NLADiscriminantPadProgram
