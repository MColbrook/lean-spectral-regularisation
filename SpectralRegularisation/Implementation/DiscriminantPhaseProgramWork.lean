module

public import SpectralRegularisation.Implementation.FastComputedPhaseRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungDiscriminantUniformWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

def gLength (backend : UniformBackend) : ℕ :=
  (NLABrentKungDiscriminantProgram.discriminantProgram backend 7).length

def cachePrefix : Program := [.copy 70 20 1,.copy 71 21 2,.copy 72 43 3]

def gStop (backend : UniformBackend) : Instruction := .indexLiteral 40510 0 (3+gLength backend)

def gBlock (backend : UniformBackend) : Program :=
  (NLABrentKungDiscriminantProgram.discriminantProgram backend 7).map
    (relocateInstruction 3 (gStop backend))

def setupAssignments : List Assignment := [
  .add 40300 0 40510,.add 40301 16 40510,.add 40302 17 40510]

def setupStop (backend : UniformBackend) : Instruction := .copy 20 70 (3+gLength backend+4)

def setupBlock (backend : UniformBackend) : Program :=
  (program setupAssignments).map (relocateInstruction (3+gLength backend) (setupStop backend))

def restoreTail (backend : UniformBackend) : Program := [
  .copy 21 71 (3+gLength backend+5),.copy 43 72 (gLength backend+9)]

def beforePhase (backend : UniformBackend) : Program :=
  cachePrefix++gBlock backend++setupBlock backend++restoreTail backend

def phaseTail (backend : UniformBackend) (k : ℕ) : Program :=
  (NLAFastComputedPhaseProgram.computedProgram k).map (relocateInstruction (gLength backend+9) .halt)

def discriminantPhaseProgram (backend : UniformBackend) (k : ℕ) : Program :=
  embedProgram (beforePhase backend) (NLAFastComputedPhaseProgram.computedProgram k) [] .halt

theorem cachePrefix_length : cachePrefix.length=3 := rfl

theorem gBlock_length (backend : UniformBackend) : (gBlock backend).length=gLength backend := by
  simp only [gBlock,List.length_map]
  rfl

theorem setupBlock_length (backend : UniformBackend) : (setupBlock backend).length=4 := by
  simp only [setupBlock,List.length_map,NLANaturalIndexCode.program_length]
  rfl

theorem restoreTail_length (backend : UniformBackend) : (restoreTail backend).length=2 := rfl

theorem beforePhase_length (backend : UniformBackend) : (beforePhase backend).length=gLength backend+9 := by
  simp only [beforePhase,List.length_append,cachePrefix_length,gBlock_length,setupBlock_length,restoreTail_length]
  omega

theorem program_length (backend : UniformBackend) (k : ℕ) :
    (discriminantPhaseProgram backend k).length=gLength backend+
      (NLAFastComputedPhaseProgram.computedProgram k).length+9 := by
  simp only [discriminantPhaseProgram,embedProgram,List.length_append,List.length_map,List.length_nil,beforePhase_length]
  omega

theorem as_phase_embed (backend : UniformBackend) (k : ℕ) : discriminantPhaseProgram backend k=
    embedProgram (beforePhase backend) (NLAFastComputedPhaseProgram.computedProgram k) [] .halt := rfl

theorem as_g_embed (backend : UniformBackend) (k : ℕ) : discriminantPhaseProgram backend k=
    embedProgram cachePrefix (NLABrentKungDiscriminantProgram.discriminantProgram backend 7)
      (setupBlock backend++restoreTail backend++phaseTail backend k) (gStop backend) := by
  simp only [discriminantPhaseProgram,embedProgram,beforePhase_length,List.append_nil]
  simp only [beforePhase,phaseTail,gBlock,cachePrefix_length,List.append_assoc,List.nil_append,Nat.zero_add]

theorem as_setup_embed (backend : UniformBackend) (k : ℕ) : discriminantPhaseProgram backend k=
    embedProgram (cachePrefix++gBlock backend) (program setupAssignments)
      (restoreTail backend++phaseTail backend k) (setupStop backend) := by
  simp only [discriminantPhaseProgram,embedProgram,beforePhase_length,List.append_nil]
  simp only [beforePhase,phaseTail,setupBlock,List.length_append,cachePrefix_length,gBlock_length,List.append_assoc]

end NLADiscriminantPhaseProgram
