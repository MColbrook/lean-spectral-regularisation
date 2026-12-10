module

public import SpectralRegularisation.Implementation.DiscriminantPhaseProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

structure Layout where
  kernel : Program
  size : ℕ
  length_eq : kernel.length=size

def cachePrefix : Program := [.copy 70 20 1,.copy 71 21 2,.copy 72 43 3]

def gStop (layout : Layout) : Instruction := .indexLiteral 40510 0 (3+layout.size)

def gBlock (layout : Layout) : Program :=
  layout.kernel.map
    (relocateInstruction 3 (gStop layout))

def setupAssignments : List Assignment := [
  .add 40300 0 40510,.add 40301 16 40510,.add 40302 17 40510]

def setupStop (layout : Layout) : Instruction := .copy 20 70 (3+layout.size+4)

def setupBlock (layout : Layout) : Program :=
  (program setupAssignments).map (relocateInstruction (3+layout.size) (setupStop layout))

def restoreTail (layout : Layout) : Program := [
  .copy 21 71 (3+layout.size+5),.copy 43 72 (layout.size+9)]

def beforePhase (layout : Layout) : Program :=
  cachePrefix++gBlock layout++setupBlock layout++restoreTail layout

def phaseTail (layout : Layout) (k : ℕ) : Program :=
  (NLAFastComputedPhaseProgram.computedProgram k).map (relocateInstruction (layout.size+9) .halt)

def layoutProgram (layout : Layout) (k : ℕ) : Program :=
  embedProgram (beforePhase layout) (NLAFastComputedPhaseProgram.computedProgram k) [] .halt

theorem cachePrefix_length : cachePrefix.length=3 := rfl

theorem gBlock_length (layout : Layout) : (gBlock layout).length=layout.size := by
  simp only [gBlock,List.length_map]
  exact layout.length_eq

theorem setupBlock_length (layout : Layout) : (setupBlock layout).length=4 := by
  simp only [setupBlock,List.length_map,NLANaturalIndexCode.program_length]
  rfl

theorem restoreTail_length (layout : Layout) : (restoreTail layout).length=2 := rfl

theorem beforePhase_length (layout : Layout) : (beforePhase layout).length=layout.size+9 := by
  simp only [beforePhase,List.length_append,cachePrefix_length,gBlock_length,setupBlock_length,restoreTail_length]
  omega

theorem program_length (layout : Layout) (k : ℕ) :
    (layoutProgram layout k).length=layout.size+
      (NLAFastComputedPhaseProgram.computedProgram k).length+9 := by
  simp only [layoutProgram,embedProgram,List.length_append,List.length_map,List.length_nil,beforePhase_length]
  omega

theorem as_phase_embed (layout : Layout) (k : ℕ) : layoutProgram layout k=
    embedProgram (beforePhase layout) (NLAFastComputedPhaseProgram.computedProgram k) [] .halt := rfl

theorem as_g_embed (layout : Layout) (k : ℕ) : layoutProgram layout k=
    embedProgram cachePrefix layout.kernel
      (setupBlock layout++restoreTail layout++phaseTail layout k) (gStop layout) := by
  simp only [layoutProgram,embedProgram,beforePhase_length,List.append_nil]
  simp only [beforePhase,phaseTail,gBlock,cachePrefix_length,List.append_assoc,List.nil_append,Nat.zero_add]

theorem as_setup_embed (layout : Layout) (k : ℕ) : layoutProgram layout k=
    embedProgram (cachePrefix++gBlock layout) (program setupAssignments)
      (restoreTail layout++phaseTail layout k) (setupStop layout) := by
  simp only [layoutProgram,embedProgram,beforePhase_length,List.append_nil]
  simp only [beforePhase,phaseTail,setupBlock,List.length_append,cachePrefix_length,gBlock_length,List.append_assoc]

def actualLayout (backend : UniformBackend) : Layout :=
  ⟨NLABrentKungDiscriminantProgram.discriminantProgram backend 7,NLADiscriminantPhaseProgram.gLength backend,rfl⟩

theorem actual_program_eq (backend : UniformBackend) (k : ℕ) :
    NLADiscriminantPhaseProgram.discriminantPhaseProgram backend k=layoutProgram (actualLayout backend) k := rfl

theorem actual_before_eq (backend : UniformBackend) :
    NLADiscriminantPhaseProgram.beforePhase backend=beforePhase (actualLayout backend) := rfl

end NLADiscriminantPhaseLayout
