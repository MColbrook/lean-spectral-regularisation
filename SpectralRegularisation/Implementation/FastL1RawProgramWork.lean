module

public import SpectralRegularisation.Implementation.FastL1TreePowerWork
public import SpectralRegularisation.Implementation.FastL1SeedMachineWork
public import SpectralRegularisation.Implementation.FastL1PhaseProgramWork

@[expose] public section

/-! Fixed2119-instruction raw estimator. It computes the tree power,
initializes attained distances, executes all four physical reflections,
restores every exposed low Nat register and advances the linear arena.
All call returns and all layout/cache instructions are ordinary code. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114914 0,.literal 114915 1,.literal 114916 2,.literal 114917 3,
  .literal 114918 4,.literal 114919 7,.literal 114920 128,
  .add 114900 0 114914,.add 114901 1 114914,.add 114902 2 114914,
  .add 114903 3 114914,.add 114904 4 114914,
  .add 114379 0 114914,.add 114850 31 114914,.add 114300 31 114914,
  .add 114851 114850 114379,.mul 114921 114379 114918,.add 114852 114850 114921,
  .mul 114921 114379 114919,.add 114853 114850 114921,.add 114380 114379 114914]
def returnAssignments : List Assignment := [
  .add 0 114900 114914,.add 1 114901 114914,.add 2 114902 114914,
  .add 3 114903 114914,.add 4 114904 114914,
  .mul 114921 114379 114920,.add 31 114850 114921]

def rawHeader : Program:=code setupAssignments 0
def powerCode : Program:=NLAFastL1TreePower.powerProgram.map (relocateInstruction 21 (.copy 0 0 44))
def seedCode : Program:=NLAFastL1SeedMachine.seedProgram.map (relocateInstruction 44 (.copy 0 0 75))
def phaseFFCode : Program:=NLAFastL1PhaseProgram.phaseProgram false false |>.map (relocateInstruction 75 (.copy 0 0 584))
def phaseTFCode : Program:=NLAFastL1PhaseProgram.phaseProgram true false |>.map (relocateInstruction 584 (.copy 0 0 1093))
def phaseFTCode : Program:=NLAFastL1PhaseProgram.phaseProgram false true |>.map (relocateInstruction 1093 (.copy 0 0 1602))
def phaseTTCode : Program:=NLAFastL1PhaseProgram.phaseProgram true true |>.map (relocateInstruction 1602 (.copy 0 0 2111))
def finishCode : Program:=code returnAssignments 2111++[.halt]

def beforeSeed : Program:=rawHeader++powerCode
def beforeFF : Program:=beforeSeed++seedCode
def beforeTF : Program:=beforeFF++phaseFFCode
def beforeFT : Program:=beforeTF++phaseTFCode
def beforeTT : Program:=beforeFT++phaseFTCode
def rawProgram : Program:=beforeTT++phaseTTCode++finishCode

theorem header_length : rawHeader.length=21:=by simp [rawHeader,code_length,setupAssignments]
theorem power_length : powerCode.length=23:=by simp [powerCode,NLAFastL1TreePower.program_length]
theorem seed_length : seedCode.length=31:=by simp [seedCode,NLAFastL1SeedMachine.program_length]
theorem phaseFF_length : phaseFFCode.length=509:=by simp [phaseFFCode,NLAFastL1PhaseProgram.program_length]
theorem phaseTF_length : phaseTFCode.length=509:=by simp [phaseTFCode,NLAFastL1PhaseProgram.program_length]
theorem phaseFT_length : phaseFTCode.length=509:=by simp [phaseFTCode,NLAFastL1PhaseProgram.program_length]
theorem phaseTT_length : phaseTTCode.length=509:=by simp [phaseTTCode,NLAFastL1PhaseProgram.program_length]
theorem finish_length : finishCode.length=8:=by simp [finishCode,code_length,returnAssignments]
theorem beforeSeed_length : beforeSeed.length=44:=by simp [beforeSeed,header_length,power_length]
theorem beforeFF_length : beforeFF.length=75:=by simp [beforeFF,beforeSeed_length,seed_length]
theorem beforeTF_length : beforeTF.length=584:=by simp [beforeTF,beforeFF_length,phaseFF_length]
theorem beforeFT_length : beforeFT.length=1093:=by simp [beforeFT,beforeTF_length,phaseTF_length]
theorem beforeTT_length : beforeTT.length=1602:=by simp [beforeTT,beforeFT_length,phaseFT_length]
theorem program_length : rawProgram.length=2119:=by simp [rawProgram,beforeTT_length,phaseTT_length,finish_length]

def afterPower : Program:=seedCode++phaseFFCode++phaseTFCode++phaseFTCode++phaseTTCode++finishCode
def afterSeed : Program:=phaseFFCode++phaseTFCode++phaseFTCode++phaseTTCode++finishCode
def afterFF : Program:=phaseTFCode++phaseFTCode++phaseTTCode++finishCode
def afterTF : Program:=phaseFTCode++phaseTTCode++finishCode
def afterFT : Program:=phaseTTCode++finishCode

theorem power_embed : rawProgram=embedProgram rawHeader NLAFastL1TreePower.powerProgram afterPower (.copy 0 0 44):=by
  simp [rawProgram,beforeTT,beforeFT,beforeTF,beforeFF,beforeSeed,powerCode,afterPower,embedProgram,header_length,List.append_assoc]
theorem seed_embed : rawProgram=embedProgram beforeSeed NLAFastL1SeedMachine.seedProgram afterSeed (.copy 0 0 75):=by
  simp [rawProgram,beforeTT,beforeFT,beforeTF,beforeFF,seedCode,afterSeed,embedProgram,beforeSeed_length,List.append_assoc]
theorem phaseFF_embed : rawProgram=embedProgram beforeFF (NLAFastL1PhaseProgram.phaseProgram false false) afterFF (.copy 0 0 584):=by
  simp [rawProgram,beforeTT,beforeFT,beforeTF,phaseFFCode,afterFF,embedProgram,beforeFF_length,List.append_assoc]
theorem phaseTF_embed : rawProgram=embedProgram beforeTF (NLAFastL1PhaseProgram.phaseProgram true false) afterTF (.copy 0 0 1093):=by
  simp [rawProgram,beforeTT,beforeFT,phaseTFCode,afterTF,embedProgram,beforeTF_length,List.append_assoc]
theorem phaseFT_embed : rawProgram=embedProgram beforeFT (NLAFastL1PhaseProgram.phaseProgram false true) afterFT (.copy 0 0 1602):=by
  simp [rawProgram,beforeTT,phaseFTCode,afterFT,embedProgram,beforeFT_length,List.append_assoc]
theorem phaseTT_embed : rawProgram=embedProgram beforeTT (NLAFastL1PhaseProgram.phaseProgram true true) finishCode (.copy 0 0 2111):=by
  simp [rawProgram,phaseTTCode,embedProgram,beforeTT_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute rawProgram 21 s=some (run setupAssignments s):=by
  have h:=code_execute setupAssignments [] (powerCode++afterPower) s hp
  simpa only [rawProgram,beforeTT,beforeFT,beforeTF,beforeFF,beforeSeed,rawHeader,afterPower,
    setupAssignments,List.length_cons,List.length_nil,List.nil_append,List.append_assoc] using h

theorem return_execute (next : ℕ) (s : MachineState) (hFetch : rawProgram[s.pc]?=some (.copy 0 0 next)) :
    execute rawProgram 1 s=some {s with pc:=next}:=by simp [execute,step,hFetch]

theorem finish_execute (s : MachineState) (hp : s.pc=2111) :
    execute rawProgram 7 s=some (run returnAssignments s):=by
  let before:=beforeTT++phaseTTCode
  have hL : before.length=2111:=by simp [before,beforeTT_length,phaseTT_length]
  have hProgram : rawProgram=before++code returnAssignments before.length++[.halt]:=by
    simp [rawProgram,finishCode,before,hL,List.append_assoc]
  rw [hProgram]
  have h:=code_execute returnAssignments before [.halt] s (by simpa only [hL] using hp)
  simpa only [returnAssignments,List.length_cons,List.length_nil] using h

theorem halted (s : MachineState) (hp : s.pc=2118) : Halted rawProgram s:=by
  let before:=beforeTT++phaseTTCode++code returnAssignments 2111
  have hL : before.length=2118:=by simp [before,beforeTT_length,phaseTT_length,code_length,returnAssignments]
  have hProgram : rawProgram=before++[.halt]:=by simp [rawProgram,finishCode,before,List.append_assoc]
  unfold Halted
  rw [hProgram,hp,←hL]
  simpa only [List.append_nil] using instruction_at_prefix before [] .halt

end NLAFastL1RawProgram
end
