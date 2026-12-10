module

public import SpectralRegularisation.Implementation.FastL1TreeOperationCallerWork
public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! One fixed178-instruction two-counter sweep. The entire equal-key
group is inserted before each query. A successful query decodes its
original label once, then updates exactly that output word. The only
tree/decoder code is the already checked fixed subprogram, relocated
with every return instruction charged by subsequent caller proofs. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114710 0,.literal 114711 1,.literal 114712 2,.literal 114713 3,
  .literal 114703 0,.literal 114704 0,.add 114705 114701 114710,.add 114706 114701 114710]

def firstRoute : Program := [
  .indexBranchLT 114703 114700 10 177,.read 18 114705 11,
  .indexAdd 114708 114705 114712 12,.read 2 114708 13,.sub 19 2 18 14,
  .indexBranchLT 114704 114700 15 84,.read 0 114706 16,.branchLT 18 0 84 17,
  .indexAdd 114708 114706 114711 18,.read 7 114708 19,
  .indexAdd 114708 114708 114711 20,.read 2 114708 21,
  .sub 6 2 0 22,.sub 14 23 2 23]

def sweepHeader : Program:=code setupAssignments 0++[.literal 23 0 9]++firstRoute
def insertCode : Program:=NLAFastL1TreeInsertProgram.insertProgram.map
  (relocateInstruction 23 (.indexAdd 114704 114704 114711 83))
def insertReturn : Program:=[.indexAdd 114706 114706 114713 14]
def queryLoad : Program:=[
  .indexAdd 114708 114705 114711 85,.read 7 114708 86,
  .indexAdd 114708 114708 114711 87,.read 2 114708 88,.sub 14 23 2 89]
def prefixCode : Program:=NLAFastL1TreePrefixProgram.prefixProgram.map
  (relocateInstruction 89 (.branchLT 23 12 151 175))
def decodeHeader : Program:=[.sub 13 13 19 152,.copy 0 7 153]
def decoderCode : Program:=NLANaturalDecoder.decoderProgram.map
  (relocateInstruction 153 (.indexAdd 114707 114702 1 172))
def finishCode : Program:=[
  .read 0 114707 173,.branchLT 13 0 174 175,.write 114707 13 175,
  .indexAdd 114703 114703 114711 176,.indexAdd 114705 114705 114713 9,.halt]

def sweepProgram : Program:=sweepHeader++insertCode++insertReturn++queryLoad++prefixCode++decodeHeader++decoderCode++finishCode

def setupState (s : MachineState) : MachineState :=
  let a:=run setupAssignments s
  {a with pc:=9,registers:=Function.update a.registers 23 0}

theorem header_length : sweepHeader.length=23:=by simp [sweepHeader,code_length,setupAssignments,firstRoute]
theorem insertCode_length : insertCode.length=60:=by simp [insertCode,NLAFastL1TreeInsertProgram.program_length]
theorem insertReturn_length : insertReturn.length=1:=rfl
theorem queryLoad_length : queryLoad.length=5:=rfl
theorem prefixCode_length : prefixCode.length=62:=by simp [prefixCode,NLAFastL1TreePrefixProgram.program_length]
theorem decodeHeader_length : decodeHeader.length=2:=rfl
theorem decoderCode_length : decoderCode.length=19:=by simp [decoderCode,NLANaturalDecoder.decoderProgram_length]
theorem finishCode_length : finishCode.length=6:=rfl
theorem program_length : sweepProgram.length=178:=by
  simp [sweepProgram,header_length,insertCode_length,insertReturn_length,queryLoad_length,prefixCode_length,
    decodeHeader_length,decoderCode_length,finishCode_length]

theorem insert_embed : sweepProgram=embedProgram sweepHeader NLAFastL1TreeInsertProgram.insertProgram
    (insertReturn++queryLoad++prefixCode++decodeHeader++decoderCode++finishCode)
    (.indexAdd 114704 114704 114711 83) := by
  simp [sweepProgram,insertCode,embedProgram,header_length,List.append_assoc]

theorem prefix_embed : sweepProgram=embedProgram (sweepHeader++insertCode++insertReturn++queryLoad)
    NLAFastL1TreePrefixProgram.prefixProgram (decodeHeader++decoderCode++finishCode) (.branchLT 23 12 151 175) := by
  simp [sweepProgram,prefixCode,embedProgram,header_length,insertCode_length,insertReturn_length,
    queryLoad_length,List.append_assoc]

theorem decoder_embed : sweepProgram=embedProgram
    (sweepHeader++insertCode++insertReturn++queryLoad++prefixCode++decodeHeader)
    NLANaturalDecoder.decoderProgram finishCode (.indexAdd 114707 114702 1 172) := by
  simp [sweepProgram,decoderCode,embedProgram,header_length,insertCode_length,insertReturn_length,
    queryLoad_length,prefixCode_length,decodeHeader_length,List.append_assoc]

theorem setup_execute (s : MachineState) (hp : s.pc=0) : execute sweepProgram 9 s=some (setupState s) := by
  have h:=code_execute setupAssignments [] ([.literal 23 0 9]++firstRoute++insertCode++insertReturn++queryLoad++
    prefixCode++decodeHeader++decoderCode++finishCode) s hp
  have hSetup : execute sweepProgram 8 s=some (run setupAssignments s):=by
    simpa only [sweepProgram,sweepHeader,setupAssignments,List.length_cons,List.length_nil,
      List.nil_append,List.append_assoc] using h
  have hpc : (run setupAssignments s).pc=8:=by simp [run_pc,setupAssignments,hp]
  have hFetch : sweepProgram[(run setupAssignments s).pc]?=some (.literal 23 0 9):=by rw [hpc];rfl
  rw [show 9=8+1 by omega,execute_add,hSetup,Option.bind_some]
  simp [execute,step,hFetch,setupState]

theorem halted (s : MachineState) (hp : s.pc=177) : Halted sweepProgram s:=by
  let before:=sweepHeader++insertCode++insertReturn++queryLoad++prefixCode++decodeHeader++decoderCode++finishCode.take 5
  have hBefore : before.length=177:=by
    simp [before,header_length,insertCode_length,insertReturn_length,queryLoad_length,prefixCode_length,
      decodeHeader_length,decoderCode_length,finishCode]
  have hProgram : sweepProgram=before++[.halt]:=by
    simp [before,sweepProgram,finishCode,List.append_assoc]
  unfold Halted
  rw [hProgram,hp,←hBefore]
  simpa only [List.append_nil] using instruction_at_prefix before [] .halt

end NLAFastL1SweepProgram
end
