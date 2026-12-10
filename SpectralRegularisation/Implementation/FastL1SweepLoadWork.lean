module

public import SpectralRegularisation.Implementation.FastL1SweepProgramWork

@[expose] public section

/-! Actual point loads in the fixed sweep. The query threshold/score are
cached while complete equal-key groups are inserted. All source values
are ordinary three-word records; no rank decoding occurs here. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepLoad
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1SweepProgram

def queryReady (s : MachineState) : MachineState :=
  let p:=s.indices 114705
  let xKey:=s.memory p
  let y:=s.memory (p+2)
  let r:=Function.update (Function.update s.registers 18 xKey) 2 y
  {s with
    pc:=14
    indices:=Function.update s.indices 114708 (p+2)
    registers:=Function.update r 19 (y-xKey)}

def nextReady (s : MachineState) : MachineState:=
  {s with pc:=16,registers:=Function.update s.registers 0 (s.memory (s.indices 114706))}

def insertReady (s : MachineState) : MachineState :=
  let p:=s.indices 114706
  let originalLabel:=s.memory (p+1)
  let y:=s.memory (p+2)
  let r:=Function.update (Function.update s.registers 7 originalLabel) 2 y
  let r:=Function.update (Function.update r 6 (y-s.registers 0)) 14 (s.registers 23-y)
  {s with
    pc:=23
    indices:=Function.update (Function.update s.indices 114708 (p+1)) 114708 (p+2)
    registers:=r}

def queryPoint (s : MachineState) : MachineState :=
  let p:=s.indices 114705
  let y:=s.memory (p+2)
  let r:=Function.update (Function.update s.registers 7 (s.memory (p+1))) 2 y
  {s with
    pc:=89
    indices:=Function.update (Function.update s.indices 114708 (p+1)) 114708 (p+2)
    registers:=Function.update r 14 (s.registers 23-y)}

theorem prepare_query_execute (s : MachineState) (hp : s.pc=10) (hTwo : s.indices 114712=2) :
    execute sweepProgram 4 s=some (queryReady s) := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,header_length,insertCode_length,insertReturn_length,
    queryLoad_length,prefixCode_length,decodeHeader_length,decoderCode_length,finishCode_length,
    sweepHeader,code,setupAssignments,firstRoute,instruction,hp,hTwo,queryReady]

theorem next_read_execute (s : MachineState) (hp : s.pc=15) :
    execute sweepProgram 1 s=some (nextReady s) := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,header_length,insertCode_length,insertReturn_length,
    queryLoad_length,prefixCode_length,decodeHeader_length,decoderCode_length,finishCode_length,
    sweepHeader,code,setupAssignments,firstRoute,instruction,hp,nextReady]

theorem insert_load_execute (s : MachineState) (hp : s.pc=17) (hOne : s.indices 114711=1) :
    execute sweepProgram 6 s=some (insertReady s) := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,header_length,insertCode_length,insertReturn_length,
    queryLoad_length,prefixCode_length,decodeHeader_length,decoderCode_length,finishCode_length,
    sweepHeader,code,setupAssignments,firstRoute,instruction,hp,hOne,insertReady,Nat.add_assoc]

theorem query_load_execute (s : MachineState) (hp : s.pc=84) (hOne : s.indices 114711=1) :
    execute sweepProgram 5 s=some (queryPoint s) := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,header_length,insertCode_length,insertReturn_length,
    queryLoad_length,prefixCode_length,decodeHeader_length,decoderCode_length,finishCode_length,
    queryLoad,hp,hOne,queryPoint,Nat.add_assoc]

end NLAFastL1SweepLoad
end
