module

public import SpectralRegularisation.Implementation.FastL1SweepProgramWork

@[expose] public section

/-! Charged guards, returns and counter advances in the fixed sweep.
Decoder and tree return instructions are fetched by their checked
callers and executed here, so no boundary instruction is omitted. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepRoute
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1SweepProgram
attribute [local simp] header_length insertCode_length insertReturn_length queryLoad_length prefixCode_length
  decodeHeader_length decoderCode_length finishCode_length

def afterInsert (s : MachineState) : MachineState :=
  {s with
    pc:=14
    indices:=Function.update (Function.update s.indices 114704 (s.indices 114704+1)) 114706 (s.indices 114706+3)}

def afterQuery (s : MachineState) : MachineState :=
  {s with
    pc:=9
    indices:=Function.update (Function.update s.indices 114703 (s.indices 114703+1)) 114705 (s.indices 114705+3)}

def decodeReady (s : MachineState) : MachineState :=
  {s with
    pc:=153
    registers:=Function.update (Function.update s.registers 13 (s.registers 13-s.registers 19)) 0 (s.registers 7)}

def gapReady (s : MachineState) : MachineState :=
  {s with pc:=172,indices:=Function.update s.indices 114707 (s.indices 114702+s.indices 1)}

theorem outer_guard (s : MachineState) (hp : s.pc=9) :
    execute sweepProgram 1 s=some {s with pc:=if s.indices 114703<s.indices 114700 then 10 else 177} := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,sweepHeader,code,setupAssignments,firstRoute,instruction,hp]

theorem inner_guard (s : MachineState) (hp : s.pc=14) :
    execute sweepProgram 1 s=some {s with pc:=if s.indices 114704<s.indices 114700 then 15 else 84} := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,sweepHeader,code,setupAssignments,firstRoute,instruction,hp]

theorem key_guard (s : MachineState) (hp : s.pc=16) :
    execute sweepProgram 1 s=some {s with pc:=if s.registers 18<s.registers 0 then 84 else 17} := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,sweepHeader,code,setupAssignments,firstRoute,instruction,hp]

theorem insert_return (s : MachineState)
    (hFetch : sweepProgram[s.pc]?=some (.indexAdd 114704 114704 114711 83))
    (hOne : s.indices 114711=1) (hThree : s.indices 114713=3) :
    execute sweepProgram 2 s=some (afterInsert s) := by
  have hFirst : execute sweepProgram 1 s=some {s with
        pc:=83
        indices:=Function.update s.indices 114704 (s.indices 114704+1)}:=by simp [execute,step,hFetch,hOne]
  rw [show 2=1+1 by omega,execute_add,hFirst,Option.bind_some]
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,insertReturn,hThree,afterInsert]

theorem prefix_return (s : MachineState)
    (hFetch : sweepProgram[s.pc]?=some (.branchLT 23 12 151 175)) :
    execute sweepProgram 1 s=some {s with pc:=if s.registers 23<s.registers 12 then 151 else 175} := by
  simp [execute,step,hFetch]

theorem decode_prepare (s : MachineState) (hp : s.pc=151) :
    execute sweepProgram 2 s=some (decodeReady s) := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,decodeHeader,hp,decodeReady]

theorem decoder_return (s : MachineState)
    (hFetch : sweepProgram[s.pc]?=some (.indexAdd 114707 114702 1 172)) :
    execute sweepProgram 1 s=some (gapReady s) := by simp [execute,step,hFetch,gapReady]

theorem query_advance (s : MachineState) (hp : s.pc=175)
    (hOne : s.indices 114711=1) (hThree : s.indices 114713=3) :
    execute sweepProgram 2 s=some (afterQuery s) := by
  simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,finishCode,hp,hOne,hThree,afterQuery]

end NLAFastL1SweepRoute
end
