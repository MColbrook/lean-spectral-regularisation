module

public import SpectralRegularisation.Implementation.StructuredInverseDFSProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSControlStructure
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAStructuredInverseDFSProgram

theorem controller_split {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 9) :
    controller scheme=beforeBlocks scheme b++block scheme b++afterBlocks scheme b := by
  have hB : b < (List.range 9).length := by simpa using hb
  have hRange := List.take_append_drop (b+1) (List.range 9)
  rw [←List.take_append_getElem hB] at hRange
  simp only [List.getElem_range] at hRange
  have hMap := congrArg (fun code => code.flatMap (block scheme)) hRange
  simpa [controller,beforeBlocks,afterBlocks,List.flatMap_append] using hMap.symm

theorem beforeBlocks_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 9) :
    (beforeBlocks scheme b).length=address scheme b := by
  interval_cases b <;> simp [beforeBlocks,address,List.length_flatMap,List.range_succ,block_length,blockLengths]

theorem controller_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b offset : ℕ)
    (hb : b < 9) (hOffset : offset < (block scheme b).length) :
    (controller scheme)[address scheme b+offset]?=(block scheme b)[offset]? := by
  rw [controller_split scheme b hb,List.append_assoc,←beforeBlocks_length scheme b hb]
  rw [List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hOffset]

/-- This call rule compiles an already proved actual finite source trace into
its literal fixed block in the ONE controller; no variable jump is introduced. -/
theorem controller_chain_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (b nextPC : ℕ) (code : List Program) (hb : b < 9) (hNonempty : code≠[])
    (hBlock : block scheme b=chainCode code (address scheme b) nextPC)
    (s final : MachineState) (ticks : ℕ) (hpc : s.pc=address scheme b)
    (hTrace : ChainExecution code s ticks final) :
    execute (controller scheme) ticks s=some {final with pc:=nextPC} := by
  have he := chainExecution_compile hTrace (beforeBlocks scheme b) (afterBlocks scheme b) nextPC
  rw [beforeBlocks_length scheme b hb,←hBlock,←controller_split scheme b hb] at he
  simp only [if_neg hNonempty] at he
  have hStart : {s with pc:=address scheme b}=s := by rw [←hpc]
  rw [hStart] at he
  exact he

end NLAStructuredInverseDFSControlStructure
