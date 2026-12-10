module

public import SpectralRegularisation.Implementation.RootOuterAllocationWork
public import SpectralRegularisation.Implementation.RootRecursiveFrameDataWork

@[expose] public section

/-! Actual charged handoff from an executed small/large split query to factor
recovery. The count/tag and complex centre/radius are copied from their actual
query slots. Fresh storage is computed by allocationProgram, not supplied as
an upper-memory oracle. Parent source33302 remains intact. The ordinary-input
query endpoint must be composed with this helper; factor recovery is separate.
Attribution: RootOuterAllocation and NaturalIndexCode/ChainExecution reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQueryRecoveryHandoff
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler

def captureAssignments : List Assignment := [
  .add 32000 33300 33310,.add 32009 1 33310,.add 32010 33301 33310,
  .add 32002 33302 33310,.add 32011 3 33310]

def circleProgram : Program := [.copy 6100 4600 1,.copy 6101 4601 2,.copy 6102 2 3,.halt]

def copiedCircle (s : MachineState) : MachineState :=
  {s with
    pc:=3
    registers:=Function.update (Function.update (Function.update s.registers 6100 (s.registers 4600)) 6101 (s.registers 4601)) 6102 (s.registers 2)}

def frontierAssignments : List Assignment := [.add 32003 33320 33310,.add 17 33320 33310]

def handoffSources (radix : ℕ) : List Program := [program captureAssignments,circleProgram,
  NLARootOuterAllocation.allocationProgram radix,program frontierAssignments]

def handoffProgram (radix : ℕ) : Program := chainCode (handoffSources radix) 0 37++[.halt]

theorem handoff_length (radix : ℕ) : (handoffProgram radix).length=38 := by
  simp [handoffProgram,handoffSources,chainCode_length,program_length,captureAssignments,
    circleProgram,frontierAssignments,NLARootOuterAllocation.allocation_length]

theorem handoff_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=37) :
    Halted (handoffProgram radix) s := by
  have hSize : (chainCode (handoffSources radix) 0 37).length=37 := by
    simp [chainCode_length,handoffSources,program_length,captureAssignments,circleProgram,
      frontierAssignments,NLARootOuterAllocation.allocation_length]
  have h:=instruction_at_prefix (chainCode (handoffSources radix) 0 37) [] .halt
  rw [hSize] at h
  simpa only [Halted,handoffProgram,hpc] using h

theorem circle_execute (s : MachineState) (hpc : s.pc=0) :
    execute circleProgram 3 s=some (copiedCircle s) ∧ Halted circleProgram (copiedCircle s) := by
  constructor
  · simp [execute,step,circleProgram,hpc,copiedCircle]
  · rfl

theorem circle_frame (s : MachineState) (i : ℕ) (hi : i∉[6100,6101,6102]) :
    (copiedCircle s).registers i=s.registers i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp [copiedCircle,Function.update_of_ne hi.1,Function.update_of_ne hi.2.1,Function.update_of_ne hi.2.2]

theorem assignment_frame (args : List Assignment)
    (hArgs : args=captureAssignments ∨ args=frontierAssignments) (s : MachineState)
    (i : ℕ) (hi : 200 ≤ i) (hOut : i < 32000 ∨ 32012 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [captureAssignments,frontierAssignments,destination] <;> omega

theorem capture_values (m b source arena top phase k tag : ℕ) (s : MachineState)
    (h : ParentCache m b source arena top phase s) (hK : s.indices 1=k) (hTag : s.indices 3=tag) :
    (run captureAssignments s).indices 32000=m ∧ (run captureAssignments s).indices 32009=k ∧
      (run captureAssignments s).indices 32010=b ∧ (run captureAssignments s).indices 32002=source ∧
      (run captureAssignments s).indices 32011=tag := by
  rcases h with ⟨hM,hB,hS,_,_,_,hZ⟩
  simp [captureAssignments,run,applyAssignment,value,destination,hM,hB,hS,hZ,hK,hTag]

theorem frontier_values (s : MachineState) (hZ : s.indices 33310=0) :
    (run frontierAssignments s).indices 32003=s.indices 33320 ∧
      (run frontierAssignments s).indices 17=s.indices 33320 := by
  simp [frontierAssignments,run,applyAssignment,value,destination,hZ]

theorem handoffProgram_correct (radix m b source parentArena queryArena B top phase k tag : ℕ)
    (centre : ℂ) (radius : ℝ) (initial : MachineState) (hpc : initial.pc=0)
    (hParent : ParentCache m b source parentArena top phase initial)
    (hM : initial.indices 30000=m) (hArena : initial.indices 30002=queryArena)
    (hB : initial.indices 30003=B) (hK : initial.indices 1=k) (hTag : initial.indices 3=tag)
    (hCentre : (⟨initial.registers 4600,initial.registers 4601⟩:ℂ)=centre)
    (hRadius : initial.registers 2=radius) :
    ∃ final,execute (handoffProgram radix) (3*Nat.clog 2 (B+9)+35) initial=some final ∧
      Halted (handoffProgram radix) final ∧ final.pc=37 ∧
      final.indices 32000=m ∧ final.indices 32009=k ∧ final.indices 32010=b ∧
      final.indices 32002=source ∧ final.indices 32011=tag ∧
      final.indices 32003=NLALargeAnnulusOuterHeadUpper.memoryEnd radix m B queryArena ∧
      final.indices 17=NLALargeAnnulusOuterHeadUpper.memoryEnd radix m B queryArena ∧
      queryArena ≤ final.indices 32003 ∧
      NLAReadOnlyRadiiSetup.workspaceEnd radix m B queryArena ≤ final.indices 32003 ∧
      (⟨final.registers 6100,final.registers 6101⟩:ℂ)=centre ∧ final.registers 6102=radius ∧
      ParentCache m b source parentArena top phase final ∧ final.memory=initial.memory ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,i∉[6100,6101,6102] → final.registers i=initial.registers i) := by
  let r1:=run captureAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct captureAssignments {initial with pc:=0} rfl
  obtain ⟨hCM,hCK,hCB,hCS,hCT⟩:=capture_values m b source parentArena top phase k tag
    {initial with pc:=0} hParent hK hTag
  let r2:=copiedCircle {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=circle_execute {r1 with pc:=0} rfl
  have hQM : r2.indices 30000=m :=
    (assignment_frame captureAssignments (Or.inl rfl) {initial with pc:=0} 30000 (by decide) (Or.inl (by decide))).trans hM
  have hQA : r2.indices 30002=queryArena :=
    (assignment_frame captureAssignments (Or.inl rfl) {initial with pc:=0} 30002 (by decide) (Or.inl (by decide))).trans hArena
  have hQB : r2.indices 30003=B :=
    (assignment_frame captureAssignments (Or.inl rfl) {initial with pc:=0} 30003 (by decide) (Or.inl (by decide))).trans hB
  obtain ⟨r3,hRun3,hHalt3,hPc3,hFront3,hLower3,hQuery3,hMemory3,hReals3,hIndex3⟩:=
    NLARootOuterAllocation.allocationProgram_correct radix m B queryArena {r2 with pc:=0} rfl hQM hQA hQB
  have hCache1 : ParentCache m b source parentArena top phase r1 := by
    apply parent_cache_transfer _ _ _ _ _ _ initial r1 hParent
    intro i hi
    apply assignment_frame captureAssignments (Or.inl rfl) {initial with pc:=0} i (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega) (Or.inr (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
  have hCache3 : ParentCache m b source parentArena top phase r3 := by
    apply parent_cache_transfer _ _ _ _ _ _ r1 r3 hCache1
    intro i hi
    apply hIndex3 i
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
    · apply Or.inl;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  let r4:=run frontierAssignments {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4,hPc4⟩:=program_correct frontierAssignments {r3 with pc:=0} rfl
  have hZero3 : r3.indices 33310=0 := hCache3.2.2.2.2.2.2
  obtain ⟨hFront4,hArg4⟩:=frontier_values {r3 with pc:=0} hZero3
  have hTrace : ChainExecution (handoffSources radix) initial (3*Nat.clog 2 (B+9)+35) r4 := by
    have h:=ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4 (ChainExecution.nil r4))))
    convert h using 1 <;> simp [handoffSources,captureAssignments,frontierAssignments] <;> omega
  let final : MachineState:={r4 with pc:=37}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (handoffProgram radix) (3*Nat.clog 2 (B+9)+35) initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 37
    simpa [handoffProgram,handoffSources,hInitial] using h
  have hCaptured : ∀ i∈[32000,32009,32010,32002,32011],final.indices i=r1.indices i := by
    intro i hi
    have hKeep : (run frontierAssignments {r3 with pc:=0}).indices i=r3.indices i := by
      apply run_index_outside
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      simp [frontierAssignments,destination];omega
    exact hKeep.trans (hIndex3 i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (Or.inl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)))
  have hReal : ∀ i,final.registers i=r2.registers i := by
    intro i
    exact (congrFun (run_reals frontierAssignments {r3 with pc:=0}) i).trans (congrFun hReals3 i)
  refine ⟨final,hAll,handoff_halted radix final rfl,rfl,
    (hCaptured 32000 (by simp)).trans hCM,(hCaptured 32009 (by simp)).trans hCK,
    (hCaptured 32010 (by simp)).trans hCB,(hCaptured 32002 (by simp)).trans hCS,
    (hCaptured 32011 (by simp)).trans hCT,hFront4.trans hFront3,hArg4.trans hFront3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hFront4];exact hLower3
  · rw [hFront4];exact hQuery3
  · change (⟨final.registers 6100,final.registers 6101⟩:ℂ)=centre
    rw [hReal 6100,hReal 6101]
    simpa [r2,copiedCircle,r1,run_reals] using hCentre
  · rw [hReal 6102]
    simpa [r2,copiedCircle,r1,run_reals] using hRadius
  · apply parent_cache_transfer _ _ _ _ _ _ r3 final hCache3
    intro i hi
    apply assignment_frame frontierAssignments (Or.inr rfl) {r3 with pc:=0} i (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega) (Or.inr (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
  · exact (run_memory frontierAssignments {r3 with pc:=0}).trans
      (hMemory3.trans (run_memory captureAssignments {initial with pc:=0}))
  · intro i hi
    exact (assignment_frame frontierAssignments (Or.inr rfl) {r3 with pc:=0} i (by omega) (Or.inr (by omega))).trans
      ((hIndex3 i (by omega) (Or.inr (by omega))).trans
      (assignment_frame captureAssignments (Or.inl rfl) {initial with pc:=0} i (by omega) (Or.inr (by omega))))
  · intro i hi
    exact (hReal i).trans ((circle_frame {r1 with pc:=0} i hi).trans
      (congrFun (run_reals captureAssignments {initial with pc:=0}) i))

end NLARootQueryRecoveryHandoff
end
