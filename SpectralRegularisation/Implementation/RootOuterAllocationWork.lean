module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterHeadUpperWork
public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! Charged actual computation of a fresh arena after the outer controller.
The upper frame is an explicit query-layout formula. A fixed24-entry program
computes it from the ordinary cached degree, query arena and precision, using
the existing counted natural ceil-log kernel. There is no allocation oracle.
Attribution: frozen query layouts, NaturalIndexCode, NaturalCeilLog and the
UniformMatrixScheduler finite sequence compiler are reused without new credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOuterAllocation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALargeAnnulusOuterHeadUpper

theorem query_workspace_formula (radix m B arena : ℕ) :
    NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena=
      arena+(10+67*radix)*(m+1)+2*m+Nat.clog 2 (B+9)+1 := by
  unfold NLAReadOnlyRadiiSetup.workspaceEnd NLATranslatedRadiiSetup.workspaceEnd
  rw [NLATaylorTranslationSetup.workspaceEnd_formula]
  simp only [NLAPolynomialRadiiExecution.outputLayout,NLAPolynomialRadiiSetup.layoutInputs,
    NLAGraeffeHullExecution.hullBase,NLAGraeffeProgramExecution.arenaWords]
  rw [Nat.max_eq_right (by nlinarith)]
  ring

theorem query_le_memoryEnd (radix m B arena : ℕ) : arena ≤ memoryEnd radix m B arena := by
  unfold memoryEnd
  omega

theorem query_end_le_memoryEnd (radix m B arena : ℕ) :
    NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ memoryEnd radix m B arena := by
  unfold memoryEnd
  omega

def setupAssignments : List Assignment := [.literal 33321 9,.add 105 30003 33321]

def finishAssignments (radix : ℕ) : List Assignment := [
  .literal 33322 1,.literal 33323 2,.literal 33324 (10+67*radix),
  .add 33325 30000 33322,.mul 33325 33325 33324,.mul 33326 30000 33323,
  .add 33325 33325 33326,.add 33325 33325 100,.add 33325 33325 33322,
  .mul 33326 30002 33323,.add 33320 33325 33326]

def allocationSources (radix : ℕ) : List Program := [program setupAssignments,
  NLANaturalCeilLog.ceilLogProgram,program (finishAssignments radix)]

def allocationProgram (radix : ℕ) : Program := chainCode (allocationSources radix) 0 23++[.halt]

theorem source_size (radix : ℕ) : ((allocationSources radix).map List.length).sum=23 := by
  simp [allocationSources,program_length,setupAssignments,finishAssignments,
    NLANaturalCeilLog.ceilLogProgram_length]

theorem allocation_length (radix : ℕ) : (allocationProgram radix).length=24 := by
  rw [allocationProgram,List.length_append,chainCode_length,source_size]
  rfl

theorem allocation_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=23) :
    Halted (allocationProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (allocationSources radix) 0 23) [] .halt
  rw [chainCode_length,source_size] at h
  simpa only [Halted,allocationProgram,hpc] using h

theorem setup_value (B : ℕ) (s : MachineState) (hB : s.indices 30003=B) :
    (run setupAssignments s).indices 105=B+9 := by
  simp [setupAssignments,run,applyAssignment,value,destination,hB]

theorem finish_value (radix m B arena : ℕ) (s : MachineState)
    (hM : s.indices 30000=m) (hArena : s.indices 30002=arena)
    (hLog : s.indices 100=Nat.clog 2 (B+9)) :
    (run (finishAssignments radix) s).indices 33320=memoryEnd radix m B arena := by
  rw [memoryEnd,query_workspace_formula]
  simp [finishAssignments,run,applyAssignment,value,destination,hM,hArena,hLog]
  <;> ring

theorem assignments_frame (radix : ℕ) (args : List Assignment)
    (hArgs : args=setupAssignments ∨ args=finishAssignments radix)
    (s : MachineState) (i : ℕ) (hi : 200 ≤ i) (hOut : i < 33320 ∨ 33327 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [setupAssignments,finishAssignments,destination] <;> omega

theorem allocationProgram_correct (radix m B arena : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hM : initial.indices 30000=m)
    (hArena : initial.indices 30002=arena) (hB : initial.indices 30003=B) :
    ∃ final,execute (allocationProgram radix) (3*Nat.clog 2 (B+9)+21) initial=some final ∧
      Halted (allocationProgram radix) final ∧ final.pc=23 ∧
      final.indices 33320=memoryEnd radix m B arena ∧
      arena ≤ final.indices 33320 ∧ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ final.indices 33320 ∧
      final.memory=initial.memory ∧ final.registers=initial.registers ∧
      (∀ i,200 ≤ i → i < 33320 ∨ 33327 ≤ i → final.indices i=initial.indices i) := by
  let r1:=run setupAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct setupAssignments {initial with pc:=0} rfl
  have hQ1:=setup_value B {initial with pc:=0} hB
  have hM1 : r1.indices 30000=m :=
    (assignments_frame radix setupAssignments (Or.inl rfl) {initial with pc:=0} 30000 (by decide) (Or.inl (by decide))).trans hM
  have hA1 : r1.indices 30002=arena :=
    (assignments_frame radix setupAssignments (Or.inl rfl) {initial with pc:=0} 30002 (by decide) (Or.inl (by decide))).trans hArena
  obtain ⟨r2,hRun2,hHalt2,hPc2,hLog2,_,_,_,_,_,_,hMemory2,hReals2,hIndex2⟩:=
    NLANaturalCeilLog.ceilLogProgram_correct (B+9) {r1 with pc:=0} rfl hQ1
  have hM2 : r2.indices 30000=m := (hIndex2 30000 (by decide) (by decide) (by decide) (by decide)).trans hM1
  have hA2 : r2.indices 30002=arena := (hIndex2 30002 (by decide) (by decide) (by decide) (by decide)).trans hA1
  let r3:=run (finishAssignments radix) {r2 with pc:=0}
  obtain ⟨hRun3,hHalt3,hPc3⟩:=program_correct (finishAssignments radix) {r2 with pc:=0} rfl
  have hValue:=finish_value radix m B arena {r2 with pc:=0} hM2 hA2 hLog2
  have hTrace : ChainExecution (allocationSources radix) initial (3*Nat.clog 2 (B+9)+21) r3 := by
    have h:=ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3 (ChainExecution.nil r3)))
    convert h using 1 <;> simp [allocationSources,setupAssignments,finishAssignments] <;> omega
  let final : MachineState:={r3 with pc:=23}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (allocationProgram radix) (3*Nat.clog 2 (B+9)+21) initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 23
    simpa [allocationProgram,allocationSources,hInitial] using h
  refine ⟨final,hAll,allocation_halted radix final rfl,rfl,hValue,?_,?_,?_,?_,?_⟩
  · rw [hValue];exact query_le_memoryEnd radix m B arena
  · rw [hValue];exact query_end_le_memoryEnd radix m B arena
  · exact (run_memory (finishAssignments radix) {r2 with pc:=0}).trans
      (hMemory2.trans (run_memory setupAssignments {initial with pc:=0}))
  · exact (run_reals (finishAssignments radix) {r2 with pc:=0}).trans
      (hReals2.trans (run_reals setupAssignments {initial with pc:=0}))
  · intro i hi hOut
    exact (assignments_frame radix (finishAssignments radix) (Or.inr rfl) {r2 with pc:=0} i hi hOut).trans
      ((hIndex2 i (by omega) (by omega) (by omega) (by omega)).trans
      (assignments_frame radix setupAssignments (Or.inl rfl) {initial with pc:=0} i hi hOut))

end NLARootOuterAllocation
end
