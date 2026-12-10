module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! Complex root-array copying reuses the checked twelve-instruction raw
copyWordsProgram. The complex count is doubled by actual natural code and
restored afterwards; the output frontier is computed. No polynomial, value
table or successful copy trace is supplied. Disjoint intervals in either
order are allowed. The raw loop's real-register frame is derived explicitly.
Private natural scratch33500..33503 is disjoint from parent333xx. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexArrayCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def setupAssignments : List Assignment := [
  .literal 33500 0,.literal 33501 2,.add 33502 0 33500,.mul 0 0 33501]

def finishAssignments : List Assignment := [
  .add 0 33502 33500,.mul 33503 33502 33501,.add 17 16 33503]

def copySources : List Program := [program setupAssignments,copyWordsProgram,program finishAssignments]

def copyProgram : Program := chainCode copySources 0 21++[.halt]

theorem copy_length : copyProgram.length=22 := by
  simp [copyProgram,copySources,chainCode_length,program_length,setupAssignments,finishAssignments,copyWordsProgram_length]

theorem copy_halted (s : MachineState) (hpc : s.pc=21) : Halted copyProgram s := by
  have hSize : (chainCode copySources 0 21).length=21 := by
    simp [chainCode_length,copySources,program_length,setupAssignments,finishAssignments,copyWordsProgram_length]
  have h:=instruction_at_prefix (chainCode copySources 0 21) [] .halt
  rw [hSize] at h
  simpa only [Halted,copyProgram,hpc] using h

theorem copyWords_real_writes : NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 9 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem assignment_frame (args : List Assignment) (hArgs : args=setupAssignments ∨ args=finishAssignments)
    (s : MachineState) (i : ℕ) (hi : 20 ≤ i) (hOut : i∉[33500,33501,33502,33503]) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hOut
  rcases hArgs with rfl|rfl <;> simp [setupAssignments,finishAssignments,destination] <;> omega

theorem setup_values (N source target : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hS : s.indices 15=source) (hT : s.indices 16=target) :
    (run setupAssignments s).indices 0=2*N ∧ (run setupAssignments s).indices 15=source ∧
      (run setupAssignments s).indices 16=target ∧ (run setupAssignments s).indices 33500=0 ∧
      (run setupAssignments s).indices 33501=2 ∧ (run setupAssignments s).indices 33502=N := by
  simp [setupAssignments,run,applyAssignment,value,destination,hN,hS,hT,mul_comm]

theorem finish_values (N target : ℕ) (s : MachineState)
    (hZero : s.indices 33500=0) (hTwo : s.indices 33501=2) (hN : s.indices 33502=N)
    (hTarget : s.indices 16=target) :
    (run finishAssignments s).indices 0=N ∧ (run finishAssignments s).indices 16=target ∧
      (run finishAssignments s).indices 17=target+2*N := by
  simp [finishAssignments,run,applyAssignment,value,destination,hZero,hTwo,hN,hTarget,mul_comm]

theorem copyProgram_correct (N source target : ℕ)
    (hSeparate : target+2*N ≤ source ∨ source+2*N ≤ target)
    (initial : MachineState) (hpc : initial.pc=0) (hN : initial.indices 0=N)
    (hSource : initial.indices 15=source) (hTarget : initial.indices 16=target) :
    ∃ ticks final,execute copyProgram ticks initial=some final ∧ Halted copyProgram final ∧
      final.pc=21 ∧ ticks ≤ 12*N+16 ∧ final.indices 0=N ∧ final.indices 16=target ∧
      final.indices 17=target+2*N ∧
      (∀ j < N,NLAPolynomialDegree.readComplex final.memory target j=
        NLAPolynomialDegree.readComplex initial.memory source j) ∧
      (∀ x,x < target ∨ target+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,20 ≤ i → i∉[33500,33501,33502,33503] → final.indices i=initial.indices i) ∧
      (∀ i,9 ≤ i → final.registers i=initial.registers i) := by
  let r1:=run setupAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct setupAssignments {initial with pc:=0} rfl
  obtain ⟨hN1,hSource1,hTarget1,hZero1,hTwo1,hCache1⟩:=setup_values N source target
    {initial with pc:=0} hN hSource hTarget
  obtain ⟨tc,r2,hRun2,hHalt2,hWords2,hMemory2,hCount2,hIndex2,hClock2⟩:=
    copyWordsProgram_correct (2*N) source target {r1 with pc:=0} rfl hN1 hSource1 hTarget1 hSeparate
  have hReal2:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 tc
    {r1 with pc:=0} r2 copyWords_real_writes hRun2
  have hZero2 : r2.indices 33500=0 := (hIndex2 33500 (by decide)).trans hZero1
  have hTwo2 : r2.indices 33501=2 := (hIndex2 33501 (by decide)).trans hTwo1
  have hCache2 : r2.indices 33502=N := (hIndex2 33502 (by decide)).trans hCache1
  have hTarget2 : r2.indices 16=target := (hIndex2 16 (by decide)).trans hTarget1
  let r3:=run finishAssignments {r2 with pc:=0}
  obtain ⟨hRun3,hHalt3,hPc3⟩:=program_correct finishAssignments {r2 with pc:=0} rfl
  obtain ⟨hN3,hTarget3,hFront3⟩:=finish_values N target {r2 with pc:=0} hZero2 hTwo2 hCache2 hTarget2
  have hMemory1 : r1.memory=initial.memory := run_memory setupAssignments {initial with pc:=0}
  have hMemory3 : r3.memory=r2.memory := run_memory finishAssignments {r2 with pc:=0}
  let ticks:=4+1+(tc+1+(3+1+0))
  have hTrace : ChainExecution copySources initial ticks r3 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3 (ChainExecution.nil r3)))
  let final : MachineState:={r3 with pc:=21}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute copyProgram ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 21
    simpa [copyProgram,copySources,hInitial] using h
  refine ⟨ticks,final,hAll,copy_halted final rfl,rfl,by dsimp [ticks];omega,hN3,hTarget3,hFront3,?_,?_,?_,?_⟩
  · intro j hj
    apply Complex.ext
    · change r3.memory (target+2*j)=initial.memory (source+2*j)
      rw [hMemory3]
      exact (hWords2 (2*j) (by omega)).trans (congrFun hMemory1 _)
    · change r3.memory (target+2*j+1)=initial.memory (source+2*j+1)
      rw [hMemory3]
      simpa only [Nat.add_assoc] using (hWords2 (2*j+1) (by omega)).trans (congrFun hMemory1 _)
  · intro x hx
    exact (congrFun hMemory3 x).trans ((hMemory2 x hx).trans (congrFun hMemory1 x))
  · intro i hi hOut
    exact (assignment_frame finishAssignments (Or.inr rfl) {r2 with pc:=0} i hi hOut).trans
      ((hIndex2 i (by omega)).trans (assignment_frame setupAssignments (Or.inl rfl) {initial with pc:=0} i hi hOut))
  · intro i hi
    exact (congrFun (run_reals finishAssignments {r2 with pc:=0}) i).trans
      ((hReal2 i hi).trans (congrFun (run_reals setupAssignments {initial with pc:=0}) i))

end NLAComplexArrayCopy
end
