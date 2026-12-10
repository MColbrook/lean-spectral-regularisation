module

public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.GeometricCoefficientScaleExecutionWork

@[expose] public section

/-! Actual copy and factor-two rescaling of a returned child root array.
The raw copy and geometric scaler are attributed checked reuse. The final
ordinary endpoint supplies neither copied nor scaled words nor a trace.
Complex source/target intervals must be disjoint; N0 is admitted. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRescaledCopy
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAPolynomialDegree

def prepareProgram : Program := [.indexLiteral 5 0 1,.indexAdd 15 16 5 2,.literal 8 2 3,.literal 9 1 4,.halt]

def prepared (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update s.indices 5 0) 15 (s.indices 16)
    registers:=Function.update (Function.update s.registers 8 2) 9 1}

def rescaleSources : List Program := [NLAComplexArrayCopy.copyProgram,prepareProgram,
  NLAGeometricCoefficientScaleMachine.scaleProgram]

def rescaleProgram : Program := chainCode rescaleSources 0 44++[.halt]

theorem rescale_length : rescaleProgram.length=45 := by
  simp [rescaleProgram,rescaleSources,chainCode_length,NLAComplexArrayCopy.copy_length,
    prepareProgram,NLAGeometricCoefficientScaleMachine.scaleProgram_length]

theorem rescale_halted (s : MachineState) (hpc : s.pc=44) : Halted rescaleProgram s := by
  have hSize : (chainCode rescaleSources 0 44).length=44 := by
    simp [chainCode_length,rescaleSources,NLAComplexArrayCopy.copy_length,prepareProgram,
      NLAGeometricCoefficientScaleMachine.scaleProgram_length]
  have h:=instruction_at_prefix (chainCode rescaleSources 0 44) [] .halt
  rw [hSize] at h
  simpa only [Halted,rescaleProgram,hpc] using h

theorem prepare_execute (s : MachineState) (hpc : s.pc=0) :
    execute prepareProgram 4 s=some (prepared s) ∧ Halted prepareProgram (prepared s) := by
  constructor
  · simp [execute,step,prepareProgram,prepared,hpc]
  · rfl

theorem rescaleProgram_correct (N source target : ℕ)
    (hSeparate : target+2*N ≤ source ∨ source+2*N ≤ target)
    (initial : MachineState) (hpc : initial.pc=0) (hN : initial.indices 0=N)
    (hSource : initial.indices 15=source) (hTarget : initial.indices 16=target) :
    ∃ ticks final,execute rescaleProgram ticks initial=some final ∧ Halted rescaleProgram final ∧
      final.pc=44 ∧ ticks ≤ 23*N+29 ∧ final.indices 0=N ∧ final.indices 16=target ∧
      final.indices 17=target+2*N ∧
      (∀ j < N,readComplex final.memory target j=2*readComplex initial.memory source j) ∧
      (∀ x,x < target ∨ target+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,20 ≤ i → i∉[33500,33501,33502,33503] → final.indices i=initial.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tc,r1,hRun1,hHalt1,hPc1,hClock1,hN1,hTarget1,hFront1,hWords1,hMemory1,hIndex1,hReal1⟩:=
    NLAComplexArrayCopy.copyProgram_correct N source target hSeparate {initial with pc:=0} rfl hN hSource hTarget
  let r2:=prepared {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=prepare_execute {r1 with pc:=0} rfl
  have hN2 : r2.indices 0=N := by simpa [r2,prepared] using hN1
  have hBase2 : r2.indices 15=target := by simpa [r2,prepared] using hTarget1
  have hMem2 : r2.memory=r1.memory := rfl
  obtain ⟨r3,hRun3,hHalt3,hPc3,hN3,hCounter3,hSource3,hPower3,hWords3,hMemory3,hIndex3,hReal3⟩:=
    NLAGeometricCoefficientScaleExecution.scaleProgram_correct N target 2 1 {r2 with pc:=0} rfl hN2 hBase2
      (by simp [r2,prepared]) (by simp [r2,prepared])
  let ticks:=tc+1+(4+1+(11*N+6+1+0))
  have hTrace : ChainExecution rescaleSources initial ticks r3 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3 (ChainExecution.nil r3)))
  let final : MachineState:={r3 with pc:=44}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute rescaleProgram ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 44
    simpa [rescaleProgram,rescaleSources,hInitial] using h
  have hTarget2 : r2.indices 16=target := by simpa [r2,prepared] using hTarget1
  have hFront2 : r2.indices 17=target+2*N := by simpa [r2,prepared] using hFront1
  refine ⟨ticks,final,hAll,rescale_halted final rfl,rfl,by dsimp [ticks];omega,hN3,
    (hIndex3 16 (by decide)).trans hTarget2,(hIndex3 17 (by decide)).trans hFront2,?_,?_,?_,?_⟩
  · intro j hj
    have hWord2 : readComplex r2.memory target j=readComplex initial.memory source j :=
      (congrArg (fun memory => readComplex memory target j) hMem2).trans (hWords1 j hj)
    exact (hWords3 j hj).trans (by rw [hWord2];norm_num <;> ring)
  · intro x hx
    exact (hMemory3 x hx).trans ((congrFun hMem2 x).trans (hMemory1 x hx))
  · intro i hi hOut
    have hKeep : r2.indices i=r1.indices i := by
      simp [r2,prepared,Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠15)]
    exact (hIndex3 i (by omega)).trans (hKeep.trans (hIndex1 i hi hOut))
  · intro i hi
    have hKeep : r2.registers i=r1.registers i := by
      simp [r2,prepared,Function.update_of_ne (by omega : i≠8),Function.update_of_ne (by omega : i≠9)]
    exact (hReal3 i (by omega)).trans (hKeep.trans (hReal1 i (by omega)))

theorem rescaleProgram_in_caller (before after : Program) (stop : Instruction)
    (N source target : ℕ) (hSeparate : target+2*N ≤ source ∨ source+2*N ≤ target)
    (initial : MachineState) (hpc : initial.pc=before.length) (hN : initial.indices 0=N)
    (hSource : initial.indices 15=source) (hTarget : initial.indices 16=target) :
    ∃ ticks final,execute (embedProgram before rescaleProgram after stop) ticks initial=some final ∧
      (embedProgram before rescaleProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+44 ∧
      ticks ≤ 23*N+29 ∧ final.indices 0=N ∧ final.indices 16=target ∧ final.indices 17=target+2*N ∧
      (∀ j < N,readComplex final.memory target j=2*readComplex initial.memory source j) ∧
      (∀ x,x < target ∨ target+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,20 ≤ i → i∉[33500,33501,33502,33503] → final.indices i=initial.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hDest,hFront,hWords,hMemory,hIndex,hReal⟩:=
    rescaleProgram_correct N source target hSeparate {initial with pc:=0} rfl hN hSource hTarget
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hAll:=embedProgram_execute before rescaleProgram after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length result,hAll,embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hCount,hDest,hFront,hWords,hMemory,hIndex,hReal⟩

end NLARootRescaledCopy
end
