module

public import SpectralRegularisation.Implementation.RootFactorMergeSeparatedWork

@[expose] public section

/-! Final merges into a stable parent output buffer. In the circle case the
first child's roots have already been copied and rescaled into this buffer;
the static inner halt leaves them intact. In the cluster case an actual
constant-fill writes them here. The outer roots are copied/rescaled from a
disjoint interval in either direction. These ordinary endpoints take no
future callee trace or cost certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorMerge
open DeterministicSpectralRegularisation NLAPolynomialDegree

def stableCircleMergeProgram : Program := mergeProgram [.halt]

def stableClusterMergeProgram : Program := mergeProgram NLAComplexConstantFill.fillProgram

theorem stable_program_lengths : stableCircleMergeProgram.length=75 ∧ stableClusterMergeProgram.length=84 := by
  constructor
  · rw [stableCircleMergeProgram,merge_length]
    rfl
  · rw [stableClusterMergeProgram,merge_length]
    rfl

theorem stableCircleMergeProgram_correct (m k outerSource out top phase : ℕ) (hk : k ≤ m)
    (hSeparate : outerSource+2*(m-k) ≤ out ∨ out+2*m ≤ outerSource)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 33300=m) (hK : initial.indices 32009=k)
    (hOuter : initial.indices 19=outerSource) (hOut : initial.indices 20=out)
    (hTop : initial.indices 33304=top) (hPhase : initial.indices 33305=phase) :
    ∃ ticks final,execute stableCircleMergeProgram ticks initial=some final ∧ Halted stableCircleMergeProgram final ∧
      ticks ≤ 23*m+88 ∧ final.indices 18=m ∧ final.indices 19=out ∧ final.indices 20=out+2*m ∧
      final.indices 5=top ∧ final.indices 33000=phase ∧
      (∀ j<k,readComplex final.memory out j=readComplex initial.memory out j) ∧
      (∀ j<m-k,readComplex final.memory (out+2*k) j=2*readComplex initial.memory outerSource j) ∧
      (∀ x,x<out ∨ out+2*m ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  have hMemory : (firstInput initial).memory=initial.memory := (firstInput_values initial).2.2.2.2.2
  have hRun : execute [.halt] 0 (firstInput initial)=some (firstInput initial) := rfl
  have hHalt : Halted [.halt] (firstInput initial) := rfl
  have I : InnerResult k out (fun j=>readComplex initial.memory out j) (firstInput initial) (firstInput initial) := by
    refine ⟨?_,fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩
    intro j hj
    rw [hMemory]
  obtain ⟨ticks,final,hAll,hFinalHalt,hFinalPc,hTotal,hD,hO,hF,hT,hP,hW,hV,hMemoryAll,hIndices,hReals⟩:=
    merge_with_inner_separated [.halt] m k outerSource out top phase hk hSeparate
      (fun j=>readComplex initial.memory out j) initial hpc hM hK hOuter hOut hTop hPhase
      0 (firstInput initial) hRun hHalt I
  have hKM : k+(m-k)=m := by omega
  exact ⟨ticks,final,hAll,hFinalHalt,by omega,hD,hO,hF,hT,hP,hW,hV,hMemoryAll,hIndices,hReals⟩

theorem stableClusterMergeProgram_correct (m k outerSource out top phase : ℕ) (hk : k ≤ m)
    (hSeparate : outerSource+2*(m-k) ≤ out ∨ out+2*m ≤ outerSource) (centre : ℂ)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 33300=m) (hK : initial.indices 32009=k)
    (hOuter : initial.indices 19=outerSource) (hOut : initial.indices 20=out)
    (hTop : initial.indices 33304=top) (hPhase : initial.indices 33305=phase)
    (hCentre : (⟨initial.registers 6000,initial.registers 6001⟩:ℂ)=centre) :
    ∃ ticks final,execute stableClusterMergeProgram ticks initial=some final ∧ Halted stableClusterMergeProgram final ∧
      ticks ≤ 23*m+88 ∧ final.indices 18=m ∧ final.indices 19=out ∧ final.indices 20=out+2*m ∧
      final.indices 5=top ∧ final.indices 33000=phase ∧
      (∀ j<k,readComplex final.memory out j=centre) ∧
      (∀ j<m-k,readComplex final.memory (out+2*k) j=2*readComplex initial.memory outerSource j) ∧
      (∀ x,x<out ∨ out+2*m ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨hN,hSource,hBase,hRe,hIm,hMemory⟩:=firstInput_values initial
  have hC : (⟨(firstInput initial).registers 8,(firstInput initial).registers 9⟩:ℂ)=centre := by
    rw [hRe,hIm]
    exact hCentre
  obtain ⟨inner,hRun,hHalt,hPc,hWords,hMem,hIndex,hReal,hCount,hTarget,hCounter,hCursor⟩:=
    NLAComplexConstantFill.fillProgram_correct k out centre (firstInput initial) rfl (hN.trans hK) (hBase.trans hOut) hC
  have I : InnerResult k out (fun _=>centre) (firstInput initial) inner :=
    ⟨hWords,hMem,(fun i hi _=>hIndex i (by omega)),fun i hi=>congrFun hReal i⟩
  obtain ⟨ticks,final,hAll,hFinalHalt,hFinalPc,hTotal,hD,hO,hF,hT,hP,hW,hV,hMemoryAll,hIndices,hReals⟩:=
    merge_with_inner_separated NLAComplexConstantFill.fillProgram m k outerSource out top phase hk hSeparate
      (fun _=>centre) initial hpc hM hK hOuter hOut hTop hPhase (6*k+4) inner hRun hHalt I
  have hKM : k+(m-k)=m := by omega
  exact ⟨ticks,final,hAll,hFinalHalt,by omega,hD,hO,hF,hT,hP,hW,hV,hMemoryAll,hIndices,hReals⟩

end NLARootFactorMerge
end
