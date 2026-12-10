module

public import SpectralRegularisation.Implementation.RootSeedLiteralPreludeWork
public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NLALiteralInputCopy

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Header plus every real and imaginary part of the original matrix. -/
def length (n : ℕ) : ℕ := 2*(n*n)+2

theorem initial_beyond (n : ℕ) (A : CMatrix n) (delta : ℝ) (i : ℕ) (hi : length n ≤ i) :
    (initialState n A delta).memory i=0 := by
  unfold length at hi
  simp only [initialState,ite_eq_right (by omega : i≠0),ite_eq_right (by omega : i≠1)]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have h : a.val*n+b.val<n*n := by
    simpa only [Nat.mul_comm n a.val] using NLAMatrixMemoryRefinement.rowMajor_lt n a.val b.val a.isLt b.isLt
  simp [show i≠2+2*(a.val*n+b.val) by omega,show i≠3+2*(a.val*n+b.val) by omega]

def assignments : List Assignment := [
  .literal 1 0,.add 32 0 1,.add 30 0 1,.mul 3 0 0,.literal 4 2,
  .mul 3 3 4,.add 0 3 4,.literal 15 0,.add 16 0 1]

def kernels : List Program := [program assignments,copyWordsProgram]
def endPc : ℕ := (kernels.map List.length).sum
def copyInputProgram : Program := chainCode kernels 0 endPc++[.halt]

theorem input_copy_halt (s : MachineState) (hp : s.pc=endPc) : Halted copyInputProgram s := by
  have h:=instruction_at_prefix (chainCode kernels 0 endPc) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,copyInputProgram,hp,endPc] using h

theorem copied_input (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    let s:=initialState n A delta
    ∃ ticks t,execute copyInputProgram ticks s=some t ∧ Halted copyInputProgram t ∧
      t.indices 0=length n ∧ t.indices 30=n ∧
      (∀ i,t.indices (i+32)=s.indices i) ∧ (∀ i,t.registers (i+32)=s.registers i) ∧
      (∀ i,t.memory (length n+i)=s.memory i) ∧ (∀ i,i<length n → t.memory i=s.memory i) := by
  let s:=initialState n A delta
  let prep:=run assignments s
  have start:=program_correct assignments s rfl
  have args : prep.indices 0=length n ∧ prep.indices 15=0 ∧ prep.indices 16=length n ∧
      prep.indices 30=n ∧ prep.indices 32=n := by
    simp [prep,assignments,run,applyAssignment,destination,value,Function.update,s,initialState,length,Nat.mul_comm]
  have high (i : ℕ) (hi : 32 < i) : prep.indices i=s.indices i := by
    apply run_index_outside
    simp [assignments,destination]
    omega
  obtain ⟨ticks,t,he,halt,word,frame,hCount,hNat,_⟩:=
    copyWordsProgram_correct (length n) 0 (length n) {prep with pc:=0} rfl args.1 args.2.1 args.2.2.1
      (Or.inr (by omega))
  have reals:=NLARealRegisterFrames.execute_keeps_large_reals _ _ _ _ _
    NLAComplexArrayCopy.copyWords_real_writes he
  have trace : ChainExecution kernels s (assignments.length+1+(ticks+1+0)) t :=
    .cons _ _ _ prep t _ _ start.1 start.2.1 (.cons _ [] prep t t ticks 0 he halt (.nil t))
  have runAll:=NLARootChargedChainEndpoint.chain_executes kernels endPc (by simp [kernels]) s t _ rfl trace
  have hm : prep.memory=s.memory := run_memory _ _
  have hr : prep.registers=s.registers := run_reals _ _
  refine ⟨_,{t with pc:=endPc},runAll,input_copy_halt _ rfl,hCount,
    (hNat 30 (by decide)).trans args.2.2.2.1,?_,?_,?_,?_⟩
  · intro i
    rw [hNat (i+32) (by omega)]
    cases i with
    | zero => exact args.2.2.2.2
    | succ j =>
      change prep.indices (j+1+32)=s.indices (j+1)
      rw [high _ (by omega)]
      simp [s,initialState]
  · intro i
    exact (reals (i+32) (by omega)).trans (congrFun hr (i+32) |>.trans (by rfl))
  · intro i
    by_cases h : i<length n
    · simpa only [Nat.zero_add,hm] using word i h
    · have check:=frame (length n+i) (Or.inr (by omega))
      change t.memory (length n+i)=s.memory i
      rw [check,show ({prep with pc:=0}:MachineState).memory=s.memory from hm]
      exact (initial_beyond n A delta _ (by omega)).trans (initial_beyond n A delta _ (by omega)).symm
  · intro i hi
    exact (frame i (Or.inl hi)).trans (congrFun hm i)

end NLALiteralInputCopy
end
