module

public import SpectralRegularisation.Implementation.RootTerminalEstimatesWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

/-! A strided gather takes a physical dual row or right column to
contiguous complex storage before conjugation and division. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNominal
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLAPolynomialDegree NLANaturalIndexCode

/-- Persistent slots store dimension, source, scratch, output, and stride in complex entries. -/
def gatherSetup : List Assignment := [.literal 6 0,.add 0 129000 6,.literal 1 1,.add 2 129004 6,
  .literal 3 1,.add 15 129001 6,.add 16 129002 6]

def gatherProgram : Program := sequenceProgram (program gatherSetup) NLAStridedRowCopyProgram.rowCopyProgram

theorem gather_correct (s : MachineState) (pc : s.pc=0)
    (wd : 1≤s.indices 129004)
    (sep : s.indices 129001+s.indices 129000*(2*s.indices 129004)≤s.indices 129002) :
    let n:=s.indices 129000
    let src:=s.indices 129001
    let tmp:=s.indices 129002
    let stepSize:=s.indices 129004
    ∃ t f,execute gatherProgram t s=some f ∧ Halted gatherProgram f ∧ t≤28*n+33 ∧
      (∀ j,j<n → NLAPolynomialDegree.readComplex f.memory tmp j=NLAPolynomialDegree.readComplex s.memory src (j*stepSize)) ∧
      (∀ k,k<tmp ∨ tmp+2*n≤k → f.memory k=s.memory k) ∧
      (∀ k,129000≤k → f.indices k=s.indices k) ∧ (∀ k,129000≤k → f.registers k=s.registers k) := by
  intro n src tmp stride
  let a:=run gatherSetup s
  have init:=program_correct gatherSetup s pc
  have ports : a.indices 0=n ∧ a.indices 1=1 ∧ a.indices 2=stride ∧ a.indices 3=1 ∧
      a.indices 15=src ∧ a.indices 16=tmp := by
    simp [a,run,gatherSetup,applyAssignment,destination,value,n,src,tmp,stride]
  obtain ⟨t,u,er,hr,_,cost,cp,_,_,_,_,mem,indices,regs⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct n 1 stride 1 src tmp {a with pc:=0} rfl
      ports.1 ports.2.1 ports.2.2.1 ports.2.2.2.1 ports.2.2.2.2.1 ports.2.2.2.2.2 wd le_rfl (Or.inl sep)
  have mem0 : a.memory=s.memory:=run_memory _ _
  have reg0 : a.registers=s.registers:=run_reals _ _
  refine ⟨7+1+t,_,execute_sequence _ _ _ _ _ _ _ (show execute (program gatherSetup) 7 s=some a from init.1) init.2.1 er,
    halted_sequence _ _ _ hr,by omega,?_,?_,?_,?_⟩
  · intro j hj
    have re:=cp j hj 0 (by decide)
    have im:=cp j hj 1 (by decide)
    change u.memory (tmp+j*(2*1)+0)=a.memory (src+j*(2*stride)+0) at re
    change u.memory (tmp+j*(2*1)+1)=a.memory (src+j*(2*stride)+1) at im
    rw [mem0] at re im
    apply Complex.ext
    · simpa [relocateState,NLAPolynomialDegree.readComplex,mul_comm,mul_left_comm,mul_assoc] using re
    · simpa [relocateState,NLAPolynomialDegree.readComplex,mul_comm,mul_left_comm,mul_assoc] using im
  · intro k hk
    exact (mem k (by simpa [mul_comm] using hk)).trans (congrFun mem0 k)
  · intro k hk
    apply (indices k (by omega)).trans
    simp only [a,gatherSetup,run,applyAssignment,destination,value]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    exact (regs k (by omega)).trans (congrFun reg0 k)
end NLARootTerminalNominal
end
