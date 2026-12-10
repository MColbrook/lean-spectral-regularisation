module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellGridWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

def gridLogProgram:Program:=[
  .indexLiteral 190382 0 1,.indexLiteral 190383 1 2,.indexLiteral 190384 1 3,.indexLiteral 190385 1 4,
  .indexBranchLT 190383 190380 5 8,.indexMul 190383 190383 190381 6,.indexAdd 190382 190382 190385 7,
  .indexAdd 190384 190384 190384 4,.halt]

def logStage (a:MachineState) (base k:ℕ):MachineState:=
  {a with pc:=4,indices:=Function.update (Function.update (Function.update
    (Function.update a.indices 190382 k) 190383 (base^k)) 190384 (2^k)) 190385 1}

theorem initial_log_stage (a:MachineState) (pc:a.pc=0) (base:ℕ):
    execute gridLogProgram 4 a=some (logStage a base 0):=by simp [execute,step,gridLogProgram,logStage,pc]

theorem advance_log_stage (a:MachineState) {b k:ℕ} (base:a.indices 190381=b)
    (below:b^k<a.indices 190380):
    execute gridLogProgram 4 (logStage a b k)=some (logStage a b (k+1)):=by
  simp [execute,step,gridLogProgram,logStage,Function.update_apply,below,base,pow_succ,Nat.mul_two]
  funext z
  by_cases e:z=190382 <;> by_cases f:z=190383 <;> by_cases g:z=190384 <;>
    by_cases j:z=190385 <;> simp_all [Function.update_apply]

theorem execute_grid_log (a:MachineState) (pc:a.pc=0) (b N:ℕ) (bb:a.indices 190381=b) (nn:a.indices 190380=N) (large:1<b):
    let k:=Nat.clog b N
    ∃ f,execute gridLogProgram (4*k+5) a=some f ∧ Halted gridLogProgram f ∧ f.indices 190382=k ∧
      f.indices 190383=b^k ∧ f.indices 190384=2^k ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ j,j<190382 ∨ 190385<j → f.indices j=a.indices j:=by
  intro k
  have past(i:ℕ)(hi:i≤k):execute gridLogProgram (4+4*i) a=some (logStage a b i):=by
    induction i with
    | zero=>simpa using initial_log_stage a pc b
    | succ i ih=>
      have run:=ih (by omega)
      have lt:b^i<a.indices 190380:=by rw [nn];exact Nat.pow_lt_of_lt_clog (show i<k by omega)
      have next:=advance_log_stage a bb lt
      have both:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ run next
      convert both using 1 <;> omega
  have limit:¬ b^k<a.indices 190380:=by rw [nn];exact (Nat.le_pow_clog large N).not_gt
  let f:={logStage a b k with pc:=8}
  have last:execute gridLogProgram 1 (logStage a b k)=some f:=by
    simp [execute,step,gridLogProgram,f,logStage,Function.update_apply,limit]
  refine ⟨f,?_,rfl,?_,?_,?_,rfl,rfl,?_⟩
  · have whole:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ (past k le_rfl) last
    rw [show 4*k+5=4+4*k+1 by omega];exact whole
  · simp [f,logStage]
  · simp [f,logStage]
  · simp [f,logStage]
  · intro j h;simp [f,logStage,Function.update_apply,show j≠190382 by omega,show j≠190383 by omega,show j≠190384 by omega,show j≠190385 by omega]

end NLARootBatch.MomentGeometry
end
