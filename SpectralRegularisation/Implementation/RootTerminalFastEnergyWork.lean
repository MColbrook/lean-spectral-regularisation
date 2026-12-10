module

public import SpectralRegularisation.Implementation.RootTerminalFastNormEstimateWork
public import SpectralRegularisation.Implementation.RootTerminalNormSourceWork

@[expose] public section
/-! Reuse the actual selected-row and selected-column energy load/store code from
RootTerminalNormSourceWork with logarithmic-depth register-only calibration. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLARootTerminalNorm
def fastOne (row : Bool) := sequenceProgram (loadEnergy row) (sequenceProgram fastProgram (saveEstimate row))
theorem fast_one_correct (row : Bool) (b : ℕ) (s : MachineState) (pc : s.pc=0)
    (hp : 0<energy row s) (hi : energy row s≤(4:ℝ)^b) (lo : 1≤(4:ℝ)^b*energy row s) :
    ∃ t f,execute (fastOne row) t s=some f ∧ Halted (fastOne row) f ∧ t≤6*(Nat.clog 2 (b+1)+1)^2+31 ∧
      Real.sqrt (energy row s)≤f.registers (estimateReg row) ∧
      f.registers (estimateReg row)≤(101/100)*Real.sqrt (energy row s) ∧
      f.memory=s.memory ∧ (∀ k,k≠129010 → f.indices k=s.indices k) ∧
      ∀ k,8≤k → k≠estimateReg row → f.registers k=s.registers k := by
  have init:=load_correct row s pc
  let s1:={loaded row s with pc:=0}
  have e0 : s1.registers 0=energy row s:=by simp [s1,loaded]
  obtain ⟨t,v,run,halt,cost,lower,upper,frame⟩:=
    fast_norm_correct s1 rfl b (e0 ▸ hp) (e0 ▸ hi) (e0 ▸ lo)
  let u:={v with pc:=0}
  have es : execute (saveEstimate row) 1 u=some (saved row u) := by
    simp [saveEstimate,saved,execute,step,u]
  have hs : Halted (saveEstimate row) (saved row u):=rfl
  have run2:=execute_sequence _ _ _ _ _ _ _ run halt es
  have halt2:=halted_sequence fastProgram (saveEstimate row) _ hs
  refine ⟨3+1+(t+1+1),_,execute_sequence _ _ _ _ _ _ _ init.1 init.2 run2,
    halted_sequence _ _ _ halt2,by omega,?_,?_,frame.same_mem,?_,?_⟩
  · change Real.sqrt (energy row s)≤(saved row u).registers (estimateReg row)
    simpa [saved,u,e0] using lower
  · change (saved row u).registers (estimateReg row)≤(101/100)*Real.sqrt (energy row s)
    simpa [saved,u,e0] using upper
  · intro k hk
    change v.indices k=s.indices k
    rw [frame.same_indices]
    exact Function.update_of_ne hk _ _
  · intro k hk havoid
    change (saved row u).registers k=s.registers k
    have e :=frame.same_real k hk
    simpa [saved,u,s1,loaded,Function.update_of_ne havoid,Function.update_of_ne (by omega : k≠0)] using e
#print axioms fast_one_correct
end NLARootTerminalFastNorm
end
