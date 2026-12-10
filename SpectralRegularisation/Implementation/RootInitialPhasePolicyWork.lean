module

public import SpectralRegularisation.Implementation.RootOldPoleSeedFactsWork
public import SpectralRegularisation.Implementation.RootPhaseParametersMathWork

@[expose] public section

/-! The manuscript's initial caller policy, including its small-n case.
The depth-only phase helper remains unchanged. This actual three-step
Nat program selects terminal depth2 when n<2^20 and initial depth0
otherwise. It changes no memory or REAL register. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialPhasePolicy
open DeterministicSpectralRegularisation NLARootOldPoleSeedFacts

def initialDepth (n : ℕ) : ℕ := if n<1048576 then 2 else 0

def policyProgram : Program := [
  .indexLiteral 107799 1048576 1,
  .indexBranchLT 0 107799 3 2,
  .indexLiteral 107800 0 4,
  .indexLiteral 107800 2 4,
  .halt]

def policyState (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=(Function.update (Function.update s.indices 107799 1048576)
    107800 (initialDepth (s.indices 0)))}

theorem policy_correct (s : MachineState) (hp : s.pc=0) :
    execute policyProgram 3 s=some (policyState s) ∧ Halted policyProgram (policyState s) ∧
      (policyState s).indices 107800=initialDepth (s.indices 0) ∧
      (policyState s).memory=s.memory ∧ (policyState s).registers=s.registers := by
  by_cases hn : s.indices 0<1048576
  · simp [execute,step,policyProgram,policyState,initialDepth,hp,hn,Halted]
  · simp [execute,step,policyProgram,policyState,initialDepth,hp,hn,Halted]

theorem index_frame (s : MachineState) (i : ℕ) (h799 : i≠107799) (h800 : i≠107800) :
    (policyState s).indices i=s.indices i := by
  simp [policyState,h799,h800]

theorem seed_facts {n : ℕ} {s : MachineState} {A Xold Yold : CMatrix n}
    (f : SeedFacts n s A Xold Yold) : SeedFacts n {policyState s with pc:=0} A Xold Yold := by
  apply SeedFacts.transfer (new:={policyState s with pc:=0}) f rfl _ rfl
  intro i hi
  have hSmall : i<107799 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  exact index_frame s i (by omega) (by omega)

theorem initial_m_policy (n : ℕ) :
    NLARootPhaseParameters.phaseM n (initialDepth n)=
      if n<1048576 then 1 else NLARootPhaseParameters.phaseM n 0 := by
  by_cases hn : n<1048576
  · rw [initialDepth,if_pos hn,if_pos hn]
    exact NLARootPhaseParameters.phaseM_terminal n 2 (by decide)
  · rw [initialDepth,if_neg hn,if_neg hn]

end NLARootInitialPhasePolicy
end
