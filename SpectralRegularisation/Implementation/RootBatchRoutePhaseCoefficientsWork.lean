module

public import SpectralRegularisation.Implementation.RootBatchPhaseInputMemoryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseStateWork

@[expose] public section

/-! Route the concrete output pointers of the FFT characteristic-pair
program to the discriminant and weighted-phase caller. The reference
nodes, scalar radius and previously computed coefficient are retained
in the high bank preserved by the FFT routine. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAExponentialWeightCoefficientProgram

def phaseAssignments : List Assignment := [
  .literal 34004 0,.literal 34005 1,
  .add 34000 130800 34004,.add 34001 15 34004,.add 34002 17 34004,.add 34003 18 34004,
  .add 40400 130800 34005,.add 40401 130800 34005,.add 40402 130800 34004,
  .add 40404 15 34004,.add 40405 17 34004,.add 40406 131141 34004,.add 40500 130800 34004]
def loadPhaseReal : Program := [.copy 20 131140 1,.copy 21 131141 2,.copy 43 106180 3,.halt]
def loadPhaseInputs := sequenceProgram (program phaseAssignments) loadPhaseReal
def phaseRealResult (s : MachineState) : MachineState :=
  {s with pc:=3, registers:=Function.update (Function.update (Function.update s.registers 20 (s.registers 131140))
    21 (s.registers 131141)) 43 (s.registers 106180)}

theorem load_phase_inputs (a : MachineState) (pc : a.pc=0) (n : ℕ) (dim : a.indices 130800=n)
    (nodesLive : a.indices 131141+2*n≤a.indices 18)
    (pLive : a.indices 15+2*(n+1)≤a.indices 18) (qLive : a.indices 17+2*(n+1)≤a.indices 18) :
    ∃ f,execute loadPhaseInputs 17 a=some f ∧ Halted loadPhaseInputs f ∧
      PhaseInputs n (a.indices 15) (a.indices 17) (a.indices 131141) (a.indices 18) f ∧
      coefficientInput f=(⟨a.registers 131140,a.registers 131141⟩:ℂ) ∧ f.registers 43=a.registers 106180 ∧
      f.memory=a.memory ∧ (∀ i,40520 ≤ i→f.indices i=a.indices i) := by
  let m:=run phaseAssignments a
  let s:={m with pc:=0}
  have idx:=program_correct phaseAssignments a pc
  have real : execute loadPhaseReal 3 s=some (phaseRealResult s):=by simp [execute,step,loadPhaseReal,phaseRealResult,s]
  have done : Halted loadPhaseReal (phaseRealResult s):=rfl
  have ex:=execute_sequence (program phaseAssignments) loadPhaseReal a m (phaseRealResult s) 13 3 idx.1 idx.2.1 real
  have halted:=halted_sequence (program phaseAssignments) loadPhaseReal (phaseRealResult s) done
  have mem : m.memory=a.memory:=run_memory phaseAssignments a
  have re : m.registers=a.registers:=run_reals phaseAssignments a
  let f:=relocateState (program phaseAssignments).length (phaseRealResult s)
  have ps : PhaseInputs n (a.indices 15) (a.indices 17) (a.indices 131141) (a.indices 18) f:=by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,pLive,qLive,nodesLive⟩ <;>
      simp [f,relocateState,phaseRealResult,s,m,phaseAssignments,run,applyAssignment,destination,value,Function.update,dim]
  refine ⟨f,ex,halted,ps,?_,?_,mem,?_⟩
  · simp [f,relocateState,phaseRealResult,s,coefficientInput,re]
  · simp [f,relocateState,phaseRealResult,s,re]
  · intro i hi
    change m.indices i=a.indices i
    apply run_index_outside
    intro w hw
    have ne : i∉phaseAssignments.map destination:=by simp [phaseAssignments,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨w,hw,eq.symm⟩)

end NLARootBatch.Log
end
