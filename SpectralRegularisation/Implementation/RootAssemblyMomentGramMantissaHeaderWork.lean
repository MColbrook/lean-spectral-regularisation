module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheRetainWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignQuantArrayWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
def mantissaPort (side:Bool):ℕ:=if side then 187461 else 187460
def gramIntegerArgs (side:Bool):List Assignment:=[.literal 187469 0,.literal 187468 2,.sub 187467 180000 185150,
 .mul 131070 187467 187467,.mul 131070 187468 131070,.add 131071 (gramResultPort side) 187469,
 .literal 131072 1,.add 131073 31 187469,.literal 131074 0,.add 131012 132702 187469,
 .add (mantissaPort side) 31 187469,.add 31 31 131070]
def gramIntegerReals:Program:=[.literal 187469 32 1,.mul 131027 187469 132730 2,.copy 131028 132731 3,.copy 131029 132732 4,.halt]
def gramIntegerHeader (side:Bool):=sequenceProgram (program (gramIntegerArgs side)) gramIntegerReals
def gramIntegerRealState (c:MachineState):MachineState:=
  let r0:=Function.update c.registers 187469 32
  let r1:=Function.update r0 131027 (32*c.registers 132730)
  let r2:=Function.update r1 131028 (c.registers 132731)
  {c with pc:=4,registers:=Function.update r2 131029 (c.registers 132732)}
theorem gram_integer_header (side:Bool) (s:MachineState) (pc:s.pc=0):
    ∃ f,execute (gramIntegerHeader side) 17 s=some f ∧ Halted (gramIntegerHeader side) f ∧
      f.indices 131070=2*((s.indices 180000-s.indices 185150)*(s.indices 180000-s.indices 185150)) ∧
      f.indices 131071=s.indices (gramResultPort side) ∧ f.indices 131072=1 ∧ f.indices 131073=s.indices 31 ∧
      f.indices 131074=0 ∧ f.indices 131012=s.indices 132702 ∧ f.indices (mantissaPort side)=s.indices 31 ∧
      f.indices 31=s.indices 31+f.indices 131070 ∧ f.registers 131027=32*s.registers 132730 ∧
      f.registers 131028=s.registers 132731 ∧ f.registers 131029=s.registers 132732 ∧ f.memory=s.memory ∧
      (∀ i,i∉(gramIntegerArgs side).map destination → f.indices i=s.indices i) ∧
      (∀ i,i∉[187469,131027,131028,131029] → f.registers i=s.registers i):=by
  obtain ⟨first,h1,_⟩:=program_correct (gramIntegerArgs side) s pc
  let c:MachineState:={run (gramIntegerArgs side) s with pc:=0}
  have second:execute gramIntegerReals 4 c=some (gramIntegerRealState c):=by simp [execute,step,gramIntegerReals,gramIntegerRealState,c]
  have h2:Halted gramIntegerReals (gramIntegerRealState c):=rfl
  let f:=relocateState (program (gramIntegerArgs side)).length (gramIntegerRealState c)
  have regs(i:ℕ):(run (gramIntegerArgs side) s).registers i=s.registers i:=congrFun (run_reals _ _) i
  have state:f.indices=c.indices:=rfl
  have mem:f.memory=s.memory:=run_memory _ _
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ first h1 second,halted_sequence _ _ _ h2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,mem,?_,?_⟩
  all_goals try (solve | cases side <;>simp [f,relocateState,gramIntegerRealState,c,run,gramIntegerArgs,mantissaPort,gramResultPort,applyAssignment,destination,value])
  · intro i hi;change (run (gramIntegerArgs side) s).indices i=s.indices i
    apply run_index_outside;intro z hz eq;exact hi (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  · intro i hi;change (gramIntegerRealState c).registers i=s.registers i
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    rcases hi with ⟨h0,h1,h2,h3⟩
    simp [c,gramIntegerRealState,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,regs]
end NLARootBatch.MomentConstruction
end
