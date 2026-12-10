module

public import SpectralRegularisation.Implementation.RootBatchGenuineNormalizedCofactorWork
public import SpectralRegularisation.Implementation.RootBatchReadOriginalTargetLabelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode
def normBasePort (left:Bool):ℕ:=if left then 184208 else 184207
def savedScalePort (left:Bool):ℕ:=if left then 184210 else 184209
def routeTargetNormArgs (side:Bool):List Assignment:=[.literal 184240 0,.literal 184241 2,.add 143000 (sourcePort side 177016) 184240,
  .mul 184242 184200 184241,.add 132699 (normBasePort side) 184242,.add (selectedPanel side) (sourcePort side 177018) 184240]
theorem target_norm_route (a:MachineState) (pc:a.pc=0) (side:Bool):
    let f:=run (routeTargetNormArgs side) a
    execute (program (routeTargetNormArgs side)) 6 a=some f ∧ Halted (program (routeTargetNormArgs side)) f ∧
    f.indices 143000=a.indices (sourcePort side 177016) ∧ f.indices 132699=a.indices (normBasePort side)+2*a.indices 184200 ∧
    f.indices (selectedPanel side)=a.indices (sourcePort side 177018) ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
    ∀ k,k≠143000 → k≠132699 → k≠selectedPanel side → (k<184240 ∨ 184242<k) → f.indices k=a.indices k:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct (routeTargetNormArgs side) a pc
  refine ⟨ex,hh,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
    | solve | cases side <;> simp [f,routeTargetNormArgs,run,applyAssignment,destination,value,selectedPanel,sourcePort,normBasePort,Nat.mul_comm]
    | intro k h1 h2 h3 h4;cases side <;> simp only [f,routeTargetNormArgs,run,applyAssignment,destination,value,selectedPanel] at * <;> repeat rw [Function.update_of_ne (by omega)]
def writeTargetScale (side:Bool):Program:=[.indexAdd 184240 (savedScalePort side) 143010 1,.write 184240 132605 2,.halt]
def scaleWordAddress (a:MachineState) (side:Bool):ℕ:=a.indices (savedScalePort side)+a.indices 143010
def scaleWritten (side:Bool) (a:MachineState):MachineState:={a with
  pc:=2
  indices:=Function.update a.indices 184240 (scaleWordAddress a side)
  memory:=Function.update a.memory (scaleWordAddress a side) (a.registers 132605)}
theorem write_target_scale (side:Bool) (a:MachineState) (pc:a.pc=0):
    let f:=scaleWritten side a
    execute (writeTargetScale side) 2 a=some f ∧ Halted (writeTargetScale side) f ∧ f.memory (scaleWordAddress a side)=a.registers 132605 ∧
    (∀ x,x≠scaleWordAddress a side → f.memory x=a.memory x) ∧ f.registers=a.registers ∧ ∀ k,k≠184240 → f.indices k=a.indices k:=by
  intro f;refine ⟨?_,rfl,by simp [f,scaleWritten],fun x ne=>by simp [f,scaleWritten,Function.update_of_ne ne],rfl,fun i ne=>by simp [f,scaleWritten,Function.update_of_ne ne]⟩
  simp [f,scaleWritten,writeTargetScale,execute,step,pc,scaleWordAddress]
end NLARootBatch.Packed
end
