module

public import SpectralRegularisation.Implementation.RootBatchPairFromGenuineSourceWork
public import SpectralRegularisation.Implementation.RootGeneralCandidatePairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLANaturalIndexCode
def captureArgs : List Assignment := [.literal 187189 0,.add 187200 0 187189,.add 187201 2 187189,.add 187202 3 187189,
 .add 187170 120004 187189,.add 187171 181212 187189,.add 187172 19 187189,.add 113711 15 187189,.add 113712 16 187189,
 .add 181210 2 187189,.add 181211 3 187189,.add 31 17 187189]
structure CapturedCofactorRegisters (a f:MachineState):Prop where
  n:f.indices 187200=a.indices 0
  r:f.indices 187201=a.indices 2
  s:f.indices 187202=a.indices 3
  poles:f.indices 187170=a.indices 120004
  q:f.indices 187171=a.indices 181212
  sh:f.indices 187172=a.indices 19
  right:f.indices 113711=a.indices 15
  left:f.indices 113712=a.indices 16
  widthR:f.indices 181210=a.indices 2
  widthL:f.indices 181211=a.indices 3
  frontier:f.indices 31=a.indices 17
  queries:f.indices 113707=a.indices 113707
theorem capture_cofactor_registers (a:MachineState) (pc:a.pc=0):∃ f, execute (program captureArgs) 12 a=some f ∧ Halted (program captureArgs) f ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ CapturedCofactorRegisters a f ∧
    ∀ k,k∉[187189,187200,187201,187202,187170,187171,187172,113711,113712,181210,181211,31] → f.indices k=a.indices k:=by
  let f:=run captureArgs a
  obtain ⟨go,h,_⟩:=program_correct captureArgs a pc
  refine ⟨f,go,h,run_memory _ _,run_reals _ _,?_,?_⟩
  · constructor <;> simp [f,captureArgs,run,applyAssignment,value,destination]
  · intro k skip
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    rcases skip with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩
    simp [f,captureArgs,run,applyAssignment,value,destination,Function.update_of_ne a1,Function.update_of_ne a2,
      Function.update_of_ne a3,Function.update_of_ne a4,Function.update_of_ne a5,Function.update_of_ne a6,
      Function.update_of_ne a7,Function.update_of_ne a8,Function.update_of_ne a9,Function.update_of_ne a10,
      Function.update_of_ne a11,Function.update_of_ne a12]
end NLARootBatch.Pairing
end
