module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryDecoderWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def saveGroupField (port : ℕ) : List Assignment := [.literal 181223 0,.add port 1 181223]
def directoryFieldTo (offset port : ℕ) := sequenceProgram (decodeDirectoryField offset) (program (saveGroupField port))
structure FieldSaved (a f : MachineState) (port value : ℕ) : Prop where
  word : f.indices port=value
  memory : f.memory=a.memory
  ports : ∀ k, 5≤k → k≠181221 → k≠181222 → k≠181223 → k≠port → f.indices k=a.indices k
  reals : ∀ k, 4≤k → f.registers k=a.registers k

theorem save_directory_field (offset port z : ℕ) (a : MachineState) (pc : a.pc=0)
    (word : a.memory (a.indices 180013+5*a.indices 181220+offset)=(z:ℝ)) :
    ∃ t f, execute (directoryFieldTo offset port) t a=some f ∧ Halted (directoryFieldTo offset port) f ∧
      FieldSaved a f port z ∧ t≤19+11*Nat.clog 2 (z+1) := by
  obtain ⟨u,h,eh,hh,v,mem,ix,reg,cost⟩:=decode_directory_field offset z a pc word
  let g:MachineState:={h with pc:=0}
  have p:=program_correct (saveGroupField port) g rfl
  let f:=run (saveGroupField port) g
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eh hh p.1,halted_sequence _ _ _ p.2.1,
    ⟨?_,(run_memory _ _).trans mem,?_,?_⟩,?_⟩
  · change f.indices port=z
    simp [f,g,saveGroupField,run,applyAssignment,destination,value,v]
  · intro k large n₁ n₂ n₃ ne
    have same : f.indices k=h.indices k := by
      simp [f,g,saveGroupField,run,applyAssignment,destination,value,Function.update_apply,n₃,ne]
    exact same.trans (ix k large n₁ n₂)
  · intro k large;exact (congrFun (run_reals (saveGroupField port) g) k).trans (reg k large)
  · change u+1+2≤_;omega

def groupAddress : List Assignment := [.literal 181224 5,.mul 181224 181224 181220,.add 133005 180013 181224]
theorem group_address (a : MachineState) :
    let g:=run groupAddress a
    g.indices 133005=a.indices 180013+5*a.indices 181220 ∧ g.memory=a.memory ∧ g.registers=a.registers ∧
    ∀ k, k≠181224 → k≠133005 → g.indices k=a.indices k := by
  dsimp only
  refine ⟨?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [groupAddress,run,applyAssignment,destination,value]
  · intro k x y; simp [groupAddress,run,applyAssignment,destination,value,Function.update_apply,x,y]
end NLARootBatch.ReferenceTransport
end
