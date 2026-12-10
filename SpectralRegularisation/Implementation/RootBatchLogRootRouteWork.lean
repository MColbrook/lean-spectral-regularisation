module

public import SpectralRegularisation.Implementation.RootBatchPencilReadyFromLogWork
public import SpectralRegularisation.Implementation.RootAdoptionRootExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log
def rootFromPencilArgs : List Assignment:=[.literal 3 0,.add 0 50100 3,.add 1 50101 3,.add 15 50102 3,.add 16 50103 3,
  .add 17 50104 3,.add 18 50105 3,.add 19 120002 3,.add 20 120003 3,.add 31 50108 3]
structure RootInputs (n h lam K L R X W B:ℕ) (a:MachineState):Prop where
  size:a.indices 0=n
  width:a.indices 1=h
  nodes:a.indices 15=lam
  core:a.indices 16=K
  left:a.indices 17=L
  right:a.indices 18=R
  x:a.indices 19=X
  w:a.indices 20=W
  front:a.indices 31=B
theorem route_growing_pencil {n h lam K L R x y top:ℕ} (a:MachineState) (pc:a.pc=0)
    (ports:PencilPorts n h lam K L R x y top a):
    ∃ b,execute (program rootFromPencilArgs) 10 a=some b ∧ Halted (program rootFromPencilArgs) b ∧
      b.memory=a.memory ∧ b.registers=a.registers ∧
      RootInputs n h lam K L R (a.indices 120002) (a.indices 120003) top b ∧
      ∀ k,31<k → b.indices k=a.indices k:=by
  let b:=run rootFromPencilArgs a
  obtain ⟨ex,h,_⟩:=program_correct rootFromPencilArgs a pc
  refine ⟨b,ex,h,run_memory _ _,run_reals _ _,?_,?_⟩
  · constructor <;> simp [b,rootFromPencilArgs,run,applyAssignment,value,destination,ports.dim,ports.rank,ports.node,ports.weight,ports.left,ports.right,ports.arena]
  · intro k hk;apply run_index_outside;intro w hw hin
    have no:k∉rootFromPencilArgs.map destination:=by simp [rootFromPencilArgs,destination];omega
    exact no (List.mem_map.mpr ⟨w,hw,hin.symm⟩)
end NLARootBatch.Log.Pack
end
