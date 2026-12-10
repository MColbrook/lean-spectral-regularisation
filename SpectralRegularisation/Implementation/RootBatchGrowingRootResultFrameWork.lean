module

public import SpectralRegularisation.Implementation.RootBatchGrowingPencilMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLALocalIterationImplicitReference
def rootFront (entry n:ℕ):ℕ:=entry+146*(n+1)+2*n
theorem root_result_frame {n h lam K L R xp wp top:ℕ}{b f:MachineState}
    (abi:RootInputs n h lam K L R xp wp top b)
    (result:Result (NLARootAdoptionPrecisionProgram.prepared {b with pc:=0}) f):
    f.indices 96081=top+146*(n+1) ∧ f.indices 31=rootFront top n ∧
    (∀ x,x<top → f.memory x=b.memory x) ∧
    (∀ k,98012≤k → f.indices k=b.indices k) ∧ ∀ k,97090≤k → f.registers k=b.registers k:=by
  let a:=NLARootAdoptionPrecisionProgram.prepared {b with pc:=0}
  have size:order a=n:=abi.size
  have atFront:frontier a=top:=abi.front
  have addr:rootArena a=top+146*(n+1):=by
    change frontier a+2*(order a+1)+(10+67*2)*(order a+1)=_
    rw [atFront,size];ring
  have pos:f.indices 96081=top+146*(n+1):=result.nodes_pointer.trans addr
  refine ⟨pos,?_,?_,?_,?_⟩
  · have fr:=result.frontier;change f.indices 31=f.indices 96081+2*order a at fr
    rw [fr,size,pos];rfl
  · intro x hx;have e:=result.memory_prefix x (show x<frontier a by omega)
    exact e.trans (congrFun (NLARootAdoptionPrecisionProgram.prepared_memory _) x)
  · intro k hk;have e:=result.index_frame k (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
    apply e.trans
    change (NLARootAdoptionPrecisionProgram.doubleState (NLALocalIterationImplicitReference.prepared {b with pc:=0})).indices k=b.indices k
    rw [NLARootAdoptionPrecisionProgram.double_index_frame _ k (by omega)]
    change (run NLALocalIterationRootPrecisionProgram.assignments {b with pc:=0}).indices k=b.indices k
    exact NLALocalIterationRootPrecisionProgram.index_frame _ k (by omega) (Or.inr hk)
  · intro k hk;apply (result.real_frame k (by omega) (by omega)).trans
    exact congrFun (run_reals NLALocalIterationRootPrecisionProgram.assignments {b with pc:=0}) k
end NLARootBatch.Log.Pack
end
