module

public import SpectralRegularisation.Implementation.RootBatchConvertedGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLALocalIterationLowAdjointData NLALocalIterationLowAdjointExecution NLALocalIterationLowAdjointProgram
  NLAFFTClientCauchyDenseCanonicalData

def adjointArgs:List Assignment:=[.literal 184110 0,.literal 184111 2,
  .add 119050 184100 184110,.add 119051 184101 184110,.add 119052 184102 184110,
  .mul 184112 184101 184111,.add 119053 31 184112,.mul 184113 184100 184111,
  .add 184103 119053 184113,.add 119054 184103 184110,.mul 184114 184113 184101,.add 184104 184103 184114]
def adjointFinish:List Assignment:=[.literal 184110 0,.add 31 184104 184110]
def freshAdjoint:Program:=sequenceProgram (sequenceProgram (program adjointArgs) adjointProgram) (program adjointFinish)
def adjointDest (f rows cols:ℕ):ℕ:=f+2*cols+2*rows
def adjointEnd (f rows cols:ℕ):ℕ:=adjointDest f rows cols+2*rows*cols

theorem adjoint_allocation (s:MachineState):
    let n:=s.indices 184100
    let m:=s.indices 184101
    let F:=s.indices 31
    let f:=run adjointArgs s
    Inputs n m (s.indices 184102) (F+2*m) (adjointDest F n m) f ∧
      f.indices 184103=adjointDest F n m ∧ f.indices 184104=adjointEnd F n m ∧
      (∀ k,k∉adjointArgs.map destination → f.indices k=s.indices k):=by
  intro n m F f
  have outputs:=(show Inputs n m (s.indices 184102) (F+2*m) (adjointDest F n m) f from by
    constructor <;> simp [n,m,F,f,adjointArgs,adjointDest,run,applyAssignment,destination,value,Function.update,Nat.mul_comm])
  refine ⟨outputs,?_,?_,?_⟩
  · simp [f,F,n,m,adjointArgs,adjointDest,run,applyAssignment,destination,value,Function.update,Nat.mul_comm]
  · simp [f,F,n,m,adjointArgs,adjointEnd,adjointDest,run,applyAssignment,destination,value,Function.update,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · intro k hk;apply run_index_outside;intro x hx eq;exact hk (List.mem_map.mpr ⟨x,hx,eq.symm⟩)

theorem fresh_adjoint (s:MachineState) (pc:s.pc=0)
    (span:s.indices 184102+2*(s.indices 184100*s.indices 184101)≤s.indices 31):
    let rows:=s.indices 184100
    let cols:=s.indices 184101
    let F:=s.indices 31
    ∃ t f,execute freshAdjoint t s=some f ∧ Halted freshAdjoint f ∧
      t≤clock rows cols+16 ∧ f.indices 184103=adjointDest F rows cols ∧ f.indices 31=adjointEnd F rows cols ∧
      rawMatrix f.memory (f.indices 184103) cols rows=(rawMatrix s.memory (s.indices 184102) rows cols)ᴴ ∧
      (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ k,120000≤k → k∉adjointArgs.map destination → f.indices k=s.indices k):=by
  intro rows cols F
  let a:=run adjointArgs s
  let a0:MachineState:={a with pc:=0}
  obtain ⟨hi,addr,top,other⟩:=adjoint_allocation s
  have go:=program_correct adjointArgs s pc
  obtain ⟨v,g,step,hg,time,res⟩:=adjointProgram_correct rows cols (s.indices 184102) (F+2*cols)
    (adjointDest F rows cols) a0 rfl (by exact {hi with}) (by change s.indices 184102+2*(s.indices 184100*s.indices 184101)+2*s.indices 184101≤s.indices 31+2*s.indices 184101;omega) (by rfl)
  have nat(k:ℕ)(hk:120000≤k):g.indices k=a.indices k:=res.indices _ (by unfold Outside;omega)
  let mid:=relocateState (program adjointArgs).length g
  let b:MachineState:={mid with pc:=0}
  let f:=run adjointFinish b
  have fin:=program_correct adjointFinish b rfl
  have output:f.indices 184103=adjointDest F rows cols:=by
    change (run adjointFinish b).indices 184103=_
    have row:b.indices 184103=adjointDest F rows cols:=(nat _ (by decide)).trans addr
    simpa [adjointFinish,run,applyAssignment,destination,value,Function.update] using row
  have endPtr:f.indices 31=adjointEnd F rows cols:=by
    have row:b.indices 184104=adjointEnd F rows cols:=(nat _ (by decide)).trans top
    simpa [f,adjointFinish,run,applyAssignment,destination,value,Function.update] using row
  have fmem:f.memory=g.memory:=run_memory _ _
  have smem:a0.memory=s.memory:=run_memory _ _
  have first:=execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 step
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first (halted_sequence _ _ _ hg) fin.1,halted_sequence _ _ _ fin.2.1,?_,output,endPtr,?_,?_,?_⟩
  · change 12+1+v+1+2≤_;omega
  · change rawMatrix f.memory (f.indices 184103) cols rows=_;rw [output,fmem]
    ext i j
    simpa [rawMatrix,Matrix.conjTranspose_apply,smem,Nat.mul_comm] using res.words i j
  · intro z hz;change f.memory z=s.memory z;rw [fmem,res.memory z (Or.inl (by omega)) (Or.inl (by unfold adjointDest;omega)),smem]
  · intro k big outside
    change f.indices k=s.indices k
    have notZero:k≠184110:=by intro e;subst k;exact outside (by decide)
    have use:f.indices k=b.indices k:=by apply run_index_outside;intro x hx;simpa [adjointFinish] using (show k≠destination x from by simp [adjointFinish] at hx;rcases hx with rfl|rfl <;> simp [destination] <;> omega)
    exact use.trans ((nat _ big).trans (other k outside))
end NLARootBatch.FactoredPerturbation
end
