module

public import SpectralRegularisation.Implementation.RootAssemblyRDirectoriesFromBatchWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeRootWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootIndividualReference
  NLARootLocalStagePotential NLARootOldPoleInitialRuntime NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeRoot

def routeSource : List Assignment := [.literal 181219 0,.add 91086 120001 181219,.add 91088 120002 181219,
  .add 91089 120003 181219,.add 91081 120004 181219]
def starterInput (s:MachineState):MachineState:={run routeSource s with pc:=0}
def startAtReference {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) := sequenceProgram (program routeSource) (initialRuntimeProgram sch)

theorem starter_routing (s:MachineState):
    let a:=starterInput s
    a.indices 91086=s.indices 120001 ∧ a.indices 91088=s.indices 120002 ∧ a.indices 91089=s.indices 120003 ∧
    a.indices 91081=s.indices 120004 ∧ a.indices 0=s.indices 0 ∧ a.indices 31=s.indices 31 ∧
    a.indices 91010=s.indices 91010 ∧ a.registers=s.registers ∧ a.memory=s.memory ∧
    (∀ k,k∉[181219,91086,91088,91089,91081] → a.indices k=s.indices k):=by
  intro a
  have fixed(k:ℕ)(h:k∉[181219,91086,91088,91089,91081]):a.indices k=s.indices k:=by
    change (run routeSource s).indices k=s.indices k
    apply run_index_outside
    intro v hv ne
    have mem:k∈routeSource.map destination:=List.mem_map.mpr ⟨v,hv,ne.symm⟩
    exact h (by simpa [routeSource,destination] using mem)
  refine ⟨?_,?_,?_,?_,fixed 0 (by decide),fixed 31 (by decide),fixed 91010 (by decide),run_reals _ _,run_memory _ _,fixed⟩
  all_goals simp [a,starterInput,routeSource,run,applyAssignment,destination,value]

theorem execute_starter_on_current {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s:MachineState}
    (stored:StoredRound p A base j s) (ctl:RoundControls p s) (pc:s.pc=0):
    ∃ t f,execute (startAtReference sch) t s=some f ∧ Halted (startAtReference sch) f ∧
      Result q R (starterInput s) f ∧ t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(p.n+1)^2+6 := by
  obtain ⟨_,_,materialized⟩:=stored.materialized
  have dim:=materialized.dimension
  let a:=starterInput s
  obtain ⟨B,X,W,N,nword,front,level,regs,_,_⟩:=starter_routing s
  have n:a.indices 0=p.n:=nword.trans dim
  obtain ⟨u,f,ex,hf,time,result⟩:=initialRuntimeProgram_correct sch hq a rfl
    (by rw [n];exact p.order) (by change 1≤(starterInput s).indices 91010;rw [level,ctl.level];exact p.level_positive)
    (by change 0<(starterInput s).registers 90000;rw [regs,ctl.delta];exact p.delta_positive)
    (by change 0<(starterInput s).registers 106180;rw [regs,ctl.radius];exact p.radius_positive)
    (by change (starterInput s).indices 91088+2*(a.indices 0*a.indices 0)≤(starterInput s).indices 31
        rw [X,front,n];simpa only [Nat.mul_assoc] using stored.live.right)
    (by change (starterInput s).indices 91089+2*(a.indices 0*a.indices 0)≤(starterInput s).indices 31
        rw [W,front,n];simpa only [Nat.mul_assoc] using stored.live.inverse)
    (by change (starterInput s).indices 91086+2*(a.indices 0*a.indices 0)≤(starterInput s).indices 31
        rw [B,front,n];simpa only [Nat.mul_assoc] using stored.live.current)
    (by change (starterInput s).indices 91081+2*a.indices 0≤(starterInput s).indices 31
        rw [N,front,n];exact stored.live.nodes)
  obtain ⟨route,hroute,_⟩:=program_correct routeSource s pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ route hroute ex,halted_sequence _ _ _ hf,result_pc_transfer result _,?_⟩
  rw [n] at time
  change 5+1+u≤_;omega
end NLARootBatch.ReferenceStarter
end
