module

public import SpectralRegularisation.Implementation.RootBatchCofactorFromRestoredRootsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLALocalIterationImplicitReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
def growingCandidates:=sequenceProgram growingRoot restoringCofactors
theorem growing_roots_and_candidates {p:Parameters}{k r l B:ℕ}(a:MachineState)(pc:a.pc=0)(D:SourceData p.n r l)
    (dim:a.indices 130800=p.n)(cnt:a.indices 130802=k)(bank:a.indices 131202=B)(hL:a.indices 91010=p.L)(dh:D.H=H p)
    (live:recordBase p.n B (k+1)≤a.indices 31)(nodes:a.indices 131141+2*p.n≤a.indices 31)
    (xvec:a.indices 130803+2*p.n≤a.indices 31)(yvec:a.indices 130804+2*p.n≤a.indices 31)
    (xspan:a.indices 120002+2*p.n*p.n≤a.indices 31)(wspan:a.indices 120003+2*p.n*p.n≤a.indices 31)
    (xword:NLALocalIterationStoredReference.squareWords p.n (a.indices 120002) a.memory=D.X₀)
    (wword:NLALocalIterationStoredReference.squareWords p.n (a.indices 120003) a.memory=D.W₀)
    (poles:lambdaVector p.n (a.indices 131141) a.memory=D.eigenvals)
    (matrix:D.B=D.X₀*(Matrix.diagonal D.eigenvals+∑ j:Fin (k+1),coord (ledgerTerms (storedTerm p.n B a.memory) (recordBase p.n B 1) k a.memory j))*D.W₀)
    (inv:D.W₀*D.X₀=1)(norm:‖D.B‖≤2)(oldnorm:∀i,‖D.eigenvals i‖≤2)
    (n0:a.indices 180000=p.n)(r0:a.indices 181210=r)(l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) (a.indices 120002) (a.indices 120003) a)
    (spans:Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) 0 (a.indices 120002) (a.indices 120003) (a.indices 31)):

    let arena:=arenaOf _ _ _ _ live
    ∃ (t:ℕ)(f entry:MachineState)(D':SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D' z),
      execute growingCandidates t a=some f ∧ Halted growingCandidates f ∧
      (t:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {entry with pc:=0}+
        (fastCofactorClock p.n r l (arena.R+2*p.n*(k+1)+146*(p.n+1)):ℝ)+5 ∧
      D'.B=D.B ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀ ∧ D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧ D'.H=D.H ∧
      CallSource D' z f ∧ AbsoluteAdjugateSources D' z pick f ∧ a.indices 31≤f.indices 31 ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D'.μ i‖≤eta p*(D'.H⁻¹)^(100*p.n)) ∧ (∀i,‖z i-D'.μ i‖≤D'.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D'.eigenvals j:=by
  intro arena
  obtain ⟨t,b,e,D',go,stop,time,abi,db,dx,dw,de,dq,df,ds,dh',older,ports,nodeRoom,front,fine⟩:=
    fresh_roots_with_memory a pc D dim cnt bank hL dh live nodes xvec yvec xspan wspan xword wword poles matrix inv norm oldnorm
  let c:={b with pc:=0}
  have top:a.indices 31≤arena.R+2*p.n*(k+1):=by
    rw [pencil_workspace p.n (k+1) B _ live];omega
  have rootloc:b.indices 96081=arena.R+2*p.n*(k+1)+146*(p.n+1):=by
    change b.indices 31=arena.R+2*p.n*(k+1)+146*(p.n+1)+2*p.n at front;omega
  have grow:a.indices 31≤b.indices 31:=by change b.indices 31=arena.R+2*p.n*(k+1)+146*(p.n+1)+2*p.n at front;omega
  obtain ⟨v,f,pick,run,hh,cap,cc,adj,survive,oldFrame,inj,near,away⟩:=cofactor_after_root D D' a c rfl n0 r0 l0 stored spans
    ⟨de,dq,df,ds,dx,dw⟩ ports grow older nodeRoom.le fine
  have cap':v≤fastCofactorClock p.n r l (arena.R+2*p.n*(k+1)+146*(p.n+1))+4:=by
    change v≤fastCofactorClock p.n r l (b.indices 96081)+4 at cap;simpa [rootloc] using cap
  refine ⟨_,_,e,D',_,pick,execute_sequence growingRoot restoringCofactors _ _ _ _ _ go stop run,halted_sequence _ _ _ hh,?_,
    db,dx,dw,de,dq,df,ds,dh',relocateCallSource cc _,relocateAdjSources adj _,grow.trans survive,
    fun x hx=>(oldFrame x (lt_of_lt_of_le hx grow)).trans (older x hx),inj,fine,near,away⟩
  have hcap:((v:ℕ):ℝ)≤(fastCofactorClock p.n r l (arena.R+2*p.n*(k+1)+146*(p.n+1)):ℝ)+4:=by exact_mod_cast cap'
  change (t:ℝ)≤((18+1+(factorsClock arena+11)+3+12:ℕ):ℝ)+NLARootAdoptionRoot.timeBudget {e with pc:=0} at time
  change ((t+1+v:ℕ):ℝ)≤_
  calc
    _ = (t:ℝ)+(v:ℝ)+1 := by push_cast;ring
    _ ≤ _ := by linarith only [time,hcap]
end NLARootBatch.Log.Pack
end
