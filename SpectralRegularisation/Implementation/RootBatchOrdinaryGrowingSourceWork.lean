module

public import SpectralRegularisation.Implementation.RootBatchActualLoggedReferenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24576
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ReferenceTransport NLARootBatch.FactoredPerturbation NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
def sourceAndSave:=sequenceProgram growingSourceProgram (program saveFactorPort)
structure OrdinaryGrowingSource {p:Parameters}{r l:ℕ}(D:SourceData p.n r l)(k bank:ℕ)(a:MachineState):Prop where
  ref:LoggedReference p k bank D.X₀ D.W₀ D.eigenvals a
  ranks:a.indices 181210=r ∧ a.indices 181211=l
  stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) (a.indices 120002) (a.indices 120003) a
  live:Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) 0 (a.indices 120002) (a.indices 120003) (a.indices 31)
  mat:D.B=logMatrix D.X₀ D.W₀ D.eigenvals k bank a.memory
theorem ordinary_growing_source {p:Parameters}{A base:CMatrix p.n}{j k bank:ℕ}{ref ready sel:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(a:MachineState)(pc:a.pc=0)
    (h:LoggedReference p k bank (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) a)(short:k+1≤p.n)(fuel:k≤T p):
    let M:=logMatrix (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) k bank a.memory
    ‖M‖≤2 → G0 p≤‖M.charpoly.discr‖ → (∀ i,((2:ℝ)^(NLARootBatch.ReferenceStarter.starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖M.charpoly.eval (physicalValues p.n ref i)‖) →
    ∃(t r l:ℕ)(f:MachineState)(D:SourceData p.n r l),execute sourceAndSave t a=some f ∧ Halted sourceAndSave f ∧
      t≤10000*(p.n+1)*(k+2)^2+15 ∧ 0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=M ∧ D.X₀=physicalX p.n ref ∧ D.W₀=physicalW p.n ref ∧
      D.eigenvals=physicalValues p.n ref ∧ D.H=H p ∧ OrdinaryGrowingSource D k bank f ∧ a.indices 31≤f.indices 31 ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x):=by
  intro M norm discr floors
  obtain ⟨t,r,l,b,D,go,hh,time,rp,rk,lp,lk,db,dx,dw,dl,dh,_,_,_,nums,_,core,_,coreLive,above,old⟩:=
    source_from_accepted_records obs flag a pc h.dim h.count h.records short fuel h.logLive h.nodeLive h.xLive h.yLive norm discr floors
  let c:={b with pc:=0}
  let f:=run saveFactorPort c
  obtain ⟨ex,stop,FP,mem,_,keep⟩:=save_factor_port c rfl
  let out:=relocateState growingSourceProgram.length f
  have fm:out.memory=b.memory:=mem
  have fr:out.indices 31=b.indices 31:=keep 31 (by decide) (by decide)
  have prior(x:ℕ)(hx:x<a.indices 31):out.memory x=a.memory x:=(congrFun fm x).trans (old x hx)
  have ctrl(v:ℕ)(hv:v∈growingReferencePorts):out.indices v=a.indices v:=by
    have rv:v≠4 ∧ v≠187610:=by simp only [growingReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hv;omega
    exact (keep v rv.1 rv.2).trans (growing_source_reference_ports go v hv)
  have grow:a.indices 31≤out.indices 31:=above.trans_eq fr.symm
  have view:LoggedReference p k bank D.X₀ D.W₀ D.eigenvals out:=by rw [dx,dw,dl];exact h.progress grow prior ctrl
  have Q:out.indices 181212=b.indices 181212:=keep 181212 (by decide) (by decide)
  have S:out.indices 181213=b.indices 181213:=keep 181213 (by decide) (by decide)
  have O:out.indices 187610=b.indices 17:=FP
  have store0:Stored D (out.indices 120004) (out.indices 181212) (out.indices 187610) (out.indices 181213) (out.indices 120002) (out.indices 120003) out:=by
    refine ⟨?_,?_,?_,?_,view.xview,view.wview⟩
    · rw [view.original];exact view.nodes
    · rw [fm,Q];exact nums.q
    · rw [fm,O];exact core
    · rw [fm,S];exact nums.left
  have bounds:Live p.n r l (out.indices 120004) (out.indices 181212) (out.indices 187610) (out.indices 181213) 0 (out.indices 120002) (out.indices 120003) (out.indices 31):=by
    refine ⟨?_,?_,?_,?_,?_,view.XLive,view.WLive⟩
    · rw [view.original];exact view.nodeLive
    · rw [fr,Q];exact nums.right_span
    · rw [fr,O];exact coreLive
    · rw [fr,S];exact nums.left_span
    · have:=view.nodeLive;omega
  have mat:D.B=logMatrix D.X₀ D.W₀ D.eigenvals k bank out.memory:=by
    rw [dx,dw,dl,log_matrix_before _ _ _ h.logLive prior];exact db
  have rr:out.indices 181210=r:=(keep 181210 (by decide) (by decide)).trans nums.right_rank
  have ll:out.indices 181211=l:=(keep 181211 (by decide) (by decide)).trans nums.left_rank
  exact ⟨_,r,l,out,D,execute_sequence growingSourceProgram (program saveFactorPort) _ _ _ _ _ go hh ex,halted_sequence _ _ _ stop,by change t+1+2≤_;omega,
    rp,rk,lp,lk,db,dx,dw,dl,dh,⟨view,⟨rr,ll⟩,store0,bounds,mat⟩,grow,prior⟩
end NLARootBatch.Log.Pack
end
