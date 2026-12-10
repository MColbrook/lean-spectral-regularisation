module

public import SpectralRegularisation.Implementation.RootBatchOriginalLogAndStagingWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSelectableLogExactBankWork
public import SpectralRegularisation.Implementation.RootBatchOriginalBasesBelowLogWork
public import SpectralRegularisation.Implementation.RootBatchReserveStagingAndOrderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLALocalIterationStoredReference
open scoped Matrix.Norms.L2Operator
theorem staged_log_with_base {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s ready selected:MachineState}
    (st:StoredRound p A base j s)(ctl:RoundControls p s)(pc:s.pc=0)(obs:RoundObservation p A base j s ready selected)(flag:selected.indices 114016=2):
    ∃(t G:ℕ)(f:MachineState)(D:SourceData p.n 1 1), execute (startLogWithStaging sch) t s=some f ∧ Halted (startLogWithStaging sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+144 ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q w p.n (s.indices 31) ∧ RoundControls p f ∧ f.indices 0=s.indices 0 ∧ s.indices 31≤f.indices 31 ∧
      (∀ i,i∈[120001,120002,120003,120004,118000] → f.indices i=s.indices i) ∧
      LoggedReference p 0 G (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) f ∧
      BasesBeforeLog p.n G f ∧ s.indices 31≤G ∧ NumeratorInputs D G f ∧ OldNumeratorBuffer p.n f ∧ f.indices 187300=recordBase p.n G (s.indices 107710+1) ∧ f.indices 187303=f.indices 31 ∧ f.indices 31=recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n) ∧
      D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧ D.eigenvals=physicalValues p.n s ∧ D.H=H p ∧
      D.B=logMatrix (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) 0 G f.memory ∧
      (∀i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖ ∧ (∀x,x<s.indices 31 → f.memory x=s.memory x):=by
  obtain ⟨u,G,h,D,go,stop,time,baseEq,ctrl,order0,up,ports,log,bases,above,num,cap,x,w,z,H,mat,floors,move,retained,disc,mem⟩:=
    selectable_log_with_base sch hq st ctl pc obs flag
  let a:MachineState:={h with pc:=0}
  obtain ⟨b,ea,hb,start,buf,top,bankMemory,realWord,N,unchanged⟩:=reserve_original_staging_arrays a rfl (order0.trans obs.dimension)
  let f:=relocateState (selectableLog sch).length b
  have grow:h.indices 31≤f.indices 31:=by change h.indices 31≤b.indices 31;rw [top];change h.indices 31≤h.indices 31+_;omega
  have keep(i:ℕ)(hi : 5 < i)(unchangedAt : i ∉ [31,187300,187301,187302,187303]):f.indices i=h.indices i:=unchanged i hi unchangedAt
  have words:f.memory=h.memory:=bankMemory
  have re:f.registers=h.registers:=realWord
  have bb:OldNumeratorBuffer p.n f:=⟨buf.order,buf.split,buf.cutoff⟩
  have ip(i:ℕ)(hi:i∈[120001,120002,120003,120004,118000]):f.indices i=s.indices i:=
    (keep _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)).trans (ports _ hi)
  have book:LoggedReference p 0 G (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) f:=
    log.progress grow (fun i _=>congrFun words i) (fun i hi=>keep i
      (by simp only [growingReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [growingReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega))
  have raw:NumeratorInputs D G f:=num.transport (fun i _=>congrFun words i) (fun i hi=>keep i
    (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega))
  refine ⟨_,G,f,D,execute_sequence (selectableLog sch) (program reserveNArgs) s h b u 9 go stop ea,halted_sequence _ _ _ hb,by omega,baseEq,
    ⟨(keep _ (by decide) (by decide)).trans ctrl.level,(congrFun re _).trans ctrl.radius,(congrFun re _).trans ctrl.delta,
      (congrFun re _).trans ctrl.scanRadius,(congrFun re _).trans ctrl.threshold,(keep _ (by decide) (by decide)).trans ctrl.allowance⟩,
    N.trans order0,up.trans grow,ip,book,⟨?_,?_,?_⟩,above,raw,bb,start.trans cap,?_,top.trans (by rw [show a.indices 31=h.indices 31 from rfl,cap]),
    x,w,z,H,?_,floors,move,retained,disc,fun t ht=>(congrFun words t).trans (mem t ht)⟩
  · rw [keep _ (by decide) (by decide)];exact bases.right
  · rw [keep _ (by decide) (by decide)];exact bases.left
  · rw [keep _ (by decide) (by decide)];exact bases.nodes
  · change b.indices 187303=b.indices 31;rw [buf.cutoff,buf.split,start,top];ring
  · rw [words];exact mat
end NLARootBatch.Log.Pack
end
