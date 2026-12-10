module

public import SpectralRegularisation.Implementation.RootBatchOriginalBasesBelowLogWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReservedLogExactBankWork
public import SpectralRegularisation.Implementation.RootBatchContinuingLogHeaderWork
public import SpectralRegularisation.Implementation.RootBatchSelectableLoggedInitializerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLALocalIterationStoredReference
open scoped Matrix.Norms.L2Operator
theorem selectable_log_with_base {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s ready selected:MachineState}
    (st:StoredRound p A base j s)(ctl:RoundControls p s)(pc:s.pc=0)(obs:RoundObservation p A base j s ready selected)(flag:selected.indices 114016=2):
    ∃(t G:ℕ)(f:MachineState)(D:SourceData p.n 1 1), execute (selectableLog sch) t s=some f ∧ Halted (selectableLog sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+134 ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q w p.n (s.indices 31) ∧ RoundControls p f ∧ f.indices 0=s.indices 0 ∧ s.indices 31≤f.indices 31 ∧
      (∀ i,i∈[120001,120002,120003,120004,118000] → f.indices i=s.indices i) ∧
      LoggedReference p 0 G (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) f ∧
      BasesBeforeLog p.n G f ∧ s.indices 31≤G ∧ NumeratorInputs D G f ∧ f.indices 31=recordBase p.n G (s.indices 107710+1) ∧
      D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧ D.eigenvals=physicalValues p.n s ∧ D.H=H p ∧
      D.B=logMatrix (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) 0 G f.memory ∧
      (∀i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖ ∧ (∀x,x<s.indices 31 → f.memory x=s.memory x):=by
  obtain ⟨u,G,b,D,ex,hb,cost,baseEq,cb,oldTop,old,ports,num,pos,nd,start,cnt,cap,front,room,dx,dw,dv,dh,matrix,floors,move,keep,disc⟩:=
    current_reserved_log_with_base sch hq st ctl pc obs flag
  let c:MachineState:={b with pc:=0}
  let out:=run selectableFirstLogPorts c
  have got:=program_correct selectableFirstLogPorts c rfl
  have regs : out.indices 131141=b.indices 120004 ∧ out.indices 180000=b.indices 130800 ∧
      out.indices 130803=b.indices 181212 ∧ out.indices 130804=b.indices 181213:=by
    simp [out,c,selectableFirstLogPorts,run,applyAssignment,destination,value,Function.update]
  have frame(i:ℕ)(hi:i∉[187618,131141,180000,130803,130804,0]):out.indices i=b.indices i:=by
    apply run_index_outside;intro a ha hEq;exact hi (by simpa [selectableFirstLogPorts,destination] using List.mem_map.mpr ⟨a,ha,hEq.symm⟩)
  have mem:out.memory=b.memory:=run_memory _ _
  have fMem(x:ℕ)(hx:x<s.indices 31):out.memory x=s.memory x:=(congrFun mem x).trans (old x hx)
  have ftop:out.indices 31=recordBase p.n G (s.indices 107710+1):=by rw [frame 31 (by decide),front,cap]
  have top1:recordBase p.n G 1≤out.indices 31:=by rw [ftop];unfold recordBase;gcongr;omega
  have Gtop:G≤out.indices 31:=by unfold recordBase at top1;omega
  have up:s.indices 31≤out.indices 31:=oldTop.trans Gtop
  have X0:out.indices 120002=s.indices 120002:=(frame _ (by decide)).trans (ports _ (by decide))
  have W0:out.indices 120003=s.indices 120003:=(frame _ (by decide)).trans (ports _ (by decide))
  have N0:out.indices 131141=s.indices 120004:=regs.1.trans (ports _ (by decide))
  have input:LoggedReference p 0 G (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) out:=by
    refine ⟨(frame _ (by decide)).trans nd,regs.2.1.trans nd,(frame _ (by decide)).trans cnt,(frame _ (by decide)).trans pos,
      (frame _ (by decide)).trans ((ports _ (by decide)).trans ctl.level),top1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [N0];exact st.live.nodes.trans up
    · rw [regs.2.2.1];have h:=num.right_span;simp only [Nat.mul_one] at h;exact h.trans Gtop
    · rw [regs.2.2.2];have h:=num.left_span;simp only [Nat.mul_one] at h;exact h.trans Gtop
    · rw [X0];exact st.live.right.trans up
    · rw [W0];exact st.live.inverse.trans up
    · rw [X0];exact square_before st.live.right fMem
    · rw [W0];exact square_before st.live.inverse fMem
    · rw [N0];exact nodes_before st.live.nodes fMem
    · rw [N0,frame _ (by decide),ports _ (by decide)]
  have raw:=num.transport (fun x hx=>congrFun mem x) (fun i hi=>frame i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega))
  have M:D.B=logMatrix (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) 0 G out.memory:=by
    rw [←dx,←dw,←dv,mem];simpa [logMatrix,currentMatrix] using matrix
  have regOut:out.registers=b.registers:=run_reals _ _
  have sout:RoundControls p out:=⟨(frame _ (by decide)).trans cb.level,(congrFun regOut _).trans cb.radius,
    (congrFun regOut _).trans cb.delta,(congrFun regOut _).trans cb.scanRadius,(congrFun regOut _).trans cb.threshold,(frame _ (by decide)).trans cb.allowance⟩
  have firstdim:out.indices 0=s.indices 0:=by
    change (run selectableFirstLogPorts c).indices 0=_
    simp [selectableFirstLogPorts,run,applyAssignment,destination,value,Function.update,c,nd,obs.dimension]
  have protectedIndices(i:ℕ)(hi:i∈[120001,120002,120003,120004,118000]):out.indices i=s.indices i:=
    (frame _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)).trans (ports i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega))
  refine ⟨_,G,_,D,execute_sequence (currentReservedLog sch) (program selectableFirstLogPorts) _ _ _ _ _ ex hb got.1,
    halted_sequence _ _ _ got.2.1,?_,baseEq,(by exact {sout with}),firstdim,up,protectedIndices,?_,?_,oldTop,?_,ftop,dx,dw,dv,dh,M,floors,move,keep,disc,fMem⟩
  · change u+1+6≤_;omega
  · exact {input with}
  · refine ⟨?_,?_,?_⟩
    · change out.indices 120002+2*p.n*p.n≤G;rw [X0];exact st.live.right.trans oldTop
    · change out.indices 120003+2*p.n*p.n≤G;rw [W0];exact st.live.inverse.trans oldTop
    · change out.indices 131141+2*p.n≤G;rw [N0];exact st.live.nodes.trans oldTop
  · exact {raw with}
end NLARootBatch.Log.Pack
end
