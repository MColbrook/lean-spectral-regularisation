module

public import SpectralRegularisation.Implementation.RootTerminalPackedExecutionWork
public import SpectralRegularisation.Implementation.RootTerminalPhaseFrontiersWork
public import SpectralRegularisation.Implementation.RootTerminalPairFrontierWork
public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootTerminalDirection NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLARootIndividualCoordinateCall
  NLARootIndividualReference NLAExternalUniformMatrixBackend NLARootFirstIndividualUpdate
open scoped Matrix.Norms.L2Operator

def firstPackedEnd (q R n front : ℕ) :=
  let b:=NLARootFirstIndividualPencil.liveEnd n (directionEnd n front)+2*(n*n)
  singleEnd q R n (singleEnd q R n b)+2*n+2*n+4

theorem packed_input_clock {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (be : UniformBackend)
    (p : Parameters) {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {s input : MachineState} {t : ℕ}
    (h : Result p.n A0 δ seed p s) (flag : s.indices 120190=3)
    (run : execute (packedProgram sch be) t {s with pc:=0}=some input) (stop : Halted (packedProgram sch be) input) :
    input.indices 31=firstPackedEnd q R p.n (s.indices 31) ∧
    NLARootAdoptionRoot.timeBudget {input with pc:=0}=rootCharge p.n p.L (firstPackedEnd q R p.n (s.indices 31)) := by
  obtain ⟨u,dir,m,i,Ab,bud,z,eu,hu,cu,budget,d,level,df,mf,st,violate,ptr,cs,cword,scalar,ph,avoid,gain⟩:=source_phase_with_frontiers be p h flag
  have ref:=current_reference h.reference d
  have bs : m.indices 120001+2*(p.n*p.n)≤m.indices 31:=by rw [st.b];exact ref.b_span.trans st.grows
  have us : m.indices 110014+2*p.n≤m.indices 31:=by rw [st.u];exact (d.spans _ (by decide) (by decide)).trans st.grows
  have vs : m.indices 110015+2*p.n≤m.indices 31:=by rw [st.v];exact (d.spans _ (by decide) (by decide)).trans st.grows
  obtain ⟨v,b,ev,hv,cv,dim,bf,lo,mid,ending,mem,idx,reg,mb,me⟩:=NLARootTerminalMaterialize.pair_with_frontier sch hq m st.dimension bs us vs
  have grow : m.indices 31≤b.indices 31:=by omega
  have ix:=ptr 110012 (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨ls,rs,lword,rword,nz⟩:=physical_coordinates h d st ix cs cword ⟨grow,mem,idx,reg⟩
  let c:={b with pc:=0}
  obtain ⟨w,last,ew,hw,cw,cl⟩:=allocated_columns c rfl p.n dim (by have:=p.order;omega) ls rs nz
  have tr:=execute_sequence _ _ _ _ _ _ _ ev hv ew
  have hal:=halted_sequence (NLARootTerminalMaterialize.program sch) allocated last hw
  let out:=relocateState (sourceProgram be).length (relocateState (NLARootTerminalMaterialize.program sch).length last)
  have normEx : execute (normalizedProgram sch be) (u+1+(v+1+w)) {s with pc:=0}=some out:=execute_sequence _ _ _ _ _ _ _ eu hu tr
  have normH : Halted (normalizedProgram sch be) out:=halted_sequence _ _ _ hal
  let final:=relocateState (normalizedProgram sch be).length (packed last)
  have packEx:=pack_exec last
  have runAll : execute (packedProgram sch be) ((u+1+(v+1+w))+1+23) {s with pc:=0}=some final:=
    execute_sequence _ _ _ _ _ _ _ normEx normH packEx.1
  have done : Halted (packedProgram sch be) final:=halted_sequence _ _ _ packEx.2
  have same:=(DeterministicSpectralRegularisation.execute_halted_trace_unique _ _ _ _ _ _ run runAll stop done).2
  rw [same]
  obtain ⟨n0,width,_,_,_,_,_,_,_,_,endp,lev⟩:=packed_words last
  have top : final.indices 31=firstPackedEnd q R p.n (s.indices 31):=by
    change (packed last).indices 31=_
    rw [endp,cl.ending]
    change b.indices 31+2*p.n+2*p.n+4=_
    rw [bf,mf,df];rfl
  have lv : final.indices 91010=p.L:=by
    exact lev.trans ((cl.high _ (by decide) (Or.inl (by decide))).trans
      ((idx _ (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))).trans
        ((ptr _ (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))).trans level)))
  exact ⟨top,root_charge final p.n p.L _ (n0.trans cl.dim) width lv top⟩
end NLARootTerminalContinuation
end
