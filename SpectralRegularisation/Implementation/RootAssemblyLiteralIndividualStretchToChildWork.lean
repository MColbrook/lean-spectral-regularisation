module

public import SpectralRegularisation.Implementation.RootAssemblyIndividualStretchToChildWork
public import SpectralRegularisation.Implementation.RootIndividualRoundFirstEntryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallEndpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootAssemblyChildReceiver
  NLARootLocalStagePotential NLARootGeneralGenerator NLABalancedRecoveryStageSequence NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] firstRoundEntry scanAfterStretch individualStretch roundPacket
  NLARootLiteralFirstSelection.program

/-- Executions of a first routine, entry and final routine compose; their final
index, register and memory arrays are the physical arrays of the last routine. -/
theorem join_return_arrays (first entry body:Program) (a b c:ℕ) (input x y z:MachineState)
    (ea:execute first a input=some x) (ha:Halted first x)
    (eb:execute entry b {x with pc:=0}=some y) (hb:Halted entry y)
    (ec:execute body c {y with pc:=0}=some z) (hc:Halted body z):
    ∃ f,execute (sequenceProgram first (sequenceProgram entry body)) (a+1+(b+1+c)) input=some f ∧
      Halted (sequenceProgram first (sequenceProgram entry body)) f ∧
      f.indices=z.indices ∧ f.registers=z.registers ∧ f.memory=z.memory := by
  have middle:=execute_sequence entry body {x with pc:=0} y z b c eb hb ec
  have hm:=halted_sequence entry body z hc
  exact ⟨_,execute_sequence first (sequenceProgram entry body) input x _ a _ ea ha middle,halted_sequence _ _ _ hm,rfl,rfl,rfl⟩

theorem scan_suffix_halted {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (be:UniformBackend)
    (z:MachineState) (h:Halted secondSelector z):
    Halted (scanAfterStretch sch be) (relocateState (individualStretch sch be).length z):=by
  unfold scanAfterStretch
  exact halted_sequence (individualStretch sch be) secondSelector z h

theorem parent_after_relocation {n m u:ℕ} {s p:MachineState} (h:ParentData n m s p):
    ParentData n m (relocateState u s) p:=h

theorem placement_after_relocation {n u:ℕ} {p o:MachineState} (h:OrderedPlacement n p o):
    OrderedPlacement n p (relocateState u o):=⟨h.addresses,h.spans,h.ordered⟩

theorem join_packet_runs (first entry scans packet:Program) (n i u t:ℕ) (input dir b raw:MachineState) (δ:ℝ)
    (ed:execute first i input=some dir) (hr:Halted first dir)
    (eb:execute entry u {dir with pc:=0}=some b) (hb:Halted entry b)
    (ef:execute scans t {b with pc:=0}=some raw) (hf:Halted scans raw) (stop:raw.indices 114016≠1)
    (step:raw.indices 114016=0 → 0<raw.indices 114013 → ∃ (w m:ℕ) (p o:MachineState),
      execute packet w {raw with pc:=0}=some o ∧ Halted packet o ∧ w≤2250*(n+1)^3 ∧
      m+raw.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ (n-m)^1000≤n^947 ∧
      o.indices 150083=n-m ∧ ParentData n m raw p ∧ OrderedPlacement n p o ∧ p.registers 90000=δ ∧
      Receiver n m p o ∧ ‖childMatrix n m p‖≤1):
    let body:=sequenceProgram first (sequenceProgram entry scans)
    ∃ (ticks:ℕ) (observed:MachineState),execute body ticks input=some observed ∧ Halted body observed ∧ observed.indices 114016≠1 ∧
      (observed.indices 114016=0 → 0<observed.indices 114013 →
        ∃ (w m:ℕ) (p o:MachineState),execute (sequenceProgram body packet) (ticks+1+w) input=some o ∧ Halted (sequenceProgram body packet) o ∧
        w≤2250*(n+1)^3 ∧ m+observed.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ (n-m)^1000≤n^947 ∧ o.indices 150083=n-m ∧
        ParentData n m observed p ∧ OrderedPlacement n p o ∧ p.registers 90000=δ ∧ Receiver n m p o ∧ ‖childMatrix n m p‖≤1):=by
  intro body
  let finish:=relocateState first.length (relocateState entry.length raw)
  have middle:=execute_sequence entry scans {dir with pc:=0} b raw u t eb hb ef
  have hm:=halted_sequence entry scans raw hf
  have scan:execute body _ input=some finish:=execute_sequence first (sequenceProgram entry scans) input dir _ i _ ed hr middle
  have hscan:Halted body finish:=halted_sequence _ _ _ hm
  refine ⟨_,finish,scan,hscan,stop,?_⟩
  intro hit bad
  obtain ⟨w,m,p,o,ex,hx,cost,cm,pos,small,pow,dim,data,place,tol,recv,norm⟩:=step hit bad
  have full:=execute_sequence body packet input finish o _ w scan hscan ex
  exact ⟨w,m,p,_,full,halted_sequence _ _ _ hx,cost,cm,pos,small,pow,dim,
    parent_after_relocation (parent_after_relocation data),placement_after_relocation place,tol,recv.relocate _,norm⟩

theorem literal_individual_stretch_to_child :
    ∃ (seed first scanFull packetFull:Program) (K:ℝ),0<K ∧
    ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st it:ℕ) (sel dir:MachineState),
      execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some sel ∧
      execute first it (initialState n A δ)=some dir ∧ Halted first dir ∧
      (it:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
      (sel.indices 120190=1 →
        ∃ (ticks:ℕ) (observed:MachineState),
          execute scanFull ticks (initialState n A δ)=some observed ∧ Halted scanFull observed ∧ observed.indices 114016≠1 ∧
          (observed.indices 114016=0 → 0<observed.indices 114013 →
            ∃ (u m:ℕ) (parent packed:MachineState),
              execute packetFull (ticks+1+u) (initialState n A δ)=some packed ∧ Halted packetFull packed ∧
              u≤2250*(n+1)^3 ∧ m+observed.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ (n-m)^1000≤n^947 ∧
              packed.indices 150083=n-m ∧ ParentData n m observed parent ∧ OrderedPlacement n parent packed ∧
              parent.registers 90000=δ ∧ Receiver n m parent packed ∧ ‖childMatrix n m parent‖≤1)) :=by
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨seed,first,K,_,hK,all⟩:=NLARootFirstIndividualCall.exists_verified_literal_first_individual_call
  let entry:=firstRoundEntry sch be
  let scans:=scanAfterStretch sch be
  let body:=sequenceProgram first (sequenceProgram entry scans)
  refine ⟨seed,first,body,sequenceProgram body roundPacket,K,hK,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,it,dt,sel,dir,p,es,_,res,_,_,ed,hr,origin,_,cost⟩:=all n A δ hn hd hu hA
  have order:=res.parameter_n
  subst n
  refine ⟨st,st+1+(dt+1+0),sel,dir,es,ed,hr,cost,?_⟩
  intro flag
  have acc:accelerated p:=⟨by rw [res.parameter_depth];decide,
    (NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ origin flag).1⟩
  obtain ⟨u,b,eb,hb,stored,ctl,_⟩:=first_round_entry sch hq be adopt origin flag hA
  obtain ⟨t,k,v,last,r,f,_,cp,limit,ev,hv,obs,ef,stop,_⟩:=individual_stretch_to_child sch hq be adopt acc stored ctl
  refine join_packet_runs first entry scans roundPacket p.n _ u _ (initialState p.n A δ) dir b
    (relocateState (individualStretch sch be).length f) δ ed hr eb hb ef (scan_suffix_halted sch be f hv) stop ?_
  intro hit bad
  obtain ⟨w,packed,parent,m,ew,hw,cw,cm,pos,small,firstDepth,_,word,data,place,tol,recv,norm,_⟩:=
    current_recursive_packet obs cp.controls ev hv acc hit bad
  exact ⟨w,m,parent,packed,ew,hw,cw,cm,pos,small,firstDepth res.parameter_depth,
    word,parent_after_relocation data,place,tol.trans res.parameter_delta,recv,norm⟩
end NLARootIndividualReference
end
