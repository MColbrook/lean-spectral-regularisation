module

public import SpectralRegularisation.Implementation.RootAssemblyPrivatizeOriginalTraceWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralIndividualStretchToChildWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootAssemblyChildReceiver
  NLARootLocalStagePotential NLARootGeneralGenerator NLABalancedRecoveryStageSequence NLARootRecurrentSelector
  NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] individualStretch scanAfterStretch firstRoundEntry NLARootLiteralFirstSelection.program

theorem privatize_joined_trace (first entry body:Program) (n i u t shift:ℕ) (A:CMatrix n) (δ:ℝ) (dir b f:MachineState)
    (ed:execute first i (initialState n A δ)=some dir) (hr:Halted first dir)
    (eb:execute entry u {dir with pc:=0}=some b) (hb:Halted entry b)
    (et:execute body t {b with pc:=0}=some (relocateState shift f)) (ht:Halted body (relocateState shift f)):
    let whole:=sequenceProgram first (sequenceProgram entry body)
    let len:=NLALiteralInputCopy.length n
    ∃ (ticks:ℕ) (ready:MachineState) (old:ℕ→ℝ),
      execute (selectProgram whole) ticks (initialState n A δ)=some ready ∧ Halted (selectProgram whole) ready ∧
      Sim 0 len old {f with pc:=0} {ready with pc:=0} ∧ Clean 1 len ready :=by
  intro whole len
  let final:=relocateState first.length (relocateState entry.length (relocateState shift f))
  have middle:=execute_sequence entry body {dir with pc:=0} b (relocateState shift f) u t eb hb et
  have hm:=halted_sequence entry body _ ht
  have all:execute whole _ (initialState n A δ)=some final:=execute_sequence first (sequenceProgram entry body) _ dir _ _ _ ed hr middle
  have done:Halted whole final:=halted_sequence _ _ _ hm
  obtain ⟨ready,old,exec,halt,sim,clean⟩:=privatize_original_trace A δ whole final all done
  have reset:{final with pc:=0}={f with pc:=0}:=rfl
  rw [reset] at sim
  exact ⟨_,ready,old,exec,halt,sim,clean 1 (by decide)⟩

/-- The original literal input physically reaches the corrected rescan on
lane zero, with lane one clean for its actual recursive call. -/
theorem literal_corrected_private_entry :
    ∃ (seed first privatePrefix:Program) (K:ℝ),0<K ∧
    ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st it:ℕ) (sel dir:MachineState),
      execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some sel ∧
      execute first it (initialState n A δ)=some dir ∧ Halted first dir ∧ (it:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
      (sel.indices 120190=1 →
        ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (j scanTime ticks:ℕ) (before r s ready:MachineState) (old:ℕ→ℝ),
          p.delta=δ ∧ p.depth=0 ∧ accelerated p ∧
          RoundObservation p (cast (congrArg CMatrix dim.symm) A) base j before r s ∧ RoundControls p before ∧
          execute secondSelector scanTime {before with pc:=0}=some s ∧ Halted secondSelector s ∧ s.indices 114016≠1 ∧
          execute privatePrefix ticks (initialState n A δ)=some ready ∧ Halted privatePrefix ready ∧
          Sim 0 (NLALiteralInputCopy.length n) old {s with pc:=0} {ready with pc:=0} ∧ Clean 1 (NLALiteralInputCopy.length n) ready) :=by
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨seed,first,K,_,hK,all⟩:=NLARootFirstIndividualCall.exists_verified_literal_first_individual_call
  let entry:=firstRoundEntry sch be
  let scans:=scanAfterStretch sch be
  let whole:=sequenceProgram first (sequenceProgram entry scans)
  refine ⟨seed,first,selectProgram whole,K,hK,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,it,dt,sel,dir,p,es,_,res,_,_,ed,hr,origin,_,cost⟩:=all n A δ hn hd hu hA
  have order:=res.parameter_n
  subst n
  refine ⟨st,st+1+(dt+1+0),sel,dir,es,ed,hr,cost,?_⟩
  intro flag
  have acc:accelerated p:=⟨by rw [res.parameter_depth];decide,(NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ origin flag).1⟩
  obtain ⟨u,b,eb,hb,stored,ctl,_⟩:=first_round_entry sch hq be adopt origin flag hA
  obtain ⟨t,k,v,last,r,s,_,cp,limit,ev,hv,obs,ef,stop,_⟩:=individual_stretch_to_child sch hq be adopt acc stored ctl
  obtain ⟨ticks,ready,old,ew,hw,sim,clean⟩:=privatize_joined_trace first entry scans p.n _ u _ (individualStretch sch be).length
    A δ dir b s ed hr eb hb ef (scan_suffix_halted sch be s hv)
  exact ⟨p,rfl,_,k,v,ticks,last,r,s,ready,old,res.parameter_delta,res.parameter_depth,acc,obs,
    cp.controls,ev,hv,stop,ew,hw,sim,clean⟩
end NLARootIndividualReference
end
