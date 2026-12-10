module

public import SpectralRegularisation.Implementation.RootBatchOriginalStaticLogCacheSetupWork
public import SpectralRegularisation.Implementation.RootPhaseParametersExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootReferenceContinuation NLARootLocalStagePotential
  NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootPhaseParameters NLARootPhaseParametersProgram
def copyMeasuredLimit:List Assignment:=[.literal 187697 0,.add 107700 114004 187697]
def prepareStoppedLimits:=sequenceProgram phaseProgram (program copyMeasuredLimit)
theorem prepare_stopped_limits {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(acc:accelerated p):
    ∃t f,execute prepareStoppedLimits t {s with pc:=0}=some f ∧ Halted prepareStoppedLimits f ∧
      t≤10000*(p.n+1)+3 ∧ IndividualCheckpoint p A base j f ∧ f.indices 114016=s.indices 114016 ∧
      f.indices 107710=paperK p.n ∧ f.indices 107700=paperM p.n p.depth ∧ f.indices 31=s.indices 31 ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧ physicalB p.n f=physicalB p.n s ∧ physicalE p.n f=physicalE p.n s:=by
  obtain ⟨trial,proxy,mat⟩:=cp.stored.materialized
  let a:MachineState:={s with pc:=0}
  obtain ⟨u,h,eh,hh,price,field⟩:=phaseProgram_correct a rfl (mat.dimension.symm ▸ p.order)
  let b:MachineState:={h with pc:=0}
  let c:=run copyMeasuredLimit b
  let f:=relocateState phaseProgram.length c
  obtain ⟨ex,hc,_⟩:=program_correct copyMeasuredLimit b rfl
  have save(i:ℕ)(i1:i≠187697)(i2:i≠107700):f.indices i=h.indices i:=by
    change (run copyMeasuredLimit b).indices i=b.indices i
    apply run_index_outside;intro x hx dest;apply (show i∉[187697,107700] by simpa using And.intro i1 i2)
    simpa [copyMeasuredLimit,destination] using List.mem_map.mpr ⟨x,hx,dest.symm⟩
  have ix(i:ℕ)(hi:i∈[0,31,114004,114016,120001,120002,120003,120004,118000,91010]):f.indices i=s.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact (save _ (by omega) (by omega)).trans (field.indices i (by omega) (by omega) (by omega))
  have mem:f.memory=s.memory:=(run_memory _ _).trans field.memory
  have re:f.registers=s.registers:=(run_reals _ _).trans field.reals
  have st:=stored_round_frame cp.stored mem (fun i hi=>ix _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega))
  have ctl:RoundControls p f:=⟨(ix _ (by decide)).trans cp.controls.level,(congrFun re _).trans cp.controls.radius,
    (congrFun re _).trans cp.controls.delta,(congrFun re _).trans cp.controls.scanRadius,(congrFun re _).trans cp.controls.threshold,
    (ix _ (by decide)).trans cp.controls.allowance⟩
  have X:physicalX p.n f=physicalX p.n s:=by unfold physicalX;rw [mem,ix _ (by decide)]
  have W:physicalW p.n f=physicalW p.n s:=by unfold physicalW;rw [mem,ix _ (by decide)]
  have N:physicalValues p.n f=physicalValues p.n s:=by unfold physicalValues;rw [mem,ix _ (by decide)]
  obtain ⟨a0,b0,d0,o,tg,xx,ww,vv⟩:=cp.prediction
  have key:f.indices 107700=s.indices 114004:=by
    change (run copyMeasuredLimit b).indices 107700=s.indices 114004
    simp [copyMeasuredLimit,run,value,applyAssignment,destination,b,field.indices 114004 (by decide) (by decide) (by decide),a]
  have ord:a.indices 0=p.n:=mat.dimension
  refine ⟨_,f,execute_sequence phaseProgram (program copyMeasuredLimit) a h c u 2 eh hh ex,halted_sequence _ _ _ hc,?_,
    ⟨st,ctl,a0,b0,d0,o,(ix _ (by decide)).trans tg,X.trans xx,W.trans ww,N.trans vv⟩,ix _ (by decide),?_,?_,ix _ (by decide),mem,re,?_,?_⟩
  · rw [ord] at price;omega
  · exact (save _ (by decide) (by decide)).trans (field.k_value.trans (congrArg phaseK ord))
  · rw [key,cp.controls.allowance,if_neg (show ¬p.n<1048576 by have:=acc.2;omega)]
  · unfold physicalB;rw [mem,ix _ (by decide)]
  · unfold physicalE;rw [mem,ix _ (by decide)]
end NLARootBatch.Log.Pack
end
