module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetListedNearWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLevelRecordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
def saveNearStart:List Assignment:=[.literal 193221 0,.add 193220 31 193221]
def gatheredNear:=sequenceProgram (gatherWindow 20) selectListedNear
def searchLocalNear:=sequenceProgram (program saveNearStart) gatheredNear
theorem search_local_near {k τ:ℕ}(x:Fin k→ℂ)(z:ℂ)(start:ℕ)(a:MachineState)(pc:a.pc=0)
    (scene:WindowReady x (τ+14) start (sourceKey (cellWidth (τ+14)) z) a)
    (depth:a.indices 190302=τ+14)(point:pointAt a=z)(rad:∀ i,‖x i‖≤2)
    (span:a.indices 190340+k*pathSize (τ+14)≤a.indices 31)(paths:∀ i,PathWords x (τ+14) (a.indices 190340) a.memory i)
    (sep:∀ i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖):
    ∃ t f,execute searchLocalNear t a=some f ∧ Halted searchLocalNear f ∧
      t≤1681*(16*Nat.clog 2 (k+1)+66)+80+11*Nat.clog 2 (k+1) ∧
      NearChoice x z (τ+14) f ∧ a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+1 ∧
      (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ j,windowIndexKept j → ordinalIKept j → j≠185240 → j≠193220 → j≠193221 → f.indices j=a.indices j) ∧
      ∀ j,windowRealKept j → ordinalRKept j → f.registers j=a.registers j:=by
  have init:=program_correct saveNearStart a pc
  let c:MachineState:={run saveNearStart a with pc:=0}
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  have ci(j:ℕ)(h:j≠193220)(g:j≠193221):c.indices j=a.indices j:=by
    simp [c,saveNearStart,run,applyAssignment,destination,value,Function.update_apply,h,g]
  have startBuf:c.indices 193220=a.indices 31:=by simp [c,saveNearStart,run,applyAssignment,destination,value]
  have ctop:c.indices 31=a.indices 31:=ci _ (by decide) (by decide)
  have wscene:WindowReady x (τ+14) start (sourceKey (cellWidth (τ+14)) z) c:=by
    refine ⟨(ci _ (by decide) (by decide)).trans scene.dimension,(ci _ (by decide) (by decide)).trans scene.level,
      (ci _ (by decide) (by decide)).trans scene.stride,(ci _ (by decide) (by decide)).trans scene.startAddr,
      (ci _ (by decide) (by decide)).trans scene.depth,(ci _ (by decide) (by decide)).trans scene.leaves,
      (congrFun cr _).trans scene.radix,(congrFun cr _).trans scene.cx,(congrFun cr _).trans scene.cy,?_,?_⟩
    · rw [ctop];exact scene.room
    · rw [cm];exact scene.stored
  obtain ⟨u,b,xs,g,hb,cost,top,nd,all,words,_,mem,bi,br⟩:=gather_window x (τ+14) start 20 (sourceKey (cellWidth (τ+14)) z) c rfl rad wscene
  have count:=finest_local_list x z xs sep nd all
  let d:MachineState:={b with pc:=0}
  have begin:d.indices 193220=a.indices 31:=(bi _ (by decide)).trans startBuf
  have front:d.indices 31=a.indices 31+xs.length:=by rw [←ctop];exact top
  have source:d.indices 190340=a.indices 190340:=(bi _ (by decide)).trans (ci _ (by decide) (by decide))
  have data:StoredOrdinals xs (d.indices 193220) d.memory:=by rw [begin,←ctop];exact words
  have prior(y:ℕ)(small:y<a.indices 31):d.memory y=a.memory y:=(mem y (Or.inl (ctop.symm ▸ small))).trans (congrFun cm y)
  have dpt:pointAt d=z:=by
    rw [←point]
    exact Complex.ext ((br 190410 (by decide)).trans (congrFun cr _)) ((br 190411 (by decide)).trans (congrFun cr _))
  have owned:∀ i,PathWords x (τ+14) (d.indices 190340) d.memory i:=by
    rw [source];exact path_from_prefix x (τ+14) _ (a.indices 31) _ _ span prior paths
  obtain ⟨v,f,pick,hf,charge,valid,fm,idx,regs⟩:=choose_listed_near x z xs d rfl count.1 count.2
    (by rw [begin,front]) data ((bi _ (by decide)).trans ((ci _ (by decide) (by decide)).trans scene.level))
    ((bi _ (by decide)).trans ((ci _ (by decide) (by decide)).trans depth)) owned
    ((br _ (by decide)).trans ((congrFun cr _).trans scene.radix)) dpt
  have ftop:f.indices 31=d.indices 31:=idx _ (by decide) (by decide) (by decide)
  have stored:NearChoice x z (τ+14) (relocateState (program saveNearStart).length (relocateState (gatherWindow 20).length f)):=valid
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 (execute_sequence _ _ _ _ _ _ _ g hb pick),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,stored,?_,?_,fun y l=>(congrFun fm y).trans (prior y l),
    fun j safe qr rd l h=>(idx j qr rd h).trans ((bi j safe).trans (ci j l h)),fun j safe qr=>(regs j qr).trans ((br j safe).trans (congrFun cr j))⟩
  · change 2+1+(u+1+v)≤_;norm_num at cost;have:=count.1;omega
  · change _≤f.indices 31;rw [ftop,front];omega
  · change f.indices 31≤_;rw [ftop,front];have:=count.1;omega
end NLARootBatch.LocalTarget
end
