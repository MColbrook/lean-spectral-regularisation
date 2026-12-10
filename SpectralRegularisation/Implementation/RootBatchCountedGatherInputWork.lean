module

public import SpectralRegularisation.Implementation.RootBatchContiguousRowsWork

@[expose] public section

/-! Recover the left and right candidate panels after the executed count.
Their addresses and the score buffer survive the control instructions.
The algebra and ABI certificates below use the same halted branch. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential NLAResolventVectorAccuracy
  NLARootInitialReferenceController NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

structure GatherInput {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ) (f : MachineState) : Prop where
  dim : f.indices 0=n
  m : f.indices 107700=paperM n 0
  count : f.indices 114013=(markedLabels (candidateRatio D z (rankOnePick D z)) (M p)).length
  threshold : f.registers 114001=4*M p
  scoreSpan : f.indices 114011+2*n≤f.indices 31
  scores : ∀ i : Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=
    ((candidateRatio D z (rankOnePick D z) i^2:ℝ):ℂ)
  rows : ContiguousRows D z f
  nz : ∀ i,sourcePairing D (z i) 0 0≠0
  injective : Function.Injective z
  accuracy : ∀ i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*n)
  scoreBounds : ∀ i,trueRatio D i/4≤candidateRatio D z (rankOnePick D z) i ∧
    candidateRatio D z (rankOnePick D z) i≤4*trueRatio D i

theorem entry_gather_input {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {A : CMatrix n} {delta : ℝ} {p : Parameters} {seed : Program} {sel : MachineState}
    (hs : NLARootLiteralFirstSelection.Result n A delta seed p sel) (ha : ‖A‖≤1) (flag : sel.indices 120190=2) :
    ∃ (ticks : ℕ) (f : MachineState) (D : SourceData n 1 1) (z : Fin n→ℂ),
      execute (countedEntry sch) ticks {sel with pc:=0}=some f ∧ Halted (countedEntry sch) f ∧
      Counted sch A delta p sel f ticks ∧ GatherInput p D z f ∧ D.H=H p ∧ ‖D.B-A‖<delta/3 := by
  obtain ⟨t,u,v,w,starter,roots,vec,stats,D,_,_,tm,um,vm,wm,word,hh,err,disc,span,sm,rm,nd,rad,ml,qptr,
    raw,stored,⟨body,eh,hb,eqBody⟩,fine,inj,away,ws⟩:=entry_stats sch hq hs ha flag
  let pick:=rankOnePick D (rootQuery n roots)
  have cur:=current_data sch D roots vec stats span sm nd qptr raw stored
    (fun i=>⟨(ws i).1,(ws i).2.1,(ws i).2.2.1,(ws i).2.2.2.1⟩)
  have cur0 : Current D (rootQuery n roots) pick {stats with pc:=0}:={cur with}
  obtain ⟨a,b,norm,last,ec,hc,ta,tb,ready,full,count,sc,pre,threshold,mEnd⟩:=
    count_current p {stats with pc:=0} rfl cur0 inj hs.parameter_n rad
  have ec' : execute countProgram (a+1+b) {body with pc:=0}=some last:=by simpa only [eqBody,relocateState] using ec
  have run:=execute_sequence (entryStatsBody sch) countProgram (gateState sel 0) body last
    (t+1+u+1+(v+1+w)) (a+1+b) eh hb ec'
  have ht:=halted_sequence (entryStatsBody sch) countProgram last hc
  obtain ⟨r,h⟩:=batch_gate_exec flag run ht
  let f:=relocateState 4 (relocateState (entryStatsBody sch).length last)
  have mVal : f.indices 107700=paperM n 0:=mEnd.trans ml
  have nh : norm.indices 0=n:=ready.dim.trans nd
  have finalDim : f.indices 0=n:=(full.cache.metadata _ (by unfold NLAIndividualReferenceSelectorFrontData.PublicIndex;decide)).trans nh
  have spanScore : f.indices 114011+2*n≤f.indices 31 := by
    change last.indices 114011+2*n≤last.indices 31
    rw [full.cache.score_public,full.frontier]
    change norm.indices 31+2*norm.indices 0+2*n≤norm.indices 31+4*norm.indices 0
    rw [nh];omega
  have rows:=gathered_inputs sch D roots vec stats norm last word span stored raw ready full pre
  obtain ⟨ct,fin,exc,halt,cert,_⟩:=entry_counted sch hq hs ha flag
  have eq:=execute_halted_trace_unique _ _ _ _ _ _ exc r halt h
  obtain ⟨rfl,rfl⟩:=eq
  refine ⟨_,_,D,rootQuery n roots,r,h,cert,?_,hh,err⟩
  exact ⟨finalDim,mVal,count,threshold,spanScore,sc,{rows with},fun i=>(ws i).2.2.2.1,inj,fine,fun i=>(ws i).2.2.2.2⟩

end NLARootBatch
end
