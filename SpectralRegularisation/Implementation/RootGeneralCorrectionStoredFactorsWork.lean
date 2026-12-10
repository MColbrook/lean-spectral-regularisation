module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionExecutionWork
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! The two physically stored factors survive the last thin multiplication.
Determinism identifies this result on every halted execution of the
same correction program. No second matrix multiplication is charged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAFFTClientCauchyDenseCanonicalData
  NLABalancedRecoveryStageSequence

def StoredCorrectionFactors (g : CorrLayout) (f : MachineState) : Prop :=
  rawMatrix f.memory g.delta g.n g.n=rawMatrix f.memory g.base g.n g.r*rawMatrix f.memory g.diff g.r g.n

theorem core_stored_factors {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (book : CorrBook g s) (live : CorrLive g)
    {u : ℕ} {out : MachineState} (ex : execute (correctionCore sch) u s=some out) (halt : Halted (correctionCore sch) out) :
    StoredCorrectionFactors g out := by
  obtain ⟨ta,a,ha,_⟩:=corr_square sch hq s pc book
  let a0:={a with pc:=0}
  have ba : CorrBook g a0:=book.transfer ha.indices
  obtain ⟨tb,b,hb,_⟩:=corr_adjoint_at a0 rfl ba
  let b0:={b with pc:=0}
  have bb : CorrBook g b0:=ba.transfer hb.indices
  obtain ⟨tc,c,hc,_⟩:=corr_old_left sch hq b0 rfl bb
  let c0:={c with pc:=0}
  have bc : CorrBook g c0:=bb.transfer hc.indices
  obtain ⟨td,d,hd,_⟩:=corr_new_right sch hq c0 rfl bc
  let d0:={d with pc:=0}
  have bd : CorrBook g d0:=bc.transfer hd.indices
  obtain ⟨te,e,he,_⟩:=corr_rect_at d0 rfl bd live
  let e0:={e with pc:=0}
  have be : CorrBook g e0:=bd.transfer he.indices
  obtain ⟨tf,f,hf,_⟩:=corr_subtract_at e0 rfl be
  let f0:={f with pc:=0}
  have bf : CorrBook g f0:=be.transfer hf.indices
  obtain ⟨th,h,hh,vh⟩:=corr_final_at sch hq f0 rfl bf
  obtain ⟨_,s2,s3,s4,s5,s6,_⟩:=bounds g
  have ls : g.base+2*g.n*g.r≤g.delta := s2.trans (s3.trans (s4.trans (s5.trans s6)))
  have lf:=carry_matrix hh ls
  have rf:=carry_matrix hh (ptr:=g.diff) (r:=g.r) (c:=g.n) (by rfl)
  have stored : StoredCorrectionFactors g h := vh.trans (congrArg₂ (·*·) lf.symm rf.symm)
  let ticks:=ta+1+(tb+1+(tc+1+(td+1+(te+1+(tf+1+(th+1+0))))))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (correctionKernels sch) s ticks h :=
    .cons _ _ s a h ta _ (st.symm ▸ ha.execution) ha.halted
      (.cons _ _ a b h tb _ hb.execution hb.halted
      (.cons _ _ b c h tc _ hc.execution hc.halted
      (.cons _ _ c d h td _ hd.execution hd.halted
      (.cons _ _ d e h te _ he.execution he.halted
      (.cons _ _ e f h tf _ hf.execution hf.halted
      (.cons _ [] f h h th 0 hh.execution hh.halted (.nil h)))))))
  have run:=NLARootChargedChainEndpoint.chain_executes (correctionKernels sch) (programSize (correctionKernels sch))
    (by simp [correctionKernels]) s h ticks pc trace
  let h0:={h with pc:=programSize (correctionKernels sch)}
  have halted : Halted (correctionCore sch) h0 := by
    have stop:=instruction_at_prefix (chainCode (correctionKernels sch) 0 (programSize (correctionKernels sch))) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,correctionCore,h0,programSize] using stop
  have unique:=(execute_halted_trace_unique (correctionCore sch) s out h0 u ticks ex run halt halted).2
  exact unique.symm ▸ (show StoredCorrectionFactors g h0 from stored)

theorem correction_stored_factors {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {g : CorrLayout} (s : MachineState) (pc : s.pc=0) (inputs : CorrInputs g s) (live : CorrLive g)
    {u : ℕ} {f : MachineState} (ef : execute (correctionProgram sch) u s=some f) (hf : Halted (correctionProgram sch) f) :
    StoredCorrectionFactors g f ∧ (rawMatrix f.memory g.delta g.n g.n).rank ≤ g.r := by
  let a:=NLANaturalIndexCode.run correctionLayoutCode s
  let a0:={a with pc:=0}
  have book : CorrBook g a0:=(corr_layout s inputs).transfer (fun _ _=>rfl)
  obtain ⟨t,b,hb,_⟩:=corr_core sch hq a0 rfl book live
  have factors:=core_stored_factors sch hq a0 rfl book live hb.execution hb.halted
  obtain ⟨ea,ha,_⟩:=NLANaturalIndexCode.program_correct correctionLayoutCode s pc
  have ex:=execute_sequence (NLANaturalIndexCode.program correctionLayoutCode) (correctionCore sch)
    s a b 14 t ea ha hb.execution
  have hh:=halted_sequence (NLANaturalIndexCode.program correctionLayoutCode) (correctionCore sch) b hb.halted
  have unique:=(execute_halted_trace_unique (correctionProgram sch) s f _ u _ ef ex hf hh).2
  have ofac : StoredCorrectionFactors g f:=unique.symm ▸ (show StoredCorrectionFactors g
    (relocateState (NLANaturalIndexCode.program correctionLayoutCode).length b) from factors)
  refine ⟨ofac,?_⟩
  rw [show rawMatrix f.memory g.delta g.n g.n=_ from ofac]
  calc
    _ ≤ (rawMatrix f.memory g.base g.n g.r).rank := Matrix.rank_mul_le_left _ _
    _ ≤ g.r := by simpa only [Fintype.card_fin] using (Matrix.rank_le_card_width (rawMatrix f.memory g.base g.n g.r))

end NLARootGeneralGenerator
end
