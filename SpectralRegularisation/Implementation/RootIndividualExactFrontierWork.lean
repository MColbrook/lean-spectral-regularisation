module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdatePairWork
public import SpectralRegularisation.Implementation.RootIndividualMatchedCorrectionWork

@[expose] public section

/-! Exact growth of the two physical updates, including the two words
for each scalar spill. The equality belongs to any halted run. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLARootLocalStagePotential NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateData
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def singleEnd (q R n start : ℕ) := endPointer q R n (start+2)

theorem single_end {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (proxy : Bool) (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n)
    (hB : a.indices (chosen proxy)+2*(n*n) ≤ a.indices 31)
    (hU : a.indices 110014+2*n ≤ a.indices 31) (hV : a.indices 110015+2*n ≤ a.indices 31)
    {k : ℕ} {last : MachineState} (exec : execute (singleProgram sch proxy) k a=some last)
    (halt : Halted (singleProgram sch proxy) last) : last.indices 31=singleEnd q R n (a.indices 31) := by
  obtain ⟨b,eb,hb,bi,_,_⟩:=prepare_exec proxy a pc
  let c:={b with pc:=0}
  have allI : c.indices=(prepared proxy a).indices:=bi
  obtain ⟨m,u,v,t0,front,_,zero⟩:=args_words proxy a
  rw [←allI] at m u v t0 front zero
  have nc : c.indices 0=n := zero.trans dim
  obtain ⟨t,e,ee,he,_,ret⟩:=NLAIndividualComplexRankOneUpdate.program_correct sch hq c rfl
    (by rw [m,nc,front];exact hB.trans (Nat.le_add_right _ _))
    (by rw [u,nc,front];omega) (by rw [v,nc,front];omega) (by rw [t0,front])
  have trace:=execute_sequence _ _ _ _ _ _ _ eb hb ee
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ trace exec (halted_sequence _ _ _ he) halt).2
  rw [←same]
  have fin:=ret.frontier
  rw [nc,front] at fin
  exact fin

theorem pair_end {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n)
    (hB : a.indices 120001+2*(n*n)≤a.indices 31) (hE : a.indices 118000+2*(n*n)≤a.indices 31)
    (hU : a.indices 110014+2*n≤a.indices 31) (hV : a.indices 110015+2*n≤a.indices 31)
    {k : ℕ} {last : MachineState} (exec : execute (pairProgram sch) k a=some last)
    (halt : Halted (pairProgram sch) last) : last.indices 31=singleEnd q R n (singleEnd q R n (a.indices 31)) := by
  obtain ⟨u,b,eb,hb,_,db,lo,span,_,ib,_,_,_⟩:=single_call sch hq false a pc dim hB hU hV
  let c:={b with pc:=0}
  have top : a.indices 31≤b.indices 31 := by omega
  have ei : c.indices 118000=a.indices 118000:=ib _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have ui : c.indices 110014=a.indices 110014:=ib _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have vi : c.indices 110015=a.indices 110015:=ib _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have c0 : c.indices 31=b.indices 31:=rfl
  have eSpan : c.indices (chosen true)+2*(n*n) ≤ c.indices 31 := by
    change c.indices 118000+_≤_
    rw [ei,c0];exact hE.trans top
  have us : c.indices 110014+2*n≤c.indices 31:=by rw [ui,c0];exact hU.trans top
  have vs : c.indices 110015+2*n≤c.indices 31:=by rw [vi,c0];exact hV.trans top
  obtain ⟨v,d,ed,hd,_⟩:=single_call sch hq true c rfl db eSpan us vs
  have trace:=execute_sequence _ _ _ _ _ _ _ eb hb ed
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ trace exec (halted_sequence _ _ _ hd) halt).2
  have e1:=single_end sch hq false a pc dim hB hU hV eb hb
  have e2:=single_end sch hq true c rfl db eSpan us vs ed hd
  rw [c0,e1] at e2
  rw [←same];exact e2

end NLARootFirstIndividualUpdate
end
