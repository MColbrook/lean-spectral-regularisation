module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateSingleWork

@[expose] public section

/-! Two actual rank-one updates with the same scalar and adjusted outer
product. The second call preserves the first output below its frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLARootLocalStagePotential NLAIndividualComplexRankOneUpdateCode
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def pairProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (singleProgram sch false) (singleProgram sch true)

theorem pair_call {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n)
    (hB : a.indices 120001+2*(n*n)≤a.indices 31) (hE : a.indices 118000+2*(n*n)≤a.indices 31)
    (hU : a.indices 110014+2*n≤a.indices 31) (hV : a.indices 110015+2*n≤a.indices 31) :
    ∃ t f,execute (pairProgram sch) t a=some f ∧ Halted (pairProgram sch) f ∧
      t≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2 ∧ f.indices 0=n ∧
      a.indices 31≤f.indices 127205 ∧ f.indices 127205+2*(n*n)≤f.indices 111013 ∧
      f.indices 111013+2*(n*n)≤f.indices 31 ∧
      (∀ i,i < a.indices 31 → f.memory i=a.memory i) ∧
      (∀ i,90000≤ i → (i < 111000 ∨ 112000≤ i) → (i < 127201 ∨ 127205 < i) → f.indices i=a.indices i) ∧
      (∀ i,10≤ i → f.registers i=a.registers i) ∧
      let t0:ℂ:=⟨a.registers 127040,a.registers 127041⟩
      readMatrix f.memory (f.indices 127205) n=NLARootFirstIndividualPencil.B n a+t0 • NLARootFirstIndividualPencil.F n a ∧
      readMatrix f.memory (f.indices 111013) n=readMatrix a.memory (a.indices 118000) n+t0 • NLARootFirstIndividualPencil.F n a := by
  obtain ⟨u,b,eb,hb,c1,db,lo,span,_,ib,rb,mb,out⟩:=single_call sch hq false a pc dim hB hU hV
  let c:={b with pc:=0}
  have top : a.indices 31≤b.indices 31 := by omega
  have ei : c.indices 118000=a.indices 118000:=ib _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have ui : c.indices 110014=a.indices 110014:=ib _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have vi : c.indices 110015=a.indices 110015:=ib _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have c0 : c.indices 31=b.indices 31:=rfl
  have eSpan : c.indices (chosen true)+2*(n*n) ≤ c.indices 31 := by
    change c.indices 118000+_≤_
    rw [ei,c0];exact hE.trans top
  obtain ⟨v,d,ed,hd,c2,dd,lod,sd,save,id',rd,md,proxy⟩:=single_call sch hq true c rfl db eSpan
    (by rw [ui,c0];exact hU.trans top) (by rw [vi,c0];exact hV.trans top)
  have save' : d.indices 127205=b.indices 111013:=save
  have saved:=NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ span md
  have ep:=NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ hE mb
  have up:=NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ hU mb
  have vp:=NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ hV mb
  have fdir : NLARootFirstIndividualPencil.F n c=NLARootFirstIndividualPencil.F n a := by
    unfold NLARootFirstIndividualPencil.F
    rw [ui,vi];change rowOuter (readVector n b.memory _) (readVector n b.memory _)=_
    rw [up,vp]
  have re : c.registers 127040=a.registers 127040:=rb _ (by decide)
  have im : c.registers 127041=a.registers 127041:=rb _ (by decide)
  change readMatrix d.memory (d.indices 111013) n=readMatrix c.memory (c.indices 118000) n+_ at proxy
  rw [ei,re,im,fdir] at proxy
  change readMatrix b.memory (a.indices 118000) n=_ at ep
  change readMatrix c.memory (a.indices 118000) n=_ at ep
  rw [ep] at proxy
  let f:=relocateState (singleProgram sch false).length d
  refine ⟨u+1+v,f,execute_sequence _ _ _ _ _ _ _ eb hb ed,halted_sequence _ _ _ hd,
    by rw [Nat.mul_assoc];omega,dd,?_,?_,sd,?_,?_,?_,?_,proxy⟩
  · change _≤d.indices 127205
    rw [save'];exact lo
  · change d.indices 127205+_≤d.indices 111013
    rw [save'];exact span.trans lod
  · intro i hi
    exact (md i (hi.trans_le top)).trans (mb i hi)
  · intro i lower hi avoid
    exact (id' i lower hi avoid).trans (ib i lower hi avoid)
  · intro i hi
    exact (rd i hi).trans (rb i hi)
  · change readMatrix d.memory (d.indices 127205) n=_
    rw [save']
    exact saved.trans out

end NLARootFirstIndividualUpdate
end
