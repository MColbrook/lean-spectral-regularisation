module

public import SpectralRegularisation.Implementation.RootTerminalMaterializeWork
public import SpectralRegularisation.Implementation.RootIndividualExactFrontierWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyClearWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyOutputWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdatePairWork

@[expose] public section

/-! Clear a physical zero proxy before performing the two actual terminal
rank-one updates with the returned phase scalar. The three clear stages
and pair kernel are reused without altering their code or clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalMaterialize
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootFirstIndividualPenalty NLARootFirstIndividualUpdate
  NLABalancedRecoveryStageSequence NLARootLocalStagePotential

theorem pair_with_frontier {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (s : MachineState) (dim : s.indices 0=n) (bspan : s.indices 120001+2*(n*n)≤s.indices 31)
    (uspan : s.indices 110014+2*n≤s.indices 31) (vspan : s.indices 110015+2*n≤s.indices 31) :
    ∃ t f, execute (program sch) t {s with pc:=0}=some f ∧ Halted (program sch) f ∧
      t≤8*n^2+59+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2 ∧ f.indices 0=n ∧
      f.indices 31=singleEnd q R n (singleEnd q R n (s.indices 31+2*(n*n))) ∧
      s.indices 31≤f.indices 127205 ∧ f.indices 127205+2*(n*n)≤f.indices 111013 ∧
      f.indices 111013+2*(n*n)≤f.indices 31 ∧
      (∀ j : ℕ,j<s.indices 31 → f.memory j=s.memory j) ∧
      (∀ j : ℕ,90000 ≤ j → (j < 111000 ∨ 112000 ≤ j) → (j < 127201 ∨ 127205 < j) →
        (j < 118000 ∨ 118002 < j) → (j < 124000 ∨ 124200 ≤ j) → f.indices j=s.indices j) ∧
      (∀ j : ℕ,10 ≤ j → f.registers j=s.registers j) ∧
      let t0 : ℂ:=⟨s.registers 127040,s.registers 127041⟩
      readMatrix f.memory (f.indices 127205) n=NLARootFirstIndividualPencil.B n s+t0 • NLARootFirstIndividualPencil.F n s ∧
      readMatrix f.memory (f.indices 111013) n=t0 • NLARootFirstIndividualPencil.F n s := by
  obtain ⟨u,a,ea,ha,ca,cl⟩:=clear_executes n s dim
  have top : s.indices 31≤a.indices 31:=by rw [cl.frontier];omega
  have ptr (x : ℕ) (l : 90000 ≤ x) (hi : x < 118000 ∨ 118002 < x) (away : x < 124000) :
      a.indices x=s.indices x :=
    cl.indices x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl away)
  have pb:=ptr 120001 (by decide) (Or.inr (by decide)) (by decide)
  have pu:=ptr 110014 (by decide) (Or.inl (by decide)) (by decide)
  have pv:=ptr 110015 (by decide) (Or.inl (by decide)) (by decide)
  have eb : a.indices 118000+2*(n*n) ≤ a.indices 31:= by rw [cl.error_pointer,cl.frontier]
  obtain ⟨v,f,ef,hf,cf,dimf,lo,bf,ff,mem,idx,reg,mb,me⟩:=pair_call sch hq {a with pc:=0} rfl cl.dimension
    (by change a.indices 120001+_≤_;rw [pb];exact bspan.trans top) eb
    (by change a.indices 110014+_≤_;rw [pu];exact uspan.trans top)
    (by change a.indices 110015+_≤_;rw [pv];exact vspan.trans top)
  have endp:=pair_end sch hq {a with pc:=0} rfl cl.dimension
    (by change a.indices 120001+_≤_;rw [pb];exact bspan.trans top) eb
    (by change a.indices 110014+_≤_;rw [pu];exact uspan.trans top)
    (by change a.indices 110015+_≤_;rw [pv];exact vspan.trans top) ef hf
  change f.indices 31=singleEnd q R n (singleEnd q R n (a.indices 31)) at endp
  rw [cl.frontier] at endp
  have prefixMem (j : ℕ) (hj : j<s.indices 31) : a.memory j=s.memory j:=cl.memory j (Or.inl hj)
  have oldB : NLARootFirstIndividualPencil.B n a=NLARootFirstIndividualPencil.B n s :=
    NLARootLiteralFirstSelection.matrix_prefix n 120001 s a pb bspan prefixMem
  have oldF : NLARootFirstIndividualPencil.F n a=NLARootFirstIndividualPencil.F n s := by
    unfold NLARootFirstIndividualPencil.F
    rw [pu,pv,NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ uspan prefixMem,
      NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ vspan prefixMem]
  have ez : readMatrix a.memory (a.indices 118000) n=0 :=by
    rw [cl.error_pointer]; exact zero_matrix_of_words n _ _ cl.zero_words
  dsimp only at mb me
  change readMatrix f.memory (f.indices 127205) n=NLARootFirstIndividualPencil.B n a+(⟨a.registers 127040,a.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F n a at mb
  change readMatrix f.memory (f.indices 111013) n=readMatrix a.memory (a.indices 118000) n+(⟨a.registers 127040,a.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F n a at me
  rw [oldB,oldF,cl.reals 127040 (by decide),cl.reals 127041 (by decide)] at mb
  rw [ez,oldF,cl.reals 127040 (by decide),cl.reals 127041 (by decide),zero_add] at me
  have ii (j : ℕ) (lo : 90000 ≤ j) (g1 : j < 111000 ∨ 112000 ≤ j) (g2 : j < 127201 ∨ 127205 < j)
      (g3 : j < 118000 ∨ 118002 < j) (g4 : j < 124000 ∨ 124200 ≤ j) : f.indices j=s.indices j :=
    (idx j lo g1 g2).trans (cl.indices j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g4)
  exact ⟨u+1+v,_,execute_sequence clearProgram (pairProgram sch) _ _ _ u v ea ha ef,
    halted_sequence _ _ _ hf,by omega,dimf,endp,top.trans lo,bf,ff,
    fun j hj=>(mem j (hj.trans_le top)).trans (prefixMem j hj),ii,fun j hj=>(reg j hj).trans (cl.reals j (by omega)),mb,me⟩

end NLARootTerminalMaterialize
end
