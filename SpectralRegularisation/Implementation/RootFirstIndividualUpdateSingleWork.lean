module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateArgsWork

@[expose] public section
/-! Physical application of the selected step to either the matrix or
the proxy. Input matrices and directions are read from ordinary memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLARootLocalStagePotential NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateData
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def chosen (proxy : Bool) := if proxy then 118000 else 120001

def singleProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (proxy : Bool) :=
  sequenceProgram (prepareProgram proxy) (updateProgram sch)

theorem single_call {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (proxy : Bool) (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n)
    (hB : a.indices (chosen proxy)+2*(n*n) ≤ a.indices 31)
    (hU : a.indices 110014+2*n ≤ a.indices 31) (hV : a.indices 110015+2*n ≤ a.indices 31) :
    ∃ t f,execute (singleProgram sch proxy) t a=some f ∧ Halted (singleProgram sch proxy) f ∧
      t≤14+NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2 ∧ f.indices 0=n ∧
      a.indices 31≤f.indices 111013 ∧ f.indices 111013+2*(n*n)≤f.indices 31 ∧
      f.indices 127205=a.indices 111013 ∧
      (∀ i,90000≤ i → (i < 111000 ∨ 112000≤ i) → (i < 127201 ∨ 127205 < i) → f.indices i=a.indices i) ∧
      (∀ i,10≤ i → f.registers i=a.registers i) ∧
      (∀ i,i < a.indices 31 → f.memory i=a.memory i) ∧
      readMatrix f.memory (f.indices 111013) n=
        readMatrix a.memory (a.indices (chosen proxy)) n+
        (⟨a.registers 127040,a.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F n a := by
  obtain ⟨b,eb,hb,bi,bm,br⟩:=prepare_exec proxy a pc
  let c:={b with pc:=0}
  have allI : c.indices=(prepared proxy a).indices:=bi
  obtain ⟨m,u,v,t0,front,save,zero⟩:=args_words proxy a
  rw [←allI] at m u v t0 front save zero
  have nc : c.indices 0=n := zero.trans dim
  have sp (i : ℕ) (hi : i<a.indices 31) : c.memory i=a.memory i :=
    (congrFun (bm.trans (prepared_memory proxy a)) i).trans (spill_prefix a i hi)
  obtain ⟨t,e,ee,he,clock,ret⟩:=NLAIndividualComplexRankOneUpdate.program_correct sch hq c rfl
    (by rw [m,nc,front];exact hB.trans (Nat.le_add_right _ _))
    (by rw [u,nc,front];omega) (by rw [v,nc,front];omega) (by rw [t0,front])
  have bound:=ret.output_spans 111013 (by decide)
  rw [front,nc] at bound
  have cv :=ret.physical_matrices.2.2.2
  unfold inputB inputScalar inputOuter inputU inputRow at cv
  rw [nc,m,u,v,t0] at cv
  have mb:=NLAIndividualAllocatedDirectionsState.matrix_prefix n (a.indices (chosen proxy)) (a.indices 31)
      a.memory c.memory hB sp
  have vu:=NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ hU sp
  have vv:=NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ hV sp
  have sc : NLAPolynomialDegree.readComplex c.memory (a.indices 31) 0=
      (⟨a.registers 127040,a.registers 127041⟩:ℂ) := by
    change NLAPolynomialDegree.readComplex b.memory _ _=_
    rw [bm,prepared_memory]
    exact spill_scalar a
  change readMatrix c.memory (a.indices (if proxy then 118000 else 120001)) n=_ at mb
  rw [mb,vu,vv,sc] at cv
  rw [nc] at clock
  have low (i : ℕ) (hi : i<a.indices 31) : e.memory i=a.memory i :=
    (ret.persistent.memory i (Or.inl (by rw [front];omega))).trans (sp i hi)
  refine ⟨13+1+t,_,execute_sequence _ _ _ _ _ _ _ eb hb ee,halted_sequence _ _ _ he,
    by omega,ret.dimension.trans nc,by exact (Nat.le_add_right _ _).trans bound.1,bound.2,
    (ret.high _ (by decide) (Or.inr (by decide))).trans save,?_,?_,low,cv⟩
  · intro i lo hi avoid
    exact (ret.high i lo hi).trans ((congrFun allI _).trans (prepared_frame proxy a i (by omega) avoid (by omega)))
  · intro i hi
    exact (ret.persistent.reals i hi).trans (congrFun br i)

end NLARootFirstIndividualUpdate
end
