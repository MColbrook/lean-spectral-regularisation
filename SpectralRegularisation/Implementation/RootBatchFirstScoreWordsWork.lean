module

public import SpectralRegularisation.Implementation.RootBatchScoreWordsWork
public import SpectralRegularisation.Implementation.RootInitialCandidateWordsWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateGeometryWork
public import SpectralRegularisation.Implementation.RootBatchDispatchWork

@[expose] public section

/-! The machine first computes both full cofactor candidate arrays at the
fresh query words and then reads their squared norms and complex pairings.
For the initial reference both cofactor indices have type Fin 1. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLARootInitialReferenceController NLALocalIterationCandidateStatisticsProgram
  NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def rootQuery (n : ℕ) (a : MachineState) : Fin n→ℂ :=
  fun i=>NLAPolynomialDegree.readComplex a.memory (a.indices 96081) i.val

def rankOnePick {n : ℕ} (D : SourceData n 1 1) (z : Fin n→ℂ) : Selected D z where
  rr:=fun _=>0
  rc:=fun _=>0
  lr:=fun _=>0
  lc:=fun _=>0
  rightMax:=by intro i k l;rw [Subsingleton.elim k 0,Subsingleton.elim l 0]
  leftMax:=by intro i k l;rw [Subsingleton.elim k 0,Subsingleton.elim l 0]

def scoreWordsProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (NLARootInitialCandidateExecution.candidateProgram sch) statisticsProgram

theorem first_score_words {n q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n) (span : NLARootLiteralInitialRoots.Spans n a)
    (D : SourceData n 1 1) (word : SourceWords n a D) (old : Function.Injective D.eigenvals)
    (near : ∀ i,‖rootQuery n a i-D.μ i‖≤D.H⁻¹^(60*n))
    (inj : Function.Injective (rootQuery n a)) (away : ∀ i j,rootQuery n a i≠D.eigenvals j) :
    ∃ (t u : ℕ) (vectors f : MachineState),
      execute (scoreWordsProgram sch) (t+1+u) a=some f ∧ Halted (scoreWordsProgram sch) f ∧
      t≤NLALocalIterationCandidateProgram.clock q R n 1 1 (a.indices 17) (a.indices 96081) (a.indices 31)+26 ∧
      u≤clock n ∧ NLALocalIterationCandidateStatisticsData.Result {vectors with pc:=0} f ∧
      NLALocalIterationCandidateData.Result sch n 1 1 (a.indices 15) (a.indices 17) (a.indices 16)
        (a.indices 17) (a.indices 96081) (a.indices 19) (a.indices 20) (a.indices 31)
        {NLARootInitialCandidateMarshal.published a with pc:=0} vectors ∧
      (∀ x,x<a.indices 31→ f.memory x=a.memory x) ∧ f.indices 0=n ∧
      (∀ i : Fin n,
        NLAPolynomialDegree.readComplex f.memory (f.indices 15) i.val=((‖sourceRight D (rootQuery n a i) 0‖^2 : ℝ):ℂ) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 16) i.val=((‖sourceLeft D (rootQuery n a i) 0‖^2 : ℝ):ℂ) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 17) i.val=sourcePairing D (rootQuery n a i) 0 0 ∧
        sourcePairing D (rootQuery n a i) 0 0≠0 ∧
        trueRatio D i/4≤candidateRatio D (rootQuery n a) (rankOnePick D _) i ∧
          candidateRatio D (rootQuery n a) (rankOnePick D _) i≤4*trueRatio D i) := by
  obtain ⟨t,b,eb,hb,_,bx,tb,_,_,pre⟩:=
    NLARootInitialCandidateExecution.produces_candidates sch hq a pc dim span D word old inj away
  obtain ⟨x,y⟩:=NLARootInitialCandidateWords.result_words sch a b D word span bx
  let pick:=rankOnePick D (rootQuery n a)
  have xl : b.indices 15+2*(n*n)≤b.indices 31:=by simpa only [Nat.mul_assoc] using bx.right_live
  have yl : b.indices 16+2*(n*n)≤b.indices 31:=by simpa only [Nat.mul_assoc] using bx.left_live
  obtain ⟨u,c,ec,hc,uc,stat,data⟩:=statistics_call D (rootQuery n a) pick {b with pc:=0} bx.dimension rfl xl yl x y
  have run:=execute_sequence (NLARootInitialCandidateExecution.candidateProgram sch) statisticsProgram a b c t u eb hb ec
  let f:=relocateState (NLARootInitialCandidateExecution.candidateProgram sch).length c
  have grow : a.indices 31≤b.indices 31:=by
    rw [bx.frontier];apply NLALocalIterationCandidateGeometry.source_le_live
  refine ⟨t,u,b,f,run,halted_sequence _ _ _ hc,tb,uc,?_,bx,?_,stat.dimension.trans bx.dimension,?_⟩
  · exact {stat with}
  · intro i hi
    exact (stat.memory i (Or.inl (hi.trans_le grow))).trans (pre i hi)
  · intro i
    obtain ⟨rx,ly,pa⟩:=data i
    exact ⟨rx,ly,pa,(source_nonzero D _ pick i (near i)).2.2,candidate_ratio_accuracy D _ pick near inj i⟩

end NLARootBatch
end
