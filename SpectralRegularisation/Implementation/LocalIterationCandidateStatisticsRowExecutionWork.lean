module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsPairStageWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsGeometryWork

@[expose] public section

/-! One actual label body: two exact squared sums, two paired stores,
and one ordinary bilinear product. Layout guards and all later-word
preservation are proved here from the raw square spans. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsRowExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAUniformMatrixScheduler NLALocalIterationCandidateStatisticsProgram
open NLALocalIterationCandidateStatisticsData NLALocalIterationCandidateStatisticsCache
open NLALocalIterationCandidateStatisticsRowSetup NLALocalIterationCandidateStatisticsWordFrames
open NLALocalIterationCandidateStatisticsGeometry

theorem row_chain {n Xt Y alpha beta pair j : ℕ} (initial : MachineState)
    (h : RowInputs n Xt Y alpha beta pair j initial) (hj : j<n)
    (hXs : Xt+2*(n*n) ≤ alpha) (hYs : Y+2*(n*n) ≤ alpha)
    (hAB : alpha+2*n ≤ beta) (hBP : beta+2*n ≤ pair) :
    ∃ final,ChainExecution bodySources initial (bodyClock n) final ∧
      RowResult n Xt Y alpha beta pair j initial final := by
  have h0:=NLALocalIterationCandidateStatisticsCache.RowInputs.pc h 0
  obtain ⟨haSetup,haInput,haTarget,haRow⟩:=alpha_values h0
  obtain ⟨a,heA,ha⟩:=NLALocalIterationCandidateStatisticsNormStage.norm_store
    alphaAssignments n (Xt+2*n*j) (alpha+2*j) initial haInput haTarget haSetup.one
    (assignment_protected _ (Or.inl rfl) _) (assignment_indices _ (Or.inl rfl) _)
  have hA:=NLALocalIterationCandidateStatisticsCache.RowInputs.transfer h ha.protected_indices
  have hXa : a.indices 113662=Xt+2*n*j:=
    (ha.setup_indices _ (by decide) (by decide)).trans haRow
  obtain ⟨hbSetup,hbInput,hbTarget,hbRow⟩:=beta_values
    (NLALocalIterationCandidateStatisticsCache.RowInputs.pc hA 0)
  obtain ⟨b,heB,hb⟩:=NLALocalIterationCandidateStatisticsNormStage.norm_store
    betaAssignments n (Y+2*n*j) (beta+2*j) a hbInput hbTarget hbSetup.one
    (assignment_protected _ (Or.inr (Or.inl rfl)) _) (assignment_indices _ (Or.inr (Or.inl rfl)) _)
  have hB:=NLALocalIterationCandidateStatisticsCache.RowInputs.transfer hA hb.protected_indices
  have hXb : b.indices 113662=Xt+2*n*j:=
    (hb.setup_indices _ (by decide) (by decide)).trans ((beta_keeps_Xrow {a with pc:=0}).trans hXa)
  have hYb : b.indices 113663=Y+2*n*j:=
    (hb.setup_indices _ (by decide) (by decide)).trans hbRow
  have hXrow:=row_before n Xt alpha j hj hXs
  have hYrow:=row_before n Y alpha j hj hYs
  have hAlphaBeta : alpha+2*j+2 ≤ beta+2*j := by omega
  have hBetaPair : beta+2*j+2 ≤ pair+2*j := by omega
  obtain ⟨final,heP,hp⟩:=NLALocalIterationCandidateStatisticsPairStage.pair_store b hB hXb hYb
    (by omega) (by omega)
  have hAlo (x : ℕ) (hx : x<alpha+2*j) : a.memory x=initial.memory x:=ha.memory x (by omega) (by omega)
  have hBlo (x : ℕ) (hx : x<beta+2*j) : b.memory x=a.memory x:=hb.memory x (by omega) (by omega)
  have hPlo (x : ℕ) (hx : x<pair+2*j) : final.memory x=b.memory x:=hp.memory x (Or.inl hx)
  have hBAlo (x : ℕ) (hx : x<alpha+2*j) : b.memory x=initial.memory x:=
    (hBlo x (by omega)).trans (hAlo x hx)
  have hBetaValue:=value_prefix initial.memory a.memory (alpha+2*j) (Y+2*n*j) n hAlo (by omega)
  have hPairValue :
      (∑ k∈Finset.range n,readComplex b.memory Y (n*j+k)*readComplex b.memory Xt (n*j+k))=
      ∑ k∈Finset.range n,readComplex initial.memory Y (n*j+k)*readComplex initial.memory Xt (n*j+k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk:=Finset.mem_range.mp hk
    have hYe : Y+2*(n*j+k)+2 ≤ alpha+2*j := by
      nlinarith only [hYrow,hk]
    have hXe : Xt+2*(n*j+k)+2 ≤ alpha+2*j := by
      nlinarith only [hXrow,hk]
    rw [complex_prefix initial.memory b.memory (alpha+2*j) Y (n*j+k) hBAlo hYe,
      complex_prefix initial.memory b.memory (alpha+2*j) Xt (n*j+k) hBAlo hXe]
  have hTicks : NLALocalIterationCandidateStatisticsNormStage.ticks alphaAssignments n+
      NLALocalIterationCandidateStatisticsNormStage.ticks betaAssignments n+
      NLALocalIterationCandidateStatisticsPairStage.ticks n=bodyClock n := by
    rw [bodyClock_formula]
    change (8+1+(7+10*n+1+(4+1+0)))+(8+1+(7+10*n+1+(4+1+0)))+
      (8+1+(NLAGeneralRectangularProductProgram.clock 1 1 n+1+0))=38*n+105
    unfold NLAGeneralRectangularProductProgram.clock
    ring
  have hTrace : ChainExecution bodySources initial (bodyClock n) final := by
    have hAll:=NLALocalIterationCandidateStatisticsNormStage.chain_append
      (NLALocalIterationCandidateStatisticsNormStage.chain_append heA heB) heP
    rw [hTicks] at hAll
    exact hAll
  refine ⟨final,hTrace,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      readComplex final.memory alpha j=readComplex b.memory alpha j:=
        complex_prefix _ _ (pair+2*j) alpha j hPlo (by omega)
      _=readComplex a.memory alpha j:=complex_prefix _ _ (beta+2*j) alpha j hBlo hAlphaBeta
      _=(NLAVectorSquaredSumProgram.value n 1 (Xt+2*n*j) initial.memory:ℂ):=by
        simpa only [complex_slot] using ha.word
  · calc
      readComplex final.memory beta j=readComplex b.memory beta j:=
        complex_prefix _ _ (pair+2*j) beta j hPlo hBetaPair
      _=(NLAVectorSquaredSumProgram.value n 1 (Y+2*n*j) a.memory:ℂ):=by
        simpa only [complex_slot] using hb.word
      _=(NLAVectorSquaredSumProgram.value n 1 (Y+2*n*j) initial.memory:ℂ):=by rw [hBetaValue]
  · exact hp.word.trans hPairValue
  · intro x hAout hBout hPout
    exact (hp.memory x hPout).trans ((hb.memory x (by omega) (by omega)).trans
      (ha.memory x (by omega) (by omega)))
  · intro i hi
    exact (hp.protected_indices i hi).trans ((hb.protected_indices i hi).trans (ha.protected_indices i hi))
  · intro i hi hs hPrivate
    exact (hp.indices i hi hs hPrivate).trans ((hb.indices i hi hs hPrivate).trans (ha.indices i hi hs hPrivate))
  · intro i hi
    exact (hp.registers i hi).trans ((hb.registers i hi).trans (ha.registers i hi))

theorem row_correct {n Xt Y alpha beta pair j : ℕ} (initial : MachineState) (hpc : initial.pc=0)
    (h : RowInputs n Xt Y alpha beta pair j initial) (hj : j<n)
    (hXs : Xt+2*(n*n) ≤ alpha) (hYs : Y+2*(n*n) ≤ alpha)
    (hAB : alpha+2*n ≤ beta) (hBP : beta+2*n ≤ pair) :
    ∃ final,execute bodyProgram (bodyClock n) initial=some final ∧ Halted bodyProgram final ∧
      final.pc=bodySize ∧ RowResult n Xt Y alpha beta pair j initial final := by
  obtain ⟨raw,he,hr⟩:=row_chain initial h hj hXs hYs hAB hBP
  refine ⟨{raw with pc:=bodySize},body_chain_executes initial raw (bodyClock n) hpc he,
    body_halted _ rfl,rfl,?_⟩
  exact {hr with}

end NLALocalIterationCandidateStatisticsRowExecution
end
