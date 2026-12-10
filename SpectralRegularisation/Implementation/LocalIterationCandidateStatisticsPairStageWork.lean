module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsRowSetupWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsNormStageWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsWordFramesWork

@[expose] public section

/-! Actual eight setters and one ordinary rectangular product. The
one-by-one output is an ordinary bilinear pairing; no conjugation,
inverse, normalization or nonzero premise is introduced. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsPairStage
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAUniformMatrixScheduler NLALocalIterationCandidateStatisticsProgram
open NLALocalIterationCandidateStatisticsData NLALocalIterationCandidateStatisticsCache
open NLALocalIterationCandidateStatisticsRowSetup NLALocalIterationCandidateStatisticsWordFrames

def sources : List Program := [program pairAssignments,NLAGeneralRectangularProductProgram.matrixProgram]
def ticks (n : ℕ) : ℕ := 8+1+(NLAGeneralRectangularProductProgram.clock 1 1 n+1+0)

structure Result (n Xt Y pair j : ℕ) (initial final : MachineState) : Prop where
  word : readComplex final.memory pair j=
    ∑ k∈Finset.range n,readComplex initial.memory Y (n*j+k)*readComplex initial.memory Xt (n*j+k)
  memory : ∀ a : ℕ,(a < pair+2*j ∨ pair+2*j+2 ≤ a) → final.memory a=initial.memory a
  protected_indices : ∀ i,Protected i → final.indices i=initial.indices i
  indices : ∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
    final.indices i=initial.indices i
  registers : ∀ i,67 ≤ i → final.registers i=initial.registers i

theorem pair_store {n Xt Y alpha beta pair j : ℕ} (initial : MachineState)
    (h : RowInputs n Xt Y alpha beta pair j initial)
    (hX : initial.indices 113662=Xt+2*n*j) (hY : initial.indices 113663=Y+2*n*j)
    (hXs : Xt+2*n*j+2*n ≤ pair+2*j) (hYs : Y+2*n*j+2*n ≤ pair+2*j) :
    ∃ final,ChainExecution sources initial (ticks n) final ∧ Result n Xt Y pair j initial final := by
  let ready:=run pairAssignments {initial with pc:=0}
  obtain ⟨heReady,hhReady,_⟩:=program_correct pairAssignments {initial with pc:=0} rfl
  obtain ⟨_,hm,hk,hn,hK,hL,hB⟩:=pair_values (NLALocalIterationCandidateStatisticsCache.RowInputs.pc h 0) hX hY
  obtain ⟨final,he,hh,_,_,_,_,_,_,hWords,hmemory,hi,hr⟩:=
    NLAGeneralRectangularProductRoot.matrixProgram_correct 1 1 n (Y+2*n*j) (Xt+2*n*j) (pair+2*j)
      {ready with pc:=0} rfl hm hk hn hK hL hB (by simpa using hYs) (by simpa using hXs)
  have hReadyM : ready.memory=initial.memory:=run_memory _ _
  refine ⟨final,.cons _ _ initial ready final 8 _ heReady hhReady
    (.cons _ [] ready final final (NLAGeneralRectangularProductProgram.clock 1 1 n) 0 he hh (.nil final)),?_,?_,?_,?_,?_⟩
  · have hw:=hWords 0 (by decide) 0 (by decide)
    simp only [Nat.zero_mul,Nat.zero_add,complex_slot] at hw
    rw [product_row_value,hReadyM] at hw
    exact hw
  · intro a ha
    exact (hmemory a (by simpa only [Nat.mul_one] using ha)).trans (congrFun hReadyM a)
  · intro i hCore
    exact (hi i (by unfold Protected at hCore;omega)).trans
      (assignment_protected pairAssignments (Or.inr (Or.inr rfl)) {initial with pc:=0} i hCore)
  · intro i hLow hSum hPrivate
    exact (hi i hLow).trans
      (assignment_indices pairAssignments (Or.inr (Or.inr rfl)) {initial with pc:=0} i hLow hSum hPrivate)
  · intro i hLow
    exact (hr i (by omega)).trans (congrFun (run_reals pairAssignments {initial with pc:=0}) i)

end NLALocalIterationCandidateStatisticsPairStage
end
