module

public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientControlWork
public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientLayoutWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixCoefficientEvaluation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialMatrixCoefficientProgram NLAPolynomialMatrixCoefficientData
open NLAPolynomialMatrixCoefficientControl NLAPolynomialMatrixCoefficientLayout
variable {q R : ℕ}

def evaluationSource (right : Bool) (a b : ℕ) : ℕ := if right then b else a
def evaluationBase (right : Bool) (B k N : ℕ) : ℕ := if right then rightBase B k N else leftBase B k N
def setupBlock (right : Bool) : ℕ := if right then 3 else 1
def kernelBlock (right : Bool) : ℕ := if right then 4 else 2
def nextBlock (right : Bool) : ℕ := if right then 5 else 3
def assignments (right : Bool) : List Assignment := if right then rightAssignments else leftAssignments

/-- Both actual evaluation phases, distinguished only by their fixed code
locations. The caller supplies ordinary coefficient words, not values. -/
theorem evaluation_phase (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (right : Bool) (k N a b B : ℕ) (hK : 2 ≤ K) (p : ℕ → Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address K scheme (setupBlock right))
    (hc : Cached k N a b B s)
    (hBefore : evaluationSource right a b+2*(k*k)*N ≤ B)
    (hd : ∀ entry<k*k, (p entry).degree<(N:WithBot ℕ))
    (hCoeffs : NLAPolynomialArrayEvaluationData.Coefficients s.memory
      (evaluationSource right a b) (k*k) N p) :
    ∃ ticks t, execute (coefficientProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme (nextBlock right) ∧
      ticks ≤ (k*k)*(NLAPolynomialMultipointExecution.multipointClock K N (samples N)+19*samples N+34)+23 ∧
      Cached k N a b B t ∧
      NLAPolynomialArrayEvaluationData.Values t.memory (evaluationBase right B k N) (k*k) (samples N) p ∧
      (∀ z, z<evaluationBase right B k N → t.memory z=s.memory z) ∧
      (∀ z, (z<evaluationBase right B k N ∨ evaluationBase right B k N+2*(k*k)*samples N ≤ z) →
        (z<nodeBase B k N ∨ nodeBase B k N+2*samples N ≤ z) →
        (z<scalarArena B k N ∨ NLAIntegerNodeMultipoint.endAddress K N (samples N) (scalarArena B k N) ≤ z) →
        t.memory z=s.memory z) ∧
      (∀ i, 10000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hSetup,hpcReady,hcReady,hReadyEq,hReadyMem,hReadyReals,hReadyHigh⟩ :=
    assignments_execute K scheme (setupBlock right) (kernelBlock right) (assignments right)
      (by cases right <;> decide) (by cases right <;> rfl)
      (by cases right <;> decide) k N a b B s hpc hc
  have hReadyRegs : ready.indices 0=k*k ∧ ready.indices 1=N ∧ ready.indices 2=samples N ∧
      ready.indices 15=evaluationSource right a b ∧ ready.indices 16=evaluationBase right B k N ∧
      ready.indices 18=nodeBase B k N ∧ ready.indices 17=scalarArena B k N := by
    rw [hReadyEq]
    cases right
    · exact left_ready k N a b B s hc
    · exact right_ready k N a b B s hc
  obtain ⟨hE,hN,hL,hSource,hOutput,hNodes,hArena⟩ := hReadyRegs
  have ho : evaluationBase right B k N=leftBase B k N ∨ evaluationBase right B k N=rightBase B k N := by
    cases right
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hInputs := evaluation_inputs B k N (evaluationSource right a b) (evaluationBase right B k N)
    p {ready with pc:=0} hBefore ho hd (by simpa only [hReadyMem] using hCoeffs)
  obtain ⟨te,final,he,hh,ht,hValues,hFinalCoeffs,hMem,hIdx,hReals⟩ :=
    NLAPolynomialArrayEvaluationLoop.arrayProgram_correct K (k*k) N (samples N)
      (evaluationSource right a b) (evaluationBase right B k N) (nodeBase B k N) (scalarArena B k N)
      hK p {ready with pc:=0} hInputs rfl hE hN hL hSource hOutput hNodes hArena
  have hCall := execute_call K scheme (kernelBlock right) (nextBlock right)
    (NLAPolynomialArrayEvaluationProgram.arrayProgram K) (by cases right <;> decide)
    (by cases right <;> rfl) ready final hpcReady te he hh
  have hExec : execute (coefficientProgram K scheme) ((assignments right).length+1+(te+1)) s=
      some (callResult K scheme (kernelBlock right) (nextBlock right) final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  have hHigh (i : ℕ) (hi : 10000 ≤ i) :
      (callResult K scheme (kernelBlock right) (nextBlock right) final).indices i=s.indices i :=
    (hIdx i (by omega)).trans (hReadyHigh i hi)
  refine ⟨(assignments right).length+1+(te+1),callResult K scheme (kernelBlock right) (nextBlock right) final,
    hExec,rfl,?_,cached_transfer k N a b B s _ hc hHigh,hValues,?_,?_,hHigh,?_⟩
  · have hLength : (assignments right).length=7 := by cases right <;> rfl
    omega
  · intro z hz
    have hBeforeNodes := values_end_before_nodes B k N (evaluationBase right B k N) ho
    have hBeforeArena : nodeBase B k N ≤ scalarArena B k N := by dsimp only [scalarArena];omega
    exact (hMem z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans (congrFun hReadyMem z)
  · intro z hzo hzn hza
    exact (hMem z hzo hzn hza).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAPolynomialMatrixCoefficientEvaluation
