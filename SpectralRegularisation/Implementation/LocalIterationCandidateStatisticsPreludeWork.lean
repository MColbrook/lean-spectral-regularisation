module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsInitialWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsControlWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsGeometryWork

@[expose] public section

/-! The raw prelude actually saves the low metadata and transposes X.
The zero prefix is constructed from the returned words and frames;
no transposed input or prepared execution is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsPrelude
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatisticsCache NLALocalIterationCandidateStatisticsInitial
open NLALocalIterationCandidateStatisticsGeometry

theorem prelude_correct (initial : MachineState) (hp : initial.pc=0)
    (hX : initial.indices 15+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute statisticsProgram ticks initial=some final ∧ final.pc=address 2 ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (initial.indices 0) (initial.indices 0)+42 ∧
      Cache initial 0 final ∧ Prefix initial 0 final := by
  let n:=initial.indices 0
  let B:=initial.indices 31
  let X:=initial.indices 15
  let Xt:=transposeBase n B
  let a:=prepared 0 1 initialAssignments initial
  have heA:=setup_execution 0 1 initialAssignments (by decide) rfl initial (by change initial.pc=0;exact hp)
  change execute statisticsProgram (40+1) initial=some a at heA
  have ca : Cache initial 0 a := by
    have h:=NLALocalIterationCandidateStatisticsCache.Cache.initial_pc (initial_cache {initial with pc:=0})
    exact {h with}
  have hIn : NLAOrdinaryRectangularTransposeData.Inputs n n X Xt {a with pc:=0} := by
    have h:=initial_transpose_inputs {initial with pc:=0}
    exact {h with}
  have hSeparated : NLAOrdinaryRectangularTransposeData.Separated n n X Xt := by
    right
    change X+2*n*(n+1) ≤ B+2*n
    change X+2*(n*n) ≤ B at hX
    nlinarith only [hX]
  obtain ⟨tt,t,heT,hhT,_,ht,_,_,_,_,hWords,hmT,hiT,hrT⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct n n X Xt hSeparated
      {a with pc:=0} rfl hIn
  let final:=callResult 1 2 t
  have heT':=execute_call 1 2 NLAOrdinaryRectangularTransposeProgram.transposeProgram
    (by decide) rfl a t rfl tt heT hhT
  have hc : Cache initial 0 final :=
    NLALocalIterationCandidateStatisticsCache.Cache.transfer ca (fun i hi=>hiT i (by unfold Protected at hi;omega))
  have hMA : a.memory=initial.memory:=prepared_memory _ _ _ _
  have hI (i : ℕ) (hi : 47200 ≤ i) (hSum : i<59000 ∨ 59106 ≤ i)
      (hPrivate : i<113600 ∨ 113700 ≤ i) : a.indices i=initial.indices i := by
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  refine ⟨40+1+(tt+1),final,?_,rfl,?_,hc,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heA,Option.bind_some]
    exact heT'
  · change 40+1+(tt+1) ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock n n+42
    omega
  · intro j hj
    omega
  · intro j hj
    omega
  · intro j hj
    omega
  · intro i j
    have hw:=hWords i.val i.isLt j.val j.isLt
    change readComplex t.memory Xt (n*i.val+j.val)=readComplex a.memory X (n*j.val+i.val) at hw
    rw [hMA] at hw
    exact hw
  · intro x hx
    apply Eq.trans (hmT x ?_) (congrFun hMA x)
    rcases hx with hx|hx
    · exact Or.inl (hx.trans_le (array_order n B).1)
    · right
      change finalEnd n B ≤ x at hx
      unfold finalEnd pairingBase betaBase alphaBase at hx
      nlinarith only [hx]
  · intro i hi hSum hPrivate
    exact (hiT i (by omega)).trans (hI i hi hSum hPrivate)
  · intro i hi
    exact (hrT i (by omega)).trans (congrFun (prepared_registers 0 1 initialAssignments initial) i)

end NLALocalIterationCandidateStatisticsPrelude
end
