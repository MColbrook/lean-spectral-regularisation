module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactedProgramWork
public import SpectralRegularisation.Implementation.RootBatchFormedOriginalRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLALocalIterationLowNumeratorCompactedProgram
  NLALocalIterationLowNumeratorCompactionMeaning NLALocalIterationLowNumeratorLayout
  NLALocalIterationLowNumeratorFactorization NLALocalIterationLowNumeratorGSData

def generatedBasis (a f : MachineState) (i k : ℕ) : ℂ:=
  star (NLAPolynomialDegree.readComplex f.memory (compactBasisStar (a.indices 0) (a.indices 1) (a.indices 31)) (k*a.indices 0+i))
def generatedThin (a f : MachineState) (k j : ℕ) : ℂ:=
  NLAPolynomialDegree.readComplex f.memory (NLALocalIterationLowNumeratorLayout.compactCoefficients (a.indices 0) (a.indices 1) (a.indices 31)) (k*a.indices 1+j)

theorem compact_factor_clock (d r : ℕ) : clock d r≤2000*(d+1)*(r+1)^2 := by
  unfold clock NLALocalIterationLowNumeratorPaddedGSProgram.clock NLALocalIterationLowNumeratorInitializationProgram.clock
    NLALocalIterationLowNumeratorInitializationProgram.arenaWords NLALocalIterationLowNumeratorGSBodyProgram.clock
    NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound NLALocalIterationLowNumeratorCompactionProgram.bodyClock
  ring_nf;omega

/-- The existing exact Gram-Schmidt and rank-compaction implementation supplies
the raw thin-factor premise from an ordinary source matrix. The factor arrays
are the ones physically produced at the compact arena offsets. -/
theorem construct_group_factors_with_output (a : MachineState) (pc : a.pc=0)
    (source : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31) :
    ∃ t f q,execute compactedProgram t a=some f ∧ Halted compactedProgram f ∧
      t≤2000*(a.indices 0+1)*(a.indices 1+1)^2 ∧ q≤min (a.indices 0) (a.indices 1) ∧
      (∀ i<a.indices 0,∀ j<a.indices 1,
        NLAPolynomialDegree.readComplex a.memory (a.indices 15) (i*a.indices 1+j)=
        ∑ k∈Finset.range q,generatedBasis a f i k*generatedThin a f k j) ∧
      (∀ i<a.indices 0,∀ k<q,‖generatedBasis a f i k‖≤1) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ Result a q f := by
  obtain ⟨t,f,q,ex,done,cost,h⟩:=NLALocalIterationLowNumeratorCompactedProgram.program_correct a pc source
  refine ⟨t,f,q,ex,done,cost.trans (compact_factor_clock ..),h.factors.rank_bound,?_,?_,(fun x hx=>h.memory x (Or.inl hx)),h⟩
  · intro i hi j hj
    have fac:=congrFun (congrFun h.factors.factor (⟨i,hi⟩:Fin (a.indices 0))) (⟨j,hj⟩:Fin (a.indices 1))
    rw [Matrix.mul_apply] at fac
    change NLAPolynomialDegree.readComplex a.memory (a.indices 15) (i*a.indices 1+j)=
      ∑ k : Fin q,generatedBasis a f i k*generatedThin a f k j at fac
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>generatedBasis a f i k*generatedThin a f k j)] at fac
    exact fac
  · intro i hi k hk
    let u:=U a q f
    let k' : Fin q:=⟨k,hk⟩
    let i' : Fin (a.indices 0):=⟨i,hi⟩
    have pos (j : Fin (a.indices 0)) (_ : j∈Finset.univ) : 0≤Complex.normSq (u j k'):=Complex.normSq_nonneg _
    have le : Complex.normSq (u i' k')≤columnSquare u k':=Finset.single_le_sum pos (Finset.mem_univ i')
    have cap : columnSquare u k'≤1:=(h.factors.norms_actual k') ▸ (h.factors.norms_window k').2
    rw [Complex.normSq_eq_norm_sq] at le
    change ‖u i' k'‖≤1
    nlinarith only [le,cap,norm_nonneg (u i' k')]
theorem construct_group_factors (a : MachineState) (pc : a.pc=0)
    (source : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31) :
    ∃ t f q,execute compactedProgram t a=some f ∧ Halted compactedProgram f ∧
      t≤2000*(a.indices 0+1)*(a.indices 1+1)^2 ∧ q≤min (a.indices 0) (a.indices 1) ∧
      (∀ i<a.indices 0,∀ j<a.indices 1,
        NLAPolynomialDegree.readComplex a.memory (a.indices 15) (i*a.indices 1+j)=
        ∑ k∈Finset.range q,generatedBasis a f i k*generatedThin a f k j) ∧
      (∀ i<a.indices 0,∀ k<q,‖generatedBasis a f i k‖≤1) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,f,q,ex,hh,cost,rank,factor,bounds,old,_⟩:=construct_group_factors_with_output a pc source
  exact ⟨t,f,q,ex,hh,cost,rank,factor,bounds,old⟩
end NLARootBatch.Packed
end
