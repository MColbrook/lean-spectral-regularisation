module

public import SpectralRegularisation.Implementation.RootBatchComputedThinMagnitudeWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationLowNumeratorCompactedProgram
  NLALocalIterationLowNumeratorCompactionMeaning NLALocalIterationLowNumeratorFactorization NLALocalIterationLowNumeratorGSData
  NLALocalIterationMixedMomentContraction

def storedCoefficientBound (a f : MachineState) (q : ℕ) : Prop :=
  ∀ (N b : ℕ),1≤N → a.indices 0≤N → ∀ (c : Fin (a.indices 1)→ℂ) (z : ℂ) (poles coord : Fin (a.indices 0)→ℂ),
    (∀ i,matApply (sourceMatrix a) c i=(z-poles i)*coord i) →
    (∀ i,‖z-poles i‖≤4) → (∀ i,‖coord i‖≤2*groupScale b) →
    ∀ k : Fin q,‖∑ j : Fin (a.indices 1),NLAPolynomialDegree.readComplex f.memory (f.indices 132780)
      (k.val*a.indices 1+j.val)*c j‖≤16*(N:ℝ)*groupScale b

/-- The coefficient bound holds for every admissible normalized cofactor
of a later target, using the physically published ordinary H entries. -/
theorem prepare_conditioned_factor (a : MachineState) (pc : a.pc=0)
    (source : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31) :
    ∃ t f q,execute prepareGroupFactor t a=some f ∧ Halted prepareGroupFactor f ∧
      t≤2200*(a.indices 0+1)*(a.indices 1+1)^2 ∧ f.indices 132853=q ∧
      q≤min (a.indices 0) (a.indices 1) ∧ storedCoefficientBound a f q :=by
  obtain ⟨t,g,q,run,hh,cost,le,_,_,_,res⟩:=construct_group_factors_with_output a pc source
  obtain ⟨v,f,ex,he,ct,_,rank,_,_,_,_,_,_,H,_⟩:=convert_factor a g q res
  have limit : t+1+v≤2200*(a.indices 0+1)*(a.indices 1+1)^2:=by
    unfold NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound at ct
    have x:=Nat.mul_le_mul_left (a.indices 0) (le.trans (min_le_right _ _))
    ring_nf at cost ct ⊢;omega
  refine ⟨_,_,q,execute_sequence _ _ _ _ _ _ _ run hh ex,halted_sequence _ _ _ he,limit,rank,le,?_⟩
  intro N b n1 d c z poles coord num near amp k
  have bound:=computed_thin_magnitude res c n1 d z poles coord num near amp k
  have eq : (∑ j : Fin (a.indices 1),NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k.val*a.indices 1+j.val)*c j)=
      matApply (NLALocalIterationLowNumeratorCompactionMeaning.H a q g) c k:=by
    unfold matApply;apply Finset.sum_congr rfl;intro j _
    rw [H k.val k.isLt j.val j.isLt];rfl
  change ‖∑ j : Fin (a.indices 1),NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k.val*a.indices 1+j.val)*c j‖≤_
  rw [eq];exact bound
end NLARootBatch.Packed
end
