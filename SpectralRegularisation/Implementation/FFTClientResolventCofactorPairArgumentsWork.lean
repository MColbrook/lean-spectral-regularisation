module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairArgumentsWork; original source SHA256
6a70acdfda029f88877ae481deda505417b3a665b6430353da4e2bf237ce9546. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData NLAFFTClientResolventCofactorPairMetadata

theorem right_arguments (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (h : Cache n r s lambda Q F S queries count B state) :
    let t:=prepared radix 2 3 rightAssignments state
    t.indices 47600=n ∧ t.indices 47601=r ∧ t.indices 47602=lambda ∧
      t.indices 47603=F ∧ t.indices 47604=B ∧ t.indices 47605=Q ∧
      t.indices 47606=adjointEnd n s S B ∧ t.indices 47608=s ∧
      t.indices 47609=count ∧ t.indices 47610=queries := by
  simp [prepared_index,rightAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.F_eq,h.Q_eq,h.B_eq,h.queries_eq,h.count_eq,
    h.adjointEnd_eq,h.zero_eq]

theorem left_arguments (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (h : Cache n r s lambda Q F S queries count B state)
    (hBase : state.indices 15=rightBase radix n r s count S B)
    (hVectorEnd : state.indices 16=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B))
    (hEnd : state.indices 17=rightEnd radix n r s count S B) :
    let t:=prepared radix 4 5 leftAssignments state
    t.indices 47600=n ∧ t.indices 47601=s ∧ t.indices 47602=lambda ∧
      t.indices 47603=Q ∧ t.indices 47604=F ∧ t.indices 47605=B ∧
      t.indices 47606=rightEnd radix n r s count S B ∧ t.indices 47608=r ∧
      t.indices 47609=count ∧ t.indices 47610=queries ∧
      t.indices 57504=rightBase radix n r s count S B ∧
      t.indices 57505=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B) ∧
      t.indices 57506=rightEnd radix n r s count S B := by
  simp [prepared_index,leftAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.F_eq,h.Q_eq,h.B_eq,h.queries_eq,h.count_eq,
    h.zero_eq,hBase,hVectorEnd,hEnd]

end NLAFFTClientResolventCofactorPairArguments
