module

public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork
public import SpectralRegularisation.Implementation.RootInitialCandidateInputsWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateExecutionWork

@[expose] public section

/-! Produce all three separation guards of the fixed candidate program from the
stored old simple spectrum and the matched-root accuracy estimate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLAFFTClientResolventStoredSourceData NLAPolynomialDegree
  NLAFFTClientCauchyDenseCanonicalData NLARootInitialCandidateInputs

theorem raw_guards {n r s lambda Q F S query X W : ℕ} (D : SourceData n r s)
    (a : MachineState) (stored : Stored D lambda Q F S X W a)
    (oldSimple : Function.Injective D.eigenvals)
    (accurate : ∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ D.H⁻¹^(60*n)) :
    Set.InjOn (NLAPolynomialDegree.readComplex a.memory lambda) (↑(Finset.range n)) ∧
    Set.InjOn (NLAPolynomialDegree.readComplex a.memory query) (↑(Finset.range n)) ∧
    ∀ i j : Fin n,NLAPolynomialDegree.readComplex a.memory query i.val ≠ NLAPolynomialDegree.readComplex a.memory lambda j.val := by
  have hn : Function.Injective (vectorWords n a.memory lambda) := by
    rw [stored.nodes]
    exact oldSimple
  have hz:=NLASourceDiagonalisationAccuracy.source_queries_injective D _ accurate
  refine ⟨injOn_range_of_fin_injective _ hn,injOn_range_of_fin_injective _ hz,?_⟩
  intro i j
  change vectorWords n a.memory query i ≠ vectorWords n a.memory lambda j
  rw [stored.nodes]
  apply NLAResolventVectorAccuracy.source_disk_away D i
  exact (accurate i).trans (NLAResolventCofactorSelection.source_root_accuracy_mem_disk
    (by have := D.dimension; omega) D.H D.H_large)

end NLARootGeneralCandidate
end
