module

public import SpectralRegularisation.Implementation.RootGeneralCandidateScaledStagesWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateAuxiliaryWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateAuxiliaryUnitWork

@[expose] public section

/-! Read all mathematical certificates from the physical scaled output.
The estimates and basis are computed by the machine. Existence of the
mathematical inverse and correction is distinct from executing their
subsequent construction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLASourceDiagonalisationAccuracy
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLAAuxiliaryCauchyNodes
  NLAStructuredCorrection NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator

theorem physical_correction {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    {C : Choices D z} {f : MachineState} (h : ScaledState C f) (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (fine : ∀ j,‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    let X:=NLAMatrixMemoryRefinement.readMatrix f.memory (f.indices 91088) n
    ∃ W Δ : CMatrix n,X*W=1 ∧ W*X=1 ∧ ‖W‖ ≤ 2*D.H^(32*n) ∧
      Δ=(X*diagonal z-D.B*X)*W ∧ Real.sqrt (frobeniusSquared Δ) ≤ η ∧
      D.B+Δ=X*diagonal z*W ∧ (D.B+Δ)*X=X*diagonal z := by
  dsimp only
  rw [h.basis]
  exact source_explicit_accuracy_correction C η hη hη1 fine

theorem physical_auxiliary {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    {C : Choices D z} {f : MachineState} (h : ScaledState C f) (oldSimple : Function.Injective D.eigenvals)
    (η : ℝ) (hη : 0≤η) (hη1 : η≤1) (fine : ∀ j,‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    let G:=rawMatrix f.memory (f.indices 125022) r n
    let Y:=coordinates D.eigenvals z D.Q G
    let L:=cauchyArray (shiftedNodes 8) D.eigenvals
    let U:=cauchyArray z (shiftedNodes 12)
    NLAMatrixMemoryRefinement.readMatrix f.memory (f.indices 91088) n=D.X₀*Y ∧ IsUnit Y ∧
      IsUnit (L*Y*U) ∧ diagonal (shiftedNodes 8)*(L*Y*U)-(L*Y*U)*diagonal (shiftedNodes 12)=
        auxiliaryLeft L Y D.Q*auxiliaryRight Y U G := by
  dsimp only
  let G:=rawMatrix f.memory (f.indices 125022) r n
  have hz : ∀ j,‖z j-D.μ j‖ ≤ D.H⁻¹^(60*n) := fun j=>(fine j).trans (source_radius_100_le_60 D η hη hη1)
  have units:=auxiliary_unit D z C G h.scaled oldSimple η hη hη1 fine
  refine ⟨h.basis.trans (basis_coordinates D z C G h.scaled),units.1,units.2,?_⟩
  apply auxiliary_displacement
  · intro i j
    exact shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (D.referenceNorm j) i
  · intro i j
    exact source_disk_away D j _ ((hz j).trans (NLAResolventCofactorSelection.source_root_accuracy_mem_disk
      (by have := D.dimension;omega) D.H D.H_large)) i
  · intro i j
    exact (shiftedNodes_apart_of_norm_bound 12 3 (by norm_num) (by norm_num) _ (query_norm_le_three D z hz i) j).symm

end NLARootGeneralCandidate
end
