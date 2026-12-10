module

public import SpectralRegularisation.Implementation.RootGeneralCandidateCoordinatesWork

@[expose] public section

/-! Accurate matched queries make the original change of basis invertible.
The auxiliary Cauchy matrices are also invertible from their actual nodes,
so the fixed structured-inverse caller needs no inverse witness as input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLAResolventVectorAlgebra
  NLASourceDiagonalisationAccuracy NLAAuxiliaryCauchyNodes
open scoped Matrix.Norms.L2Operator

theorem query_norm_le_three {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (hz : ∀ i,‖z i-D.μ i‖ ≤ D.H⁻¹^(60*n)) (i : Fin n) : ‖z i‖ ≤ 3 := by
  have he:=(hz i).trans (source_inverse_power_half D (60*n) (by have:=D.dimension;omega))
  have ht:=norm_add_le (z i-D.μ i) (D.μ i)
  rw [sub_add_cancel] at ht
  linarith [current_root_norm D i]

theorem auxiliary_unit {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ) (C : Choices D z)
    (G : Matrix (Fin r) (Fin n) ℂ)
    (g : ∀ k j,G k j=(rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (C.rightCol j)/(C.estimate j : ℂ))
    (oldSimple : Function.Injective D.eigenvals)
    (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (fine : ∀ i,‖z i-D.μ i‖ ≤ η*D.H⁻¹^(100*n)) :
    IsUnit (coordinates D.eigenvals z D.Q G) ∧
    IsUnit (cauchyArray (shiftedNodes 8) D.eigenvals*coordinates D.eigenvals z D.Q G*
      cauchyArray z (shiftedNodes 12)) := by
  have hz : ∀ i,‖z i-D.μ i‖ ≤ D.H⁻¹^(60*n) :=
    fun i=>(fine i).trans (source_radius_100_le_60 D η hη hη1)
  obtain ⟨V,_,hx,hv,_⟩:=source_explicit_accuracy_correction C η hη hη1 fine
  have uc : IsUnit (candidateBasis C) := ⟨⟨_,V,hx,hv⟩,rfl⟩
  have uw : IsUnit D.W₀ := ⟨⟨_,D.X₀,D.inverse,mul_eq_one_comm.mp D.inverse⟩,rfl⟩
  have y : D.W₀*candidateBasis C=coordinates D.eigenvals z D.Q G := by
    rw [basis_coordinates D z C G g,←Matrix.mul_assoc,D.inverse,one_mul]
  have uy:=uw.mul uc
  rw [y] at uy
  have hL : IsUnit (cauchyArray (shiftedNodes 8) D.eigenvals) :=
    reference_auxiliary_isUnit D.eigenvals oldSimple D.referenceNorm
  have hR : IsUnit (cauchyArray z (shiftedNodes 12)) :=
    query_auxiliary_isUnit z (source_queries_injective D z hz) (query_norm_le_three D z hz)
  exact ⟨uy,(hL.mul uy).mul hR⟩

end NLARootGeneralCandidate
end
