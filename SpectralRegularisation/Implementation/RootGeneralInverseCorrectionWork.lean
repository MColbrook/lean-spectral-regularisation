module

public import SpectralRegularisation.Implementation.RootGeneralInverseAlgebraWork

@[expose] public section

/-! Exact identities and norm control for the recovered inverse. The two
thin factors for the correction involve only the returned inverse, G and
the old low-rank update; the new dense coordinate matrix need not be formed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLASourceDiagonalisationAccuracy
  NLAFFTClientCauchyDenseCanonicalData NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator

theorem output_correction {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    {C : Choices D z} {c : MachineState} (scaled : ScaledState C c)
    (η : ℝ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (fine : ∀ j, ‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n))
    (apart : ∀ i j, z j≠D.eigenvals i)
    (V : CMatrix n) (vinv : V*coordinates D.eigenvals z D.Q (rawMatrix c.memory (c.indices 125022) r n)=1) :
    let X:=NLAMatrixMemoryRefinement.readMatrix c.memory (c.indices 91088) n
    let G:=rawMatrix c.memory (c.indices 125022) r n
    let W:=V*D.W₀
    let Δ:=(D.X₀*D.Q)*(G*W-D.F*(D.Sᴴ*D.W₀))
    W*X=1 ∧ X*W=1 ∧ ‖W‖ ≤ 2*D.H^(32*n) ∧
      Δ=(X*diagonal z-D.B*X)*W ∧ Real.sqrt (frobeniusSquared Δ) ≤ η ∧
      D.B+Δ=X*diagonal z*W ∧ (D.B+Δ)*X=X*diagonal z := by
  let X:=NLAMatrixMemoryRefinement.readMatrix c.memory (c.indices 91088) n
  let G:=rawMatrix c.memory (c.indices 125022) r n
  let Y:=coordinates D.eigenvals z D.Q G
  let W:=V*D.W₀
  have xeq : X=D.X₀*Y := scaled.basis.trans (basis_coordinates D z C G scaled.scaled)
  have invs:=original_inverse D.X₀ D.W₀ Y V D.inverse vinv
  have wx : W*X=1 := by rw [xeq];exact invs.1
  have xw : X*W=1:=mul_eq_one_comm.mp wx
  obtain ⟨other,Δ,xo,_,bound,defΔ,small,diagonalized,columns⟩:=physical_correction scaled η hη hη₁ fine
  change X*other=1 at xo
  have unique : W=other := by
    calc
      W = W*(X*other) := by rw [xo,Matrix.mul_one]
      _ = (W*X)*other := (Matrix.mul_assoc _ _ _).symm
      _ = other := by rw [wx,Matrix.one_mul]
  have disp:=coordinates_displacement D.eigenvals z D.Q G apart
  have factors:=correction_factors D z Y V G (mul_eq_one_comm.mp vinv) disp
  have corrected : (X*diagonal z-D.B*X)*W=(D.X₀*D.Q)*(G*W-D.F*(D.Sᴴ*D.W₀)) := by
    rw [xeq]
    simpa only [W,Matrix.sub_mul,Matrix.mul_assoc] using factors
  have formula : Δ=(D.X₀*D.Q)*(G*W-D.F*(D.Sᴴ*D.W₀)) := by
    change Δ=(X*diagonal z-D.B*X)*other at defΔ
    rw [←unique] at defΔ
    exact defΔ.trans corrected
  dsimp only
  refine ⟨wx,xw,?_,corrected.symm,?_,?_,?_⟩
  · change ‖W‖ ≤ _
    rwa [unique]
  · rwa [←formula]
  · change D.B+((D.X₀*D.Q)*(G*W-D.F*(D.Sᴴ*D.W₀)))=X*diagonal z*W
    rw [←formula,unique]
    exact diagonalized
  · rw [←formula]
    exact columns

end NLARootGeneralInverse
end
