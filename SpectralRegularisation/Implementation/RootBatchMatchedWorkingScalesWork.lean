module

public import SpectralRegularisation.Implementation.RootBatchEstimatedNormWork
public import SpectralRegularisation.Implementation.RootBatchMatchedVectorSlackWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open NLAResolventVectorAccuracy NLAResolventTrueVectors NLAResolventVectorAlgebra
open scoped Matrix.Norms.L2Operator

theorem selected_working_scales {n r s : ℕ} (D : SourceData n r s) (i : Fin n) (z : ℂ)
    (close : ‖z-D.μ i‖≤D.H⁻¹^(60*n)) (a b : Fin r) (c d : Fin s)
    (right : ∀ k l,‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖≤‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (left : ∀ k l,‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖≤‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖)
    (A B P Q : ℝ)
    (al : 19*‖sourceRight D z b‖^2/20≤A) (ah : A≤21*‖sourceRight D z b‖^2/20)
    (bl : 19*‖sourceLeft D z c‖^2/20≤B) (bh : B≤21*‖sourceLeft D z c‖^2/20)
    (pw : P≤2*Real.sqrt A) (qw : Q≤2*Real.sqrt B) :
    P≤4*‖sourceRight D (D.μ i) b‖ ∧ Q≤4*‖sourceLeft D (D.μ i) c‖ := by
  have x:=source_resolvent_vector_accuracy D i z close a b c d right left
  have hA:=estimated_norm_quarter D.dimension (norm_nonneg _) (norm_nonneg _) x.2.2.1 al ah
  have hB:=estimated_norm_quarter D.dimension (norm_nonneg _) (norm_nonneg _) x.2.2.2.1 bl bh
  constructor <;> linarith only [pw,qw,hA.2.2,hB.2.2,norm_nonneg (sourceRight D (D.μ i) b), norm_nonneg (sourceLeft D (D.μ i) c)]
end NLARootBatch
end
