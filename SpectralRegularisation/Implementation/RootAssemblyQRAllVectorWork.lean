module

public import SpectralRegularisation.Implementation.RootAssemblyQRWholeFactorWork
public import SpectralRegularisation.Implementation.RootAssemblyQRWeightedReconstructionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

/-- Multiplication by a matrix is the same finite synthesis of its stored
columns that appears in the manuscript's dual-weighted estimate. -/
theorem synthesize_columns {n:ℕ} (M:Matrix (Fin n) (Fin n) ℂ) (y:EuclideanSpace ℂ (Fin n)):
    (∑ i:Fin n,y i • (WithLp.toLp 2 (fun j=>M j i):EuclideanSpace ℂ (Fin n)))=columnMap M y:=by
  have h:=congrArg (columnMap M) ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr y)
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,columnMap_on_basis] using h

theorem all_vector_qr_estimates {n:ℕ} (X Q R:Matrix (Fin n) (Fin n) ℂ) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (minimum:ℕ) (floor:∀ i,minimum≤b i)
    (biorth:∀ i j,w i (WithLp.toLp 2 (fun r=>X r j))=if i=j then 1 else 0)
    (cert:QRPrefix le_rfl (fun j=>WithLp.toLp 2 (fun r=>X r j)) b Q R):
    (∀ y:EuclideanSpace ℂ (Fin n),‖columnMap (Q*R) y-columnMap X y‖≤
      (∑ i:Fin n,(columnAccuracy (b i))^8*‖w i‖)*‖columnMap X y‖) ∧
    ‖(Qᴴ*Q-1:Matrix (Fin n) (Fin n) ℂ)‖≤(n:ℝ)*(columnAccuracy minimum)^2:=by
  constructor
  · intro y
    have bound:=weighted_column_reconstruction (fun j=>WithLp.toLp 2 (fun r=>X r j)) (rebuiltColumn Q R) w
      (fun i=>(columnAccuracy (b i))^8) biorth cert.reconstruction (fun i=>y i)
    simpa only [rebuiltColumn,synthesize_columns] using bound
  · have entry (i j:Fin n) (ij:i≤j):‖(Qᴴ*Q-1:Matrix (Fin n) (Fin n) ℂ) i j‖≤(columnAccuracy minimum)^2:=by
      apply (cert.gram i j ij).trans
      apply pow_le_pow_left₀ (by unfold columnAccuracy;positivity)
      unfold columnAccuracy
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (floor j))
    have bound:=gram_bound_of_entries Q (sq_nonneg (columnAccuracy minimum)) entry
    rw [columnMap_gram,Matrix.l2_opNorm_toEuclideanCLM] at bound
    exact bound
end NLARootMixedQR
end
