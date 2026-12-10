module

public import SpectralRegularisation.Implementation.RootBatchQRSignCoordinateMeshWork
public import SpectralRegularisation.Implementation.RootBatchQRSignMatrixEntriesWork
public import SpectralRegularisation.Implementation.RootBatchQuantizedCoordinatesWork
public import SpectralRegularisation.Implementation.RootBatchReconstructedDirectionErrorsWork
public import SpectralRegularisation.Implementation.RootBatchGeneralCachedProxyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open Matrix WithLp DeterministicSpectralRegularisation NLARootBatch.Gather NLARootBatch.Proxy NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem rounded_reference_accurate {n L : ℕ} (k : Fin n→ℕ) (floor : ∀ i,42+10*L≤7*k i) (X W : CMatrix n) :
    (∀ i j,|(roundedReferenceW k W i j).re-(W i j).re|≤signCoordinateMesh L) ∧
    (∀ i j,|(roundedReferenceW k W i j).im-(W i j).im|≤signCoordinateMesh L) ∧
    (∀ i j,|(roundedReferenceX k X j i).re-(X j i).re|≤signCoordinateMesh L/(2:ℝ)^(k i)) ∧
    ∀ i j,|(roundedReferenceX k X j i).im-(X j i).im|≤signCoordinateMesh L/(2:ℝ)^(k i):=by
  have w (i : Fin n) (x : ℝ) : |signMatrixWord (k i) false x-x|≤signCoordinateMesh L:=
    (sign_matrix_word_error (k i) false x).trans (reference_group_mesh (floor i)).1
  have v (i : Fin n) (x : ℝ) : |signMatrixWord (k i) true x-x|≤signCoordinateMesh L/(2:ℝ)^(k i):=by
    have out:=(sign_matrix_word_error (k i) true x)
    simpa only [signMatrixScale,ite_true,one_mul,groupScale,Nat.cast_pow,Nat.cast_ofNat] using out.trans (by
      simpa only [signMatrixScale,ite_true,one_mul,groupScale,Nat.cast_pow,Nat.cast_ofNat] using (reference_group_mesh (floor i)).2)
  exact ⟨fun i j=>w i _,fun i j=>w i _,fun i j=>v i _,fun i j=>v i _⟩

theorem rounded_reference_sign_directions {n L : ℕ} (k : Fin n→ℕ) (floor : ∀ i,42+10*L≤7*k i) (dim : n≤2^L)
    (X W : CMatrix n) (inverse : X*W=1) (u v : EuclideanSpace ℂ (Fin n))
    (us : ∀ i,‖u i‖≤1) (vs : ∀ i,‖v i‖≤1) (cols : ∀ i,‖basisColumn X i‖≤2)
    (rows : ∀ i,‖basisDualRow W i‖≤(2:ℝ)^(k i)) :
    ‖u-realisedLeft X (roundedReferenceW k W *ᵥ (fun j=>u j))‖≤signEps n L ∧
    ‖v-realisedRight W ((fun j=>star (v j)) ᵥ* roundedReferenceX k X)‖≤signEps n L:=by
  obtain ⟨wr,wi,xr,xi⟩:=rounded_reference_accurate k floor X W
  obtain ⟨ac,bc⟩:=quantized_coordinates X W (roundedReferenceX k X) (roundedReferenceW k W) (fun j=>u j) (fun j=>v j)
    k (signCoordinateMesh L) us vs wr wi xr xi
  exact reconstructed_error X W inverse u v _ _ k _ _ (by unfold signCoordinateMesh;positivity) (reference_mesh_budget dim) ac bc cols rows

end NLARootBatch.Packed
end
