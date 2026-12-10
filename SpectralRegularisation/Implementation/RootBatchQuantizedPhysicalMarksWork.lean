module

public import SpectralRegularisation.Implementation.RootBatchQuantizedCoordinatesWork
public import SpectralRegularisation.Implementation.RootBatchReconstructedDirectionErrorsWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalRealisedSetWork

@[expose] public section

/-! The two quantized matrix products used by the source algorithm give
the actual-direction guarantee on the matched true spectral nodes,
including the paper's epsilon, both norm bounds and distinct mass. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem quantized_physical_marks {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (data : GatherInput p D z a) (mass : PhysicalMass p D z a f)
    (X W Xhat What : CMatrix n) (xw : X*W=1) (k : Fin n→ℕ)
    (cols : ∀ i,‖basisColumn X i‖≤2) (rows : ∀ i,‖basisDualRow W i‖≤(2:ℝ)^(k i))
    (e : ℝ) (ep : 0≤e) (mesh : e≤signEps n p.L/(16*(n:ℝ)^2))
    (wre : ∀ i j,|(What i j).re-(W i j).re|≤e) (wim : ∀ i j,|(What i j).im-(W i j).im|≤e)
    (xre : ∀ i j,|(Xhat j i).re-(X j i).re|≤e/(2:ℝ)^(k i))
    (xim : ∀ i j,|(Xhat j i).im-(X j i).im|≤e/(2:ℝ)^(k i)) :
    let U:=physicalU n a f
    let V:=physicalV n a f
    let u:=realisedLeft X (What *ᵥ (fun j=>U j))
    let v:=realisedRight W ((fun j=>star (V j)) ᵥ* Xhat)
    ‖U-u‖≤signEps n p.L ∧ ‖V-v‖≤signEps n p.L ∧ ‖u‖≤1 ∧ ‖v‖≤1 ∧
      ∃ S : Finset (Fin n), (a.indices 107700:ℝ)/25 ≤ S.card ∧
        ∀ i∈S, M p<trueRatio D i ∧ ‖polynomialProjector D.B D.μ i‖/((2:ℝ)^13*n)≤
          ‖projectorOverlap (polynomialProjector D.B D.μ i) (fun j=>u j) (fun j=>v j)‖ := by
  dsimp only
  let U:=physicalU n a f
  let V:=physicalV n a f
  obtain ⟨_,_,un,vn,_⟩:=physical_projector_set p D z a f data mass
  have us (i : Fin n) : ‖U i‖≤1:=(PiLp.norm_apply_le U i).trans (by linarith)
  have vs (i : Fin n) : ‖V i‖≤1:=(PiLp.norm_apply_le V i).trans (by linarith)
  obtain ⟨ac,bc⟩:=quantized_coordinates X W Xhat What (fun j=>U j) (fun j=>V j) k e us vs wre wim xre xim
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by have:=D.dimension;omega)
  have bound:=(le_div_iff₀ (by positivity : 0<16*(n:ℝ)^2)).mp mesh
  have cap : 4*(n:ℝ)^2*e≤signEps n p.L:=by nlinarith only [bound,mul_nonneg (sq_nonneg (n:ℝ)) ep]
  obtain ⟨left,right⟩:=reconstructed_error X W xw U V _ _ k e _ ep cap ac bc cols rows
  obtain ⟨S,sz,l,r,hs⟩:=physical_realised_set p D z a f data mass _ _ left right
  exact ⟨left,right,l,r,S,sz,hs⟩

end NLARootBatch.Gather
end
