module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimePublicationWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeFlatMeaningWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeMatrixMeaningWork

@[expose] public section

/-! Complete current-state meaning of the approved fixed old-pole runtime.
No historical scalar/vector/product becomes an external input premise:
the endpoint constructs the historical pipeline and this theorem transports
all its conclusions to the actual published state and current physical words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeMeaning
open DeterministicSpectralRegularisation
  NLARootOldPoleInitialRuntimePipeline NLARootOldPoleInitialRuntimePublication
  NLARootOldPoleInitialRuntime

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem published_result (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hB : initial.indices 91086+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    Result q R initial (published updated) := by
  have hM:=NLARootOldPoleInitialRuntimePublication.metadata h
  have hFrame:=NLARootOldPoleInitialRuntimePublication.external_frame h
  have hS:=NLARootOldPoleInitialRuntimePublication.scalar_values h
  have hF:NLARootOldPoleInitialRuntimeFlatMeaning.Certificate initial (published updated):=
    (NLARootOldPoleInitialRuntimeFlatMeaning.flat_certificate h).transfer
      (high_index updated 91092 (by decide)) (memory updated) (congrFun (reals updated) 106150)
  have hVector:flatVector initial (published updated)=NLARootSeedFlatVector.q initial (published updated):=by
    unfold flatVector NLARootSeedFlatVector.q
    rw [hM.flat_publication]
  have hGram:gram initial (published updated)=NLARootSeedFlatVector.gamma initial (published updated):=
    congrArg (fun v=>‖v‖^2) hVector
  have hDirections:=NLARootOldPoleInitialRuntimeDirectionsMeaning.direction_products h hX hY
  refine {
    dimension:=hM.dimension
    width:=hM.width
    nodes_pointer:=hM.nodes_pointer
    core_pointer:=hM.core_pointer
    core_publication:=hM.core_publication
    right_flat_pointer:=hM.right_flat_pointer
    left_flat_pointer:=hM.left_flat_pointer
    flat_publication:=hM.flat_publication
    right_basis_pointer:=hM.right_basis_pointer
    left_basis_pointer:=hM.left_basis_pointer
    matrix_pointer:=hM.matrix_pointer
    matrix_publication:=hM.matrix_publication
    frontier:=hM.frontier
    bits:=hM.bits
    metadata:=hM.metadata
    high_indices:=?_
    memory:=hFrame.memory
    reals:=?_
    incoming_radius:=hS.incoming_radius
    alpha:=hS.alpha
    beta:=hS.beta
    eta:=hS.eta
    radius:=hS.radius
    radius_positive:=hS.radius_positive
    radius_le_input:=hS.radius_le_input
    radius_le_eta:=hS.radius_le_eta
    lower_bound:=hS.lower_bound
    circle_power:=hS.circle_power
    sigma:=hS.sigma
    scale_positive:=hF.scale_positive
    flat_words:=?_
    flat_real_words:=?_
    flat_imaginary_words:=?_
    norm_window:=?_
    gram_formula:=?_
    gram_window:=?_
    core:=?_
    core_words:=?_
    right_direction:=?_
    left_direction:=?_
    matrix:=?_}
  · intro i hi h104 h106 h107 h910
    exact hFrame.indices i ⟨hi,h104,h106,h107,h910⟩
  · intro i hi h106
    exact hFrame.reals i ⟨hi,h106⟩
  · intro j;rw [hM.flat_publication];exact hF.words j
  · intro j;rw [hM.flat_publication];exact hF.real_words j
  · intro j;rw [hM.flat_publication];exact hF.imaginary_words j
  · rw [hVector];exact hF.norm_window
  · rw [hGram];exact hF.gram_formula
  · rw [hGram];exact hF.gram_window
  · rw [congrFun (reals updated) 106165,congrFun (reals updated) 106134,
      congrFun (reals updated) 106102,congrFun (reals updated) 106103,congrFun (reals updated) 106150]
    exact NLARootOldPoleInitialRuntimeFrames.core_scalar h
  · rw [hM.core_publication,high_index updated 106160 (by decide),memory updated,congrFun (reals updated) 106165]
    exact NLARootOldPoleInitialRuntimeWords.core_words h
  · rw [memory updated,high_index updated 91094 (by decide),hM.flat_publication,
      high_index updated 91092 (by decide)]
    exact hDirections.1
  · rw [memory updated,high_index updated 91095 (by decide),hM.flat_publication,
      high_index updated 91092 (by decide)]
    exact hDirections.2
  · rw [hM.matrix_publication,high_index updated 106400 (by decide),memory updated,
      congrFun (reals updated) 106165,hM.flat_publication,high_index updated 91092 (by decide)]
    exact NLARootOldPoleInitialRuntimeMatrixMeaning.matrix_meaning h hX hY hB

end NLARootOldPoleInitialRuntimeMeaning
end
