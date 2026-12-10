module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalViewFieldsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFetchedSelectedGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation NLANodewiseQuotient

/-- Existing consumer for one target. The source preprocessor supplies all
factor and raw-array facts; the remaining conditions concern the actual
target, compact cofactor, pole geometry and its accumulator. -/
theorem actual_selected_source_group {n r l start rows b d address floor : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {tri : Bool→ℕ→ℕ→ℝ} {rc rb : Bool→ℕ} (s : MachineState) (pc:s.pc=0) (slot:s.indices 133005=address)
    (inside : start+rows≤n)
    (t : OriginalReadableThin left D levels address start rows b floor (s.indices 31) s.memory)
    (rt : StoredRDescriptor floor (s.indices 31) address n b d rows rc rb tri s.memory) :
    ∃ (fields : ℕ→ℕ) (rank : ℕ) (U : ℕ→ℕ→ℂ),
      let scene:=directoryView s fields
      (∀ x∈groupNaturalFields,s.memory (address+x.1)=(fields x.1:ℝ)) ∧
      (∀ z : ℂ,scene.indices 143000=numeratorWidth left r l →
        complexWord scene.memory (scene.indices 132750)=z → scene.indices 132750+2≤scene.indices 31 →
        compactRowBase scene left+2*scene.indices 143000≤scene.indices 31 →
        scene.indices 132797+2*d≤scene.indices 31 →
        (∀ i,i<rows → z≠groupPole left D levels start i) →
        (∀ i,i<rows → ‖z-groupPole left D levels start i‖≤4) →
        (∀ i,i<rows → ∀ j,j<rows → i≠j → (groupScale b)⁻¹≤‖groupPole left D levels start i-groupPole left D levels start j‖) →
        (∀ i,i<rows → ‖originalTerm scene left i/(z-groupPole left D levels start i)‖≤2*groupScale b) →
        (genuineSelectedGroup b rows rank d U tri z (groupPole left D levels start)).Inputs scene n left) := by
  obtain ⟨mat,poles,q,U,src,image,words,mem,top,same,front,rs,ws,origin,fac,data⟩:=original_descriptor_view_fields s pc slot t rt
  let fields:=referenceFields rows b d q image rc rb
  let scene:=directoryView s fields
  have ri : StoredRDescriptor floor (s.indices 31) address n b d rows rc rb tri image.memory:=mem ▸ rt
  refine ⟨fields,q,U,words,?_⟩
  intro z width node nodeLive compact sum nz near spacing ratio
  exact fetched_selected_group_inputs origin fac rs ws ri data inside (same.trans mem.symm) top front.ge width z node nodeLive compact sum nz near spacing ratio
end NLARootBatch.ReferenceTransport
end
