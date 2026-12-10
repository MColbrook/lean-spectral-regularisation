module

public import SpectralRegularisation.Implementation.RootBatchReferenceDescriptorViewFieldsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFetchOriginalFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation
theorem original_descriptor_view_fields {n r l start rows b d address floor : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {tri : Bool→ℕ→ℕ→ℝ} {rc rb : Bool→ℕ} (s : MachineState) (pc:s.pc=0) (slot:s.indices 133005=address)
    (t : OriginalReadableThin left D levels address start rows b floor (s.indices 31) s.memory)
    (rt : StoredRDescriptor floor (s.indices 31) address n b d rows rc rb tri s.memory) :
    ∃ (matrix poles q : ℕ) (U : ℕ→ℕ→ℂ) (src image : MachineState),
      let fields:=referenceFields rows b d q image rc rb
      let scene:=directoryView s fields
      (∀ x∈groupNaturalFields,s.memory (address+x.1)=(fields x.1:ℝ)) ∧
      image.memory=s.memory ∧ image.indices 31≤scene.indices 31 ∧ scene.memory=s.memory ∧ scene.indices 31=s.indices 31 ∧
      src.indices 0=rows ∧ src.indices 1=numeratorWidth left r l ∧ OriginalFactorSource left D levels start rows src ∧
      FactoredNumerator left D levels start rows matrix poles b q U src image ∧
      LoadedReferenceFields rows b d q image scene rc rb := by
  obtain ⟨time,m,poles,q,U,src,image,f,words,run,stop,_,mem,cap,same,front,srcRows,srcWidth,origin,fac,data,_,_⟩:=
    fetch_original_reference_fields s pc slot t rt
  let fields:=referenceFields rows b d q image rc rb
  obtain ⟨v,g,executeG,stopG,_,visible⟩:=fetch_visible_group s pc fields (slot ▸ words)
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ run executeG stop stopG).2
  subst g
  exact ⟨m,poles,q,U,src,image,words,mem,cap.trans visible.front.le,visible.memory.symm.trans same,
    visible.front.symm.trans front,srcRows,srcWidth,origin,fac,data.in_view visible⟩
end NLARootBatch.ReferenceTransport
end
