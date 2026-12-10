module

public import SpectralRegularisation.Implementation.RootBatchReferenceFetchAllSourceFieldsWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryVisibleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation

theorem LoadedReferenceFields.in_view {rows b d q : ℕ} {image f v : MachineState} {rc rb : Bool→ℕ}
    (data : LoadedReferenceFields rows b d q image f rc rb) (visible : GroupVisible v f) :
    LoadedReferenceFields rows b d q image v rc rb := by
  have reg (k : ℕ) (hi : 132700≤k) : v.registers k=f.registers k:=(visible.registers k hi).symm
  refine ⟨?_,(reg _ (by decide)).trans data.mesh,(reg _ (by decide)).trans data.shift,
    (reg _ (by decide)).trans data.radix,(reg _ (by decide)).trans data.thinPlace,(reg _ (by decide)).trans data.scale,
    (reg _ (by decide)).trans data.rPlace⟩
  intro x hx;have minimum : ∀ y∈groupNaturalFields,132700≤y.2:=by decide +kernel
  exact (visible.indices x.2 (minimum x hx)).symm.trans (data.natData x hx)

theorem descriptor_view_fields {n r l start rows b d address floor : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {tri : Bool→ℕ→ℕ→ℝ} {rc rb : Bool→ℕ} (s : MachineState) (pc:s.pc=0) (slot:s.indices 133005=address)
    (t : ReadableThin left D levels address start rows b floor (s.indices 31) s.memory)
    (rt : StoredRDescriptor floor (s.indices 31) address n b d rows rc rb tri s.memory) :
    ∃ (matrix poles q : ℕ) (U : ℕ→ℕ→ℂ) (src image : MachineState),
      let fields:=referenceFields rows b d q image rc rb
      let scene:=directoryView s fields
      (∀ x∈groupNaturalFields,s.memory (address+x.1)=(fields x.1:ℝ)) ∧
      image.memory=s.memory ∧ image.indices 31≤scene.indices 31 ∧ scene.memory=s.memory ∧ scene.indices 31=s.indices 31 ∧
      FactoredNumerator left D levels start rows matrix poles b q U src image ∧
      LoadedReferenceFields rows b d q image scene rc rb := by
  obtain ⟨time,m,poles,q,U,src,image,f,words,run,stop,_,mem,cap,same,front,fac,data,_,_⟩:=
    fetch_reference_fields s pc slot t rt
  let fields:=referenceFields rows b d q image rc rb
  obtain ⟨v,g,executeG,stopG,_,visible⟩:=fetch_visible_group s pc fields (slot ▸ words)
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ run executeG stop stopG).2
  subst g
  exact ⟨m,poles,q,U,src,image,words,mem,cap.trans visible.front.le,visible.memory.symm.trans same,
    visible.front.symm.trans front,fac,data.in_view visible⟩
end NLARootBatch.ReferenceTransport
end
