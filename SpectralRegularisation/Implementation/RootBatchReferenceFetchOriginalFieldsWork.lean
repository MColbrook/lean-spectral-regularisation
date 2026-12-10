module

public import SpectralRegularisation.Implementation.RootBatchReferenceFetchAllSourceFieldsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalGroupImageWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation
theorem fetch_original_reference_fields {n r l start rows b d address floor : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {tri : Bool→ℕ→ℕ→ℝ} {rc rb : Bool→ℕ} (s : MachineState) (pc:s.pc=0) (slot:s.indices 133005=address)
    (t : OriginalReadableThin left D levels address start rows b floor (s.indices 31) s.memory)
    (rt : StoredRDescriptor floor (s.indices 31) address n b d rows rc rb tri s.memory) :
    ∃ (time matrix poles q : ℕ) (U : ℕ→ℕ→ℂ) (src image f : MachineState),
      let fields:=referenceFields rows b d q image rc rb
      (∀ x∈groupNaturalFields,s.memory (address+x.1)=(fields x.1:ℝ)) ∧
      execute fetchGroup time s=some f ∧ Halted fetchGroup f ∧ time≤(groupNaturalFields.map (fieldClock fields)).sum+34 ∧
      image.memory=s.memory ∧ image.indices 31≤f.indices 31 ∧ f.memory=s.memory ∧ f.indices 31=s.indices 31 ∧
      src.indices 0=rows ∧ src.indices 1=numeratorWidth left r l ∧ OriginalFactorSource left D levels start rows src ∧
      FactoredNumerator left D levels start rows matrix poles b q U src image ∧
      LoadedReferenceFields rows b d q image f rc rb ∧ (∀ k,133000≤k → f.indices k=s.indices k) ∧
      (∀ k,132700≤k → k∉groupNaturalFields.map Prod.snd → k≠132752 → k≠132758 → f.indices k=s.indices k) := by
  obtain ⟨matrix,poles,q,U,src,image,mem,cap,srcRows,srcWidth,origin,fac,thin⟩:=t.field_image
  have ri : StoredRDescriptor floor (s.indices 31) address n b d rows rc rb tri image.memory:=mem ▸ rt
  have naturals:=natural_fields_for_fetch thin ri
  obtain ⟨m,sh,ra,tp,scale,rp⟩:=real_fields_for_fetch thin ri
  obtain ⟨time,f,run,halt,cost,natWords,realWords,_,_,front,same,hi,kept,_⟩:=
    fetch_group_fields s pc _ (fun x hx=>by rw [slot,←mem];exact naturals x hx)
  have realWord (o p : ℕ) (h:(o,p)∈groupRealFields) : f.registers p=image.memory (address+o):=by
    rw [mem,←slot];exact realWords (o,p) h
  refine ⟨time,matrix,poles,q,U,src,image,f,(fun x hx=>mem ▸ naturals x hx),run,halt,cost,mem,front ▸ cap,same,front,srcRows,srcWidth,origin,fac,
    ⟨natWords,(realWord 15 _ (by decide)).trans m,(realWord 16 _ (by decide)).trans sh,(realWord 17 _ (by decide)).trans ra,
      (realWord 18 _ (by decide)).trans tp,(realWord 19 _ (by decide)).trans scale,(realWord 20 _ (by decide)).trans rp⟩,hi,kept⟩
end NLARootBatch.ReferenceTransport
end
