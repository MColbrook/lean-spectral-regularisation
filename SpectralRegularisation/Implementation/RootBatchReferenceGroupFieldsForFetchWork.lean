module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinFieldImageWork
public import SpectralRegularisation.Implementation.RootBatchStoredRDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchFetchGroupDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.TriangularPreparation

def referenceFields (rows b height q : ℕ) (image : MachineState) (rc rb : Bool→ℕ) : ℕ→ℕ
  | 0=>q | 1=>rows | 2=>26*b | 3=>image.indices (planeColumn false) | 4=>image.indices (planeColumn true)
  | 5=>image.indices (planeBias false) | 6=>image.indices (planeBias true) | 7=>image.indices 132751
  | 8=>image.indices 132754 | 9=>image.indices 132780 | 10=>height | 11=>rc false | 12=>rc true
  | 13=>rb false | 14=>rb true | _=>0

theorem natural_fields_for_fetch {address n rows b height q floor front : ℕ} {image : MachineState}
    {rc rb : Bool→ℕ} {tri : Bool→ℕ→ℕ→ℝ} (thin : ThinFieldImage address rows b q image)
    (triangle : StoredRDescriptor floor front address n b height rows rc rb tri image.memory) :
    ∀ x∈groupNaturalFields,image.memory (address+x.1)=(referenceFields rows b height q image rc rb x.1:ℝ) := by
  intro x member
  simp only [groupNaturalFields,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact thin.rank
  · exact triangle.sizeWord
  · exact triangle.bitsWord
  · exact thin.column false
  · exact thin.column true
  · exact thin.bias false
  · exact thin.bias true
  · exact thin.poles
  · exact thin.numerator
  · exact thin.factor
  · exact triangle.heightWord
  · exact triangle.realColumnWord
  · exact triangle.imagColumnWord
  · exact triangle.realBiasWord
  · exact triangle.imagBiasWord

theorem real_fields_for_fetch {address n rows b height q floor front : ℕ} {image : MachineState}
    {rc rb : Bool→ℕ} {tri : Bool→ℕ→ℕ→ℝ} (thin : ThinFieldImage address rows b q image)
    (triangle : StoredRDescriptor floor front address n b height rows rc rb tri image.memory) :
    image.memory (address+15)=groupMesh b ∧ image.memory (address+16)=(groupMantissa b:ℝ) ∧
    image.memory (address+17)=((2^(26*b):ℕ):ℝ) ∧ image.memory (address+18)=((2^(26*b):ℕ):ℝ)^rows ∧
    image.memory (address+19)=groupScale b ∧ image.memory (address+20)=((2^(26*b):ℕ):ℝ)^height :=
  ⟨triangle.meshWord,triangle.shiftWord,triangle.radixWord,thin.place,thin.scale,triangle.placeWord⟩
end NLARootBatch.ReferenceTransport
end
