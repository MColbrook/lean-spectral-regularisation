module

public import SpectralRegularisation.Implementation.BatchedCoreTwoProductGeometryWork
public import SpectralRegularisation.Implementation.BatchedCoreTwoProductWindowReferenceWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreTwoProductWindowGeometry
open NLABatchedCoreTwoProductData

theorem weight_end (L : Layout) :
    (weightLayout L).output+2*(weightLayout L).outCount*((weightLayout L).outRows*(weightLayout L).outCols)=leftBase L := by
  dsimp only [weightLayout,leftBase]
  ring

theorem left_end (L : Layout) :
    (leftLayout L).output+2*(leftLayout L).outCount*((leftLayout L).outRows*(leftLayout L).outCols)=rightBase L := by
  dsimp only [leftLayout,rightBase]
  ring

theorem right_end (L : Layout) :
    (rightLayout L).output+2*(rightLayout L).outCount*((rightLayout L).outRows*(rightLayout L).outCols) ≤ firstBase L := by
  have hm:=Nat.mul_le_mul_left (2*(L.channels*L.beta)) (right_count_bounds L).2
  dsimp only [rightLayout,firstBase]
  nlinarith only [hm]

end NLABatchedCoreTwoProductWindowGeometry
