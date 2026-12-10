module

public import SpectralRegularisation.Implementation.RootBatchReferencePublishedPairMapWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureSlabAddressWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedColumnsWork
public import SpectralRegularisation.Implementation.RootBatchMomentPairReadOnlyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
structure PairOperandPorts (a:MachineState) (k q h j g l α β F P width rows inv labels len:ℕ):Prop where
  dimension:a.indices 192407=k
  features:a.indices 192408=q
  coarseLevel:a.indices 192400=h
  coarseRank:a.indices 192401=j
  fineLevel:a.indices 190345=g
  fineRank:a.indices 190436=l
  alpha:a.indices 192406=α
  beta:a.indices 192405=β
  Fbase:a.indices 192300=F
  Pbase:a.indices 192200=P
  stride:a.indices 192201=productSlotSize k q
  rowCount:a.indices 192403=rows
  colCount:a.indices 192402=width
  inverse:a.indices 192404=inv
  fineList:a.indices 190482=labels
  fineCount:a.indices 190483=len

theorem pair_operand_addresses {a:MachineState}{k q h j g l α β F P width rows inv labels len:ℕ}
    (w:PairOperandPorts a k q h j g l α β F P width rows inv labels len):
    fineMomentFeatureBase a=featureSlabSlot F k q g l ∧ coarseMomentProductBase a=slotOutput P k q h j β rows width:=by
  constructor
  · simp only [fineMomentFeatureBase,featureSlabSlot,w.Fbase,w.fineLevel,w.dimension,w.fineRank,w.features]
  · simp only [coarseMomentProductBase,coarseMomentFeatureId,slotOutput,productSlotAddress,productSlotIndex,w.Pbase,w.coarseLevel,
      w.dimension,w.coarseRank,w.features,w.beta,w.stride,w.rowCount,w.colCount]
end NLARootBatch.MomentGeometry
end
