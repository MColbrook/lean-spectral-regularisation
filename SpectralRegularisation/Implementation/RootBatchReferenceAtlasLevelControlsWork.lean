module

public import SpectralRegularisation.Implementation.RootBatchReferenceConsumeGeometricRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
def tickAtlasLevel:List Assignment:=[.literal 192469 1,.add 190345 190345 192469,.add 192467 192467 192469]
def resetAtlasRelative:List Assignment:=[.literal 192467 0,.sub 192468 192465 192400]
def atlasLevelBody(side:Bool):=sequenceProgram (program startTicketRows) (sequenceProgram (scanAtlasRows side) (program tickAtlasLevel))
def coreAtlasLevels(side:Bool):=Scan.code 192467 192468 (atlasLevelBody side)
def atlasLevelKept(k:ℕ):Prop:=visitTicketKept k ∧ k∉[190345,192461,192462,192467,192469]
instance(k:ℕ):Decidable (atlasLevelKept k):=inferInstanceAs (Decidable (_∧_))
theorem tick_atlas_level(a:MachineState):
    let f:=run tickAtlasLevel a
    f.indices 190345=a.indices 190345+1 ∧ f.indices 192467=a.indices 192467+1 ∧
      ∀z,z∉[190345,192467,192469]→f.indices z=a.indices z:=by
  intro f
  refine ⟨?_,?_,?_⟩ <;>first |(intro z safe;simp at safe;simp [f,tickAtlasLevel,run,applyAssignment,value,destination,Function.update_apply,safe]) |
    simp [f,tickAtlasLevel,run,applyAssignment,value,destination]
theorem reset_atlas_relative(a:MachineState):
    let f:=run resetAtlasRelative a
    f.indices 192467=0 ∧ f.indices 192468=a.indices 192465-a.indices 192400 ∧
      ∀z,z≠192467→z≠192468→f.indices z=a.indices z:=by
  intro f;refine ⟨?_,?_,?_⟩ <;>first |(intro z x y;simp [f,resetAtlasRelative,run,applyAssignment,value,destination,Function.update_apply,x,y]) |
    simp [f,resetAtlasRelative,run,applyAssignment,value,destination]
theorem ActivePairControls.start_rows {a:MachineState}{side:Bool}{k q dir h i g B E cols rows inv:ℕ}
    (v:ActivePairControls a side k q dir h i g B E cols rows inv):
    ActivePairControls {run startTicketRows a with pc:=0} side k q dir h i g B E cols rows inv:=by
  have frame:= (start_ticket_rows a).2.2
  exact ⟨(frame _ (by decide)).trans v.dimension,(frame _ (by decide)).trans v.liveDimension,
    (frame _ (by decide)).trans v.features,(frame _ (by cases side <;>decide)).trans v.directory,
    (frame _ (by decide)).trans v.coarseLevel,(frame _ (by decide)).trans v.coarseRank,(frame _ (by decide)).trans v.fineLevel,
    (frame _ (by decide)).trans v.Fbase,(frame _ (by decide)).trans v.Pbase,(frame _ (by decide)).trans v.stride,
    (frame _ (by decide)).trans v.colCount,(frame _ (by decide)).trans v.rowCount,(frame _ (by decide)).trans v.inverse⟩
end NLARootBatch.MomentGeometry
end
