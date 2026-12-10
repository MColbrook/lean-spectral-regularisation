module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadAtlasCoarseHeaderWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCoarseRankTestWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasFineSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def saveAtlasRank:List Assignment:=[.literal 192552 0,.add 192550 190345 192552,.add 192551 190521 192552]
def advanceAtlasRank:List Assignment:=[.literal 192552 0,.add 190345 192550 192552,.literal 192552 1,.add 190521 192551 192552]
def startCoarseSweeps:=sequenceProgram (program startFineTicketSweep) (program resetAtlasRelative)
def executeCoarseAtlas(side:Bool):=sequenceProgram startCoarseSweeps (coreAtlasLevels side)
def atlasCoarseBody(side:Bool):=sequenceProgram (fetchAtlasCoarse side) (executeCoarseAtlas side)
def fullAtlasRank(side:Bool):=sequenceProgram (program saveAtlasRank)
  (sequenceProgram prepareSpatialRank (sequenceProgram (spatialBranch (atlasCoarseBody side)) (program advanceAtlasRank)))
def fullTaylorAtlas(side:Bool):=indexedSpatialSweep (fullAtlasRank side)
theorem save_atlas_rank(a:MachineState):
    let f:=run saveAtlasRank a
    f.indices 192550=a.indices 190345 ∧ f.indices 192551=a.indices 190521 ∧ ∀z,z∉[192550,192551,192552] → f.indices z=a.indices z:=by
  intro f;refine ⟨?_,?_,?_⟩ <;>first |(intro z out;simp at out;simp [f,saveAtlasRank,run,applyAssignment,value,destination,Function.update_apply,out])|
    simp [f,saveAtlasRank,run,applyAssignment,value,destination]
theorem advance_atlas_rank(a:MachineState):
    let f:=run advanceAtlasRank a
    f.indices 190345=a.indices 192550 ∧ f.indices 190521=a.indices 192551+1 ∧ ∀z,z∉[190345,190521,192552] → f.indices z=a.indices z:=by
  intro f;refine ⟨?_,?_,?_⟩ <;>first |(intro z out;simp at out;simp [f,advanceAtlasRank,run,applyAssignment,value,destination,Function.update_apply,out])|
    simp [f,advanceAtlasRank,run,applyAssignment,value,destination]
def startCoarseKeeps(q:ℕ):Prop:=q∉[192460,192463,192464,192465,192466,190345,192467,192468]
instance(q:ℕ):Decidable (startCoarseKeeps q):=inferInstanceAs (Decidable (_∉(_ : List ℕ)))
theorem start_coarse_sweeps (a:MachineState)(pc:a.pc=0):
    ∃f,execute startCoarseSweeps 13 a=some f ∧ Halted startCoarseSweeps f ∧
      f.indices 190345=a.indices 192400 ∧ f.indices 192467=0 ∧ f.indices 192468=a.indices 190302+1-a.indices 192400 ∧
      f.indices 192460=a.indices 191520+2*((a.indices 192400*a.indices 192407+a.indices 192401)*a.indices 191522) ∧
      f.memory=a.memory ∧ ∀z,startCoarseKeeps z  →  f.indices z=a.indices z:=by
  obtain ⟨ex,hf,_⟩:=program_correct startFineTicketSweep a pc
  let b:MachineState:={run startFineTicketSweep a with pc:=0}
  obtain ⟨lev,limit,addr,ix⟩:=start_fine_ticket_sweep a
  obtain ⟨go,hg,_⟩:=program_correct resetAtlasRelative b rfl
  obtain ⟨zero,span,ii⟩:=reset_atlas_relative b
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ ex hf go,halted_sequence _ _ _ hg,
    (ii 190345 (by decide) (by decide)).trans lev,zero,?_,(ii 192460 (by decide) (by decide)).trans addr,
    (run_memory resetAtlasRelative b).trans (run_memory startFineTicketSweep a),?_⟩
  · change (run resetAtlasRelative b).indices 192468=_
    rw [span,show b.indices 192465=_ from limit,show b.indices 192400=_ from ix 192400 (by decide)]
  · intro z kept;simp [startCoarseKeeps] at kept
    exact (ii z (by tauto) (by tauto)).trans (ix z (by simp;tauto))
end NLARootBatch.MomentGeometry
end
