module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalCellCenterWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureSlabAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def useLevelCenter:Program:=[.literal 192304 0 1,.add 190440 190495 192304 2,.add 190441 190496 192304 3,.halt]
def levelCenterState (a:MachineState):MachineState:=
  let re:=Function.update (Function.update (Function.update a.registers 192304 0) 190440 (a.registers 190495)) 190441 (a.registers 190496)
  {a with pc:=3,registers:=re}
def prepareSlabCenter:=sequenceProgram (program addressFeatureSlab) (sequenceProgram useLevelCenter centerFromCellKeys)

theorem prepare_slab_center (I:GridKey) (h:ℕ) (a:MachineState) (pc:a.pc=0) (radix:a.registers 190368=(2:ℝ)^h)
    (X:a.registers 190495=(I.1:ℝ)) (Y:a.registers 190496=(I.2:ℝ)):
    let B:=featureSlabSlot (a.indices 192300) (a.indices 190490) (a.indices 192302) (a.indices 190345) (a.indices 190521)
    ∃ f,execute prepareSlabCenter 21 a=some f ∧ Halted prepareSlabCenter f ∧ f.indices 31=B ∧
      cellCenterAt f=cellCenter (cellWidth h) I ∧ f.registers 190414=cellWidth h ∧ f.memory=a.memory ∧
      (∀ j,j≠31 → j≠192303 → f.indices j=a.indices j) ∧ ∀ j,j∉[192304,190440,190441,190412,190413,190414,190442] → f.registers j=a.registers j:=by
  intro B
  obtain ⟨arg,ha,_⟩:=program_correct addressFeatureSlab a pc
  obtain ⟨atSlot,keep⟩:=address_feature_slab a
  let b:={run addressFeatureSlab a with pc:=0}
  let c:=levelCenterState b
  have copy:execute useLevelCenter 3 b=some c:=by simp [useLevelCenter,c,levelCenterState,execute,step,show b.pc=0 from rfl]
  have endCopy:Halted useLevelCenter c:=rfl
  let e:={c with pc:=0}
  have bre(j:ℕ):b.registers j=a.registers j:=congrFun (run_reals addressFeatureSlab a) j
  have r:e.registers 190368=(2:ℝ)^h:=by simpa [e,c,levelCenterState] using (bre 190368).trans radix
  have p:e.registers 190440=(I.1:ℝ):=by simpa [e,c,levelCenterState] using (bre 190495).trans X
  have q:e.registers 190441=(I.2:ℝ):=by simpa [e,c,levelCenterState] using (bre 190496).trans Y
  obtain ⟨f,go,hf,ctr,w,mem,ix,re⟩:=center_from_cell_keys e rfl I h r p q
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ arg ha (execute_sequence _ _ _ _ _ _ _ copy endCopy go),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),(congrFun ix 31).trans atSlot,ctr,w,mem.trans (run_memory addressFeatureSlab a),
    fun j lo hi=>(congrFun ix j).trans (keep j lo hi),?_⟩
  intro j ok;simp at ok
  refine (re j (by simp;tauto)).trans ?_
  simpa [e,c,levelCenterState,Function.update_apply,ok] using bre j
end NLARootBatch.MomentGeometry
end
