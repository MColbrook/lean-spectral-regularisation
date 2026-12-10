module

public import SpectralRegularisation.Implementation.RootBatchAllocateDirectionPanelsWork
public import SpectralRegularisation.Implementation.RootBatchPanelPrefixFrameWork
public import SpectralRegularisation.Implementation.RootBatchOpenSelectedSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Gather
def restorePanelDimensions:List Assignment:=[.literal 184240 0,.add 0 177003 184240,.add 107700 177004 184240]
def publishSceneDirectory:List Assignment:=[.literal 184240 0,.add 177012 183040 184240,.add 177013 183041 184240,
  .add 177014 180012 184240,.add 177015 180012 184240,.add 177027 31 184240,.literal 143010 0,.add 130857 177018 184240,.add 130858 177019 184240]
def sceneSetupWords:=restorePanelDimensions++panelAllocation++publishSceneDirectory
def configureSelectedScenes:=program sceneSetupWords
structure TrueDirectionArenas (a f:MachineState) (n m:ℕ):Prop where
  dim:f.indices 177003=n
  count:f.indices 177004=m
  base:f.indices 177002=a.indices 31
  lo:f.indices 177005=leftBase n m
  ro:f.indices 177006=rightBase n m
  left:f.indices 177001=a.indices 31+leftBase n m
  right:f.indices 177000=a.indices 31+rightBase n m
  frontier:f.indices 31=a.indices 31+rightBase n m+2*n*m
  savedTop:f.indices 177027=f.indices 31
  slot:f.indices 143010=0
  rdir:f.indices 177012=a.indices 183040
  ldir:f.indices 177013=a.indices 183041
  rn:f.indices 177014=a.indices 180012
  ln:f.indices 177015=a.indices 180012
  one:f.indices 176997=1
  leftPanel:f.indices 130858=f.indices 177019
  rightPanel:f.indices 130857=f.indices 177018
theorem configure_selected_scenes (a:MachineState) (pc:a.pc=0):
    ∃ f,execute configureSelectedScenes 29 a=some f ∧ Halted configureSelectedScenes f ∧ f.memory=a.memory ∧
      TrueDirectionArenas a f (a.indices 177003) (a.indices 177004) ∧
      ∀ k,k∈[177010,177011,177016,177017,177018,177019,180012,183040,183041,184205,184209,184210] → f.indices k=a.indices k:=by
  let f:=run sceneSetupWords a
  obtain ⟨go,stop,_⟩:=program_correct sceneSetupWords a pc
  refine ⟨f,go,stop,run_memory _ _,?_,?_⟩
  · constructor <;> simp [f,sceneSetupWords,restorePanelDimensions,panelAllocation,publishSceneDirectory,run,
      applyAssignment,value,destination,leftBase,rightBase,Nat.mul_assoc]
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    simp only [f,sceneSetupWords,restorePanelDimensions,panelAllocation,publishSceneDirectory,List.cons_append,List.nil_append,run,
      applyAssignment,value,destination];repeat rw [Function.update_of_ne (by omega)]
end NLARootBatch.Packed
end
