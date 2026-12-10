module

public import SpectralRegularisation.Implementation.RootBatchQRSignFromOriginalOrientationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARealRegisterFrames
def referenceSignCachePort (side : Bool):ℕ:=if side then 179061 else 179060
def signSaveCacheArgs (side : Bool):List Assignment:=[.literal 179041 0,.add (referenceSignCachePort side) 179050 179041]
def signSaveCache (side : Bool):=program (signSaveCacheArgs side)
theorem save_sign_cache_port (side : Bool) (a : MachineState) (pc : a.pc=0):
    let f:=run (signSaveCacheArgs side) a
    execute (signSaveCache side) 2 a=some f ∧ Halted (signSaveCache side) f ∧
      f.indices (referenceSignCachePort side)=a.indices 179050 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k≠179041 → k≠referenceSignCachePort side → f.indices k=a.indices k:=by
  intro f;obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct (signSaveCacheArgs side) a pc
  refine ⟨go,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;> simp [f,signSaveCacheArgs,referenceSignCachePort,run,applyAssignment,value,destination]
  · intro k ne other;simp [f,signSaveCacheArgs,run,applyAssignment,destination,Function.update_of_ne ne,Function.update_of_ne other]

theorem prepare_orientation_bank_frame (side : Bool) {a f : MachineState} {t : ℕ} (ex : execute (signPrepareOrientation side) t a=some f) :
    ∀ k,k∈[178110,178111,178240,178241,179060,179061,183040,183041] → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h <;> subst k <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
