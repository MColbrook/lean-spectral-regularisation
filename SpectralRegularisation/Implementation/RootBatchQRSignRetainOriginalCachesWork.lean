module

public import SpectralRegularisation.Implementation.RootBatchQRSignAddressesToInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def retainedSigningPorts:List ℕ:=[114003,114352,120002,120003,120004,179060,179061,180000,180012,180013]
theorem OriginalReferenceCaches.transport {n frozen : ℕ} {a f : MachineState} {level : Fin n→ℕ} {X W : CMatrix n} {poles : Fin n→ℂ}
    (c : OriginalReferenceCaches a level X W poles frozen) (front : a.indices 31≤f.indices 31)
    (mem : ∀ x,x<a.indices 31 → f.memory x=a.memory x) (ports : ∀ k,k∈retainedSigningPorts → f.indices k=a.indices k):
    OriginalReferenceCaches f level X W poles frozen:=by
  have dp:=ports 180013 (by decide)
  refine ⟨(ports _ (by decide)).trans c.dim,(ports _ (by decide)).trans c.count,?_,?_,?_,?_⟩
  · apply c.view.transport (c.view.live.trans front) (fun i hi=>mem _ (hi.trans_le c.view.live))
    intro k hk;apply ports;simp [retainedSigningPorts] at hk ⊢;omega
  · rw [dp];exact c.dir_live.trans front
  · intro g;rw [dp];exact sign_stored_run_frame _ _ _ g c.dir_live mem (c.directory g)
  · intro side g base
    have cp:=ports (referenceSignCachePort side) (by cases side <;> decide)
    have eq : base=signGroupArena (a.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel level) g):=by dsimp [base];rw [cp]
    rw [eq];obtain ⟨cache,lim⟩:=c.bank side g;exact ⟨cache.retain (fun i _ hi=>mem _ (hi.trans_le lim)),lim.trans front⟩

def captureSignedArenaArgs:List Assignment:=[.add 31 31 177002]
def captureSignedArena:=program captureSignedArenaArgs
def signedArenaCaptured (a:MachineState):=run captureSignedArenaArgs a
theorem recover_sign_arena (a:MachineState) (pc:a.pc=0):
    let f:=signedArenaCaptured a
    execute captureSignedArena 1 a=some f ∧ Halted captureSignedArena f ∧ f.indices 31=a.indices 31+a.indices 177002 ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ k,k≠31 → f.indices k=a.indices k:=by
  intro f;obtain ⟨go,hg,_⟩:=NLANaturalIndexCode.program_correct captureSignedArenaArgs a pc
  exact ⟨go,hg,by simp [f,signedArenaCaptured,captureSignedArenaArgs,run,applyAssignment,value,destination],
    run_memory _ _,run_reals _ _,fun k hk=>by simp [f,signedArenaCaptured,captureSignedArenaArgs,run,applyAssignment,destination,Function.update_of_ne hk]⟩
end NLARootBatch.Packed
end
