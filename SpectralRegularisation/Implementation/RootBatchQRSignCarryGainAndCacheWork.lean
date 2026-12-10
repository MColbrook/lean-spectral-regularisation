module

public import SpectralRegularisation.Implementation.RootBatchQRSignRetainOriginalCachesWork
public import SpectralRegularisation.Implementation.RootBatchGeneralGainBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Gather
theorem SignBank.transport_memory {n : ℕ} {a f : MachineState} {raw nom : Bool→ℕ}
    (sg : SignBank n a raw nom) (mem : f.memory=a.memory):SignBank n f raw nom:=by
  refine ⟨sg.dim,?_⟩
  rcases sg.digits with ⟨k,w,data⟩;exact ⟨k,w,by rw [mem];exact data⟩
theorem gain_bank_transport_memory {p : Parameters} {D E : CMatrix p.n} {m : ℕ} {s f : MachineState} {raw nom : Bool→ℕ}
    (g : GainBank p D E m s raw nom) (mem : f.memory=s.memory):GainBank p D E m f raw nom:=by
  refine ⟨g.signs.transport_memory mem,?_,?_,?_⟩
  · rw [mem];exact g.left
  · rw [mem];exact g.right
  · rw [mem];exact g.gain

theorem capture_gain_with_protected_cache {n : ℕ} {orig a : MachineState} (pc : a.pc=0) {level : Fin n→ℕ}
    {X W : CMatrix n} {poles : Fin n→ℂ} {frozen : ℕ}
    (c : OriginalReferenceCaches orig level X W poles frozen) (apart : orig.indices 31≤a.indices 177002)
    (words : ∀ x,x<orig.indices 31 → a.memory x=orig.memory x)
    (ports : ∀ k,k∈retainedSigningPorts → a.indices k=orig.indices k):
    let f:={signedArenaCaptured a with pc:=0}
    OriginalReferenceCaches f level X W poles frozen:=by
  intro f;obtain ⟨_,_,fr,mem,_,ix⟩:=recover_sign_arena a pc
  apply c.transport
  · change orig.indices 31≤(signedArenaCaptured a).indices 31;rw [fr];omega
  · intro x hx;exact (congrFun mem x).trans (words x hx)
  · intro k hk;exact (ix k (by simp [retainedSigningPorts] at hk;omega)).trans (ports k hk)
end NLARootBatch.Packed
end
