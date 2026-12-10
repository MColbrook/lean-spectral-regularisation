module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFactoredNumeratorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinAllLocationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLABalancedRecoveryStageSequence NLARootIndividualReference

theorem pack_genuine_locations (left : Bool) (n b : ℕ) (s out : MachineState) (pc : s.pc=0) (t : ℕ)
    (n1 : 1≤n) (budget : (2*n)^4≤2^b) (rawBits : s.indices 132702=b)
    (room : s.indices 181230+2*(s.indices 133022*s.indices (rowWidthPort left))≤s.indices 31)
    (ex : execute (packNumeratorProgram left) t s=some out) (halt : Halted (packNumeratorProgram left) out) :
    ThinLocations (s.indices 31) out := by
  obtain ⟨a,ea,ha,sz,w,src,pole,top,bits,mesh,shift,radix,mem⟩:=raw_numerator_packing_args left s pc b rawBits
  let c:MachineState:={a with pc:=0}
  have span : c.indices 15+2*(c.indices 0*c.indices 1)≤c.indices 31:=by
    change a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31;simpa only [sz,w,src,top] using room
  obtain ⟨v,f,q,U,run,done,_⟩:=physical_conditioned_factor_and_pack c rfl n b n1 budget bits mesh shift radix span
  have bounds:=physical_factor_locations c f rfl v n b n1 budget bits mesh shift radix span run done
  have all:=execute_sequence _ _ _ _ _ _ _ ea ha run
  have stop:=halted_sequence (rawNumeratorPackingArgs left) factorAndPack f done
  have eq:=(execute_halted_trace_unique (packNumeratorProgram left) _ _ _ _ _ ex all halt stop).2
  subst out
  have t0 : c.indices 31=s.indices 31:=top
  rw [←t0];exact ⟨bounds.u,bounds.h,bounds.col,bounds.bias⟩
end NLARootBatch.ReferenceTransport
end
