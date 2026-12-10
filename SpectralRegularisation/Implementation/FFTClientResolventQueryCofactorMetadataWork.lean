module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorMetadataWork; original source SHA256
616f9da3d76ed7ad961831a22e2b6e047dcf4b4e16f209ea85e67f42b032cdb5. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorData

theorem cache_initialized (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hp : s.indices 47608=p) (hc : s.indices 47609=count) (hz : s.indices 47610=queries)
    (hl : s.indices 47602=lambda) (hK : s.indices 47603=K) (hL : s.indices 47604=L)
    (hR : s.indices 47605=R) (hB : s.indices 47606=B) :
    Cache n k p count queries lambda K L R B (prepared onLeft radix 0 1 cacheAssignments s) := by
  constructor <;> simp [prepared_index,cacheAssignments,run,applyAssignment,value,destination,
    hn,hk,hp,hc,hz,hl,hK,hL,hR,hB]

theorem cache_preserves_low (onLeft : Bool) (radix : ℕ) (s : MachineState)
    (i : ℕ) (hi : i<56500) :
    (prepared onLeft radix 0 1 cacheAssignments s).indices i=s.indices i := by
  apply prepared_high
  intro a ha he
  have hd : ∀a∈cacheAssignments,56500 ≤ destination a := by simp [cacheAssignments,destination]
  have hda:=hd a ha
  omega

theorem cache_prepared (onLeft : Bool) (radix n k p count queries lambda K L R B b next : ℕ)
    (xs : List Assignment) (s : MachineState) (h : Cache n k p count queries lambda K L R B s)
    (hx : xs=cofactorAssignments ∨ xs=transposeAssignments onLeft ∨ xs=returnAssignments onLeft) :
    Cache n k p count queries lambda K L R B (prepared onLeft radix b next xs s) := by
  apply cache_transfer n k p count queries lambda K L R B s _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a∉cachedSlots := by
    rcases hx with rfl|rfl|rfl <;> cases onLeft <;>
      simp [cofactorAssignments,transposeAssignments,returnAssignments,destination,cachedSlots]
  exact hd a ha (he ▸ hi)

theorem setting_high (onLeft : Bool) (radix b next : ℕ) (xs : List Assignment)
    (s : MachineState) (hx : xs=cacheAssignments ∨ xs=cofactorAssignments ∨
      xs=transposeAssignments onLeft ∨ xs=returnAssignments onLeft) (i : ℕ) (hi : 56600  ≤  i) :
    (prepared onLeft radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a<56600 := by
    rcases hx with rfl|rfl|rfl|rfl <;> cases onLeft <;>
      simp [cacheAssignments,cofactorAssignments,transposeAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem prepared_pc (onLeft : Bool) (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared onLeft radix b next xs s).pc=address onLeft radix next := rfl

theorem callResult_pc (onLeft : Bool) (radix b next : ℕ) (s : MachineState) :
    (callResult onLeft radix b next s).pc=address onLeft radix next := rfl

theorem callResult_memory (onLeft : Bool) (radix b next : ℕ) (s : MachineState) :
    (callResult onLeft radix b next s).memory=s.memory := rfl

theorem callResult_indices (onLeft : Bool) (radix b next : ℕ) (s : MachineState) :
    (callResult onLeft radix b next s).indices=s.indices := rfl

theorem callResult_reals (onLeft : Bool) (radix b next : ℕ) (s : MachineState) :
    (callResult onLeft radix b next s).registers=s.registers := rfl

end NLAFFTClientResolventQueryCofactorMetadata
