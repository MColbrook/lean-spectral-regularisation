module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorReturnWork; original source SHA256
c9b65f4c21e52a1bffa17c811d7074ac577503f1f80a4dfa43c24e5081041923. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorArgumentsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorReturn
open DeterministicSpectralRegularisation
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls
open NLAFFTClientResolventQueryCofactorData NLAFFTClientResolventQueryCofactorMetadata NLAFFTClientResolventQueryCofactorArguments

structure Returned (onLeft : Bool) (radix n k count B : ℕ) (s : MachineState) : Prop where
  rows : s.indices 0=(if onLeft then k else count)
  columns : s.indices 1=(if onLeft then count else k)
  output : s.indices 15=vectorBase onLeft radix n k count B
  vectorEnd : s.indices 16=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd onLeft radix n k count B
  fullEnd : s.indices 17=NLAFFTClientResolventQueryCofactorGeometry.finalEnd onLeft radix n k count B
  peak : s.indices 18=NLAFFTClientResolventQueryCofactorGeometry.finalEnd onLeft radix n k count B
  scratchStart : s.indices 19=B

structure Output (onLeft : Bool) (radix n k count B : ℕ) (initial final : MachineState) : Prop where
  execution : execute (cofactorProgram onLeft radix) 7 initial=some final
  pc : final.pc=address onLeft radix 7
  returned : Returned onLeft radix n k count B final
  memory : final.memory=initial.memory
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : final.registers=initial.registers

theorem return_execute (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hp : s.pc=address onLeft radix 6)
    (h : Cache n k p count queries lambda K L R B s)
    (hBase : s.indices 56514=vectorBase onLeft radix n k count B)
    (hVectorEnd : (if onLeft then s.indices 17 else s.indices 16)=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd onLeft radix n k count B)
    (hFullEnd : s.indices 17=NLAFFTClientResolventQueryCofactorGeometry.finalEnd onLeft radix n k count B) :
    ∃final,Output onLeft radix n k count B s final := by
  let final:=prepared onLeft radix 6 7 (returnAssignments onLeft) s
  have hArgs:=return_arguments onLeft radix n k p count queries lambda K L R B s h hBase hVectorEnd hFullEnd
  refine ⟨final,setup_execution onLeft radix 6 7 (returnAssignments onLeft) (by decide) rfl s hp,
    prepared_pc onLeft radix 6 7 (returnAssignments onLeft) s,?_,
    prepared_memory onLeft radix 6 7 (returnAssignments onLeft) s,?_,
    prepared_reals onLeft radix 6 7 (returnAssignments onLeft) s⟩
  · exact ⟨hArgs.1,hArgs.2.1,hArgs.2.2.1,hArgs.2.2.2.1,hArgs.2.2.2.2.1,
      hArgs.2.2.2.2.2.1,hArgs.2.2.2.2.2.2⟩
  · intro i hi
    exact setting_high onLeft radix 6 7 (returnAssignments onLeft) s
      (Or.inr (Or.inr (Or.inr rfl))) i hi

end NLAFFTClientResolventQueryCofactorReturn
