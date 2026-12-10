module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairReturnWork; original source SHA256
b9173f96951953d13ffbfe3cde776a7964e000f4aae512693336d58c8e691137. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData NLAFFTClientResolventCofactorPairMetadata

structure Returned (radix n r s count S B : ℕ) (state : MachineState) : Prop where
  order : state.indices 0=n
  queryCount : state.indices 1=count
  rightSize : state.indices 2=r
  leftSize : state.indices 3=s
  rightBase : state.indices 15=NLAFFTClientResolventCofactorPairGeometry.rightBase radix n r s count S B
  leftBase : state.indices 16=NLAFFTClientResolventCofactorPairGeometry.leftBase radix n r s count S B
  fullEnd : state.indices 17=finalEnd radix n r s count S B
  peak : state.indices 18=finalEnd radix n r s count S B
  adjointBase : state.indices 19=B
  rightVectorEnd : state.indices 20=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B)
  leftVectorEnd : state.indices 21=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd false radix n s count
    (NLAFFTClientResolventCofactorPairGeometry.rightEnd radix n r s count S B)
  rightWorkspaceEnd : state.indices 22=NLAFFTClientResolventCofactorPairGeometry.rightEnd radix n r s count S B
  adjointWorkspaceEnd : state.indices 23=adjointEnd n s S B

theorem return_arguments (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (h : Cache n r s lambda Q F S queries count B state)
    (hRB : state.indices 57504=rightBase radix n r s count S B)
    (hRV : state.indices 57505=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B))
    (hRE : state.indices 57506=rightEnd radix n r s count S B)
    (hLB : state.indices 15=leftBase radix n r s count S B)
    (hLV : state.indices 16=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd false radix n s count
      (rightEnd radix n r s count S B))
    (hLE : state.indices 17=finalEnd radix n r s count S B) :
    Returned radix n r s count S B (prepared radix 6 7 returnAssignments state) := by
  constructor <;> simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.count_eq,h.B_eq,h.zero_eq,h.adjointEnd_eq,hRB,hRV,hRE,hLB,hLV,hLE]

structure Output (radix n r s count S B : ℕ) (initial final : MachineState) : Prop where
  execution : execute (pairProgram radix) 16 initial=some final
  pc : final.pc=address radix 7
  returned : Returned radix n r s count S B final
  memory : final.memory=initial.memory
  indices : ∀i,57600 ≤ i → final.indices i=initial.indices i
  reals : final.registers=initial.registers

theorem return_execute (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (hp : state.pc=address radix 6)
    (h : Cache n r s lambda Q F S queries count B state)
    (hRB : state.indices 57504=rightBase radix n r s count S B)
    (hRV : state.indices 57505=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B))
    (hRE : state.indices 57506=rightEnd radix n r s count S B)
    (hLB : state.indices 15=leftBase radix n r s count S B)
    (hLV : state.indices 16=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd false radix n s count
      (rightEnd radix n r s count S B))
    (hLE : state.indices 17=finalEnd radix n r s count S B) :
    ∃final,Output radix n r s count S B state final := by
  let final:=prepared radix 6 7 returnAssignments state
  refine ⟨final,setup_execution radix 6 7 returnAssignments (by decide) rfl state hp,
    prepared_pc radix 6 7 returnAssignments state,
    return_arguments radix n r s lambda Q F S queries count B state h hRB hRV hRE hLB hLV hLE,
    prepared_memory radix 6 7 returnAssignments state,?_,prepared_reals radix 6 7 returnAssignments state⟩
  intro i hi
  exact setting_high radix 6 7 returnAssignments state
    (Or.inr (Or.inr (Or.inr rfl))) i hi

end NLAFFTClientResolventCofactorPairReturn
