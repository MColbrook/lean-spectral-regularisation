module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchReturnWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchContract
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchInvariant
open NLASelectedCofactorBatchReturn

structure Result (column : Bool) (k count table output : ℕ)
    (initial final : MachineState) : Prop where
  returned : Returned k count output final
  values : ∀node,node<count → Certified column k table output node initial.memory final.memory
  memoryFrame : ∀x,x<output ∨ finalEnd count k output≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,56100 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,41 ≤ i → final.registers i=initial.registers i

theorem from_invariant (column : Bool) (k count table output : ℕ)
    (initial final : MachineState)
    (h : Invariant column k count table output count initial final)
    (hr : Returned k count output final) : Result column k count table output initial final :=
  ⟨hr,h.completed,h.memory,h.indices,h.reals⟩

end NLASelectedCofactorBatchContract
