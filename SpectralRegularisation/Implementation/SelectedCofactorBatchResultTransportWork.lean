module

public import SpectralRegularisation.Implementation.AdjugateVectorContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchResultTransport
open DeterministicSpectralRegularisation NLAAdjugateVectorContract

theorem transport (k source output : ℕ) (initial before result after : MachineState)
    (h : Result k source output before result)
    (hBeforeMemory : before.memory=initial.memory)
    (hBeforeIndices : ∀i,55100 ≤ i → before.indices i=initial.indices i)
    (hBeforeReals : before.registers=initial.registers)
    (hAfterMemory : after.memory=result.memory)
    (hAfterIndices : after.indices=result.indices)
    (hAfterReals : after.registers=result.registers) : Result k source output initial after := by
  constructor
  · rw [hAfterIndices];exact h.order
  · rw [hAfterIndices];exact h.outputBase
  · rw [hAfterIndices];exact h.rightPointer
  · rw [hAfterIndices];exact h.leftPointer
  · rw [hAfterIndices];exact h.endPointer
  · rw [hAfterMemory,←hBeforeMemory];exact h.table
  · intro hk
    simpa only [hAfterIndices,hAfterReals] using h.empty hk
  · intro hk
    simpa only [hAfterIndices,hAfterMemory,hAfterReals] using h.positive hk
  · intro i j hj
    have hj' : j.val=result.indices 2 := by rw [←hAfterIndices];exact hj
    rw [hAfterMemory,←hBeforeMemory]
    exact h.column i j hj'
  · intro i j hi
    have hi' : i.val=result.indices 1 := by rw [←hAfterIndices];exact hi
    rw [hAfterMemory,←hBeforeMemory]
    exact h.row i j hi'
  · intro x hx
    rw [hAfterMemory]
    exact (h.memoryFrame x hx).trans (congrFun hBeforeMemory x)
  · intro i hi
    rw [hAfterIndices]
    exact (h.indexFrame i hi).trans (hBeforeIndices i hi)
  · intro i hi
    rw [hAfterReals]
    exact (h.realFrame i hi).trans (congrFun hBeforeReals i)

end NLASelectedCofactorBatchResultTransport
