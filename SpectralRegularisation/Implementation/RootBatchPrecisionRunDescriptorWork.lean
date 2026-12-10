module

public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed

/-- Five-word intermediate run record: start, size, bit precision, cumulative
height and level exponent. The full target-specific directory is built later. -/
def runNaturalFields : List (ℕ × ℕ) := [(0,180010),(1,180011),(3,180000)]
def runRealFields : List (ℕ × ℕ) := [(2,180002),(4,180004)]
def emitRunDescriptor : Program := sequenceProgram (storeNatFields runNaturalFields) (storeRealFields runRealFields)

/-- Reuse the existing checked natural/real directory writers, retaining
all caller ports at least 132700 and the allocation frontier. -/
theorem emit_run_descriptor (a : MachineState) (pc : a.pc = 0) :
    ∃ f, execute emitRunDescriptor 29 a = some f ∧ Halted emitRunDescriptor f ∧
      (∀ x ∈ runNaturalFields, f.memory (a.indices 133005+x.1) = (a.indices x.2 : ℝ)) ∧
      (∀ x ∈ runRealFields, f.memory (a.indices 133005+x.1) = a.registers x.2) ∧
      (∀ j, j < a.indices 133005 ∨ a.indices 133005+5 ≤ j → f.memory j = a.memory j) ∧
      (∀ k, 132700 ≤ k → f.indices k = a.indices k) ∧
      (∀ k, 132700 ≤ k → f.registers k = a.registers k) ∧ f.indices 31 = a.indices 31 := by
  have np : ∀ x ∈ runNaturalFields, 132700 ≤ x.2 := by decide +kernel
  have rp : ∀ x ∈ runRealFields, 132700 ≤ x.2 := by decide +kernel
  have nb : ∀ x ∈ runNaturalFields, x.1=0 ∨ x.1=1 ∨ x.1=3 := by decide +kernel
  have rb : ∀ x ∈ runRealFields, x.1=2 ∨ x.1=4 := by decide +kernel
  obtain ⟨g,first,halt,natural,old,indices,reals,front⟩ :=
    store_natural_directory runNaturalFields a pc (by decide +kernel) np
  let c := {g with pc := 0}
  obtain ⟨f,second,stop,real,unchanged,ix,rr,top⟩ :=
    store_real_directory runRealFields c rfl (by decide +kernel) rp
  have address : c.indices 133005 = a.indices 133005 := indices _ (by decide)
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ first halt second,halted_sequence _ _ _ stop,?_,?_,?_,?_,?_,top.trans front⟩
  · intro x hx
    apply Eq.trans (unchanged _ _) (natural x hx)
    intro y hy
    rw [address]
    have n := nb x hx
    have r := rb y hy
    omega
  · intro x hx
    have value := real x hx
    rw [address] at value
    exact value.trans (reals x.2 (rp x hx))
  · intro j outside
    apply Eq.trans (unchanged j _) (old j _)
    · intro x hx
      rw [address]
      have bounds := rb x hx
      omega
    · intro x hx
      have bounds := nb x hx
      omega
  · intro k hk
    exact (ix k hk).trans (indices k hk)
  · intro k hk
    exact (rr k hk).trans (reals k hk)

end NLARootBatch.PrecisionGroups
end
