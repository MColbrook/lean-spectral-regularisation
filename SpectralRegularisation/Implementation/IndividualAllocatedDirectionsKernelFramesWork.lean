module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPersistentWork

@[expose] public section

/-! Small opaque transports for checked kernel output frames. The actual
caller obtains all these frames from each internally constructed execution. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAIndividualAllocatedDirectionsProgram NLAIndividualPhysicalSigns

theorem protected_ge89 (r : ℕ) (hr : ProtectedReal r) : 89 ≤ r := by unfold ProtectedReal at hr;omega

theorem Persistent.large_output {initial current final : MachineState} (h : Persistent initial current)
    (output count natBound realBound : ℕ) (hn : natBound ≤ 90000) (hr : realBound ≤ 89)
    (hL : initial.indices 31 ≤ output) (hU : output+count ≤ memoryEnd initial)
    (hI : ∀ i,natBound ≤ i → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ output+count ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,realBound ≤ r → final.registers r=current.registers r) : Persistent initial final := by
  apply h.output output count hL hU
  · intro i hi
    exact hI i (by have hh:=stable_low i hi;omega)
  · intro i hi ho
    exact hI i (by omega)
  · exact hM
  · intro r hp
    exact hR r (by have hh:=protected_ge89 r hp;omega)

theorem Persistent.sparse_output {initial current final : MachineState} (h : Persistent initial current)
    (output count : ℕ) (forbidden : List ℕ)
    (hForbidden : ∀ i,i∈forbidden → 110100 ≤ i ∧ i < 110900)
    (hL : initial.indices 31 ≤ output) (hU : output+count ≤ memoryEnd initial)
    (hI : ∀ i,i∉forbidden → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ output+count ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,ProtectedReal r → final.registers r=current.registers r) : Persistent initial final := by
  apply h.output output count hL hU
  · intro i hi
    apply hI i
    intro hm
    have hh:=hForbidden i hm
    unfold StableIndex at hi
    omega
  · intro i hi ho
    apply hI i
    intro hm
    have hh:=hForbidden i hm
    omega
  · exact hM
  · exact hR

theorem Persistent.threshold {initial current final : MachineState} (h : Persistent initial current)
    (hI : ∀ i,i < 110100 ∨ 110106 ≤ i → final.indices i=current.indices i)
    (hM : final.memory=current.memory)
    (hR : ∀ r,r≠0 → r≠1 → r≠2 → r≠3 → r≠4 → r≠190 → final.registers r=current.registers r) :
    Persistent initial final := by
  apply h.transfer
  · intro i hi
    apply hI
    unfold StableIndex at hi
    omega
  · intro i hi ho
    apply hI
    omega
  · intro a ha
    exact congrFun hM a
  · intro r hr
    have hh:=protected_ge89 r hr
    have h190 : r≠190 := by unfold ProtectedReal at hr;omega
    exact hR r (by omega) (by omega) (by omega) (by omega) (by omega) h190

theorem Persistent.sigma {initial current : MachineState} (h : Persistent initial current) (pc : ℕ) :
    Persistent initial {current with pc:=pc,registers:=Function.update current.registers 191 1} := by
  apply h.transfer
  · intro _ _;rfl
  · intro _ _ _;rfl
  · intro _ _;rfl
  · intro r hr
    have hn : r≠191 := by unfold ProtectedReal at hr;omega
    exact Function.update_of_ne hn _ _

theorem copy_real_writes : NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 9 := by rfl

end NLAIndividualAllocatedDirectionsState
end
