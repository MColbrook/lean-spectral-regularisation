module

public import SpectralRegularisation.Implementation.RootProductWrapperWriteCertificateWork
public import SpectralRegularisation.Implementation.RootProductWrapperPermutationWork
public import SpectralRegularisation.Implementation.RootNaturalRegisterBoundsWork

@[expose] public section

/-! Kernel-certified register bound and exact execution transfer for the
immutable multiplication wrapper. No polynomial-product execution or final
runtime premise is introduced or discharged in this module. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootProductRegisterCertificate
open DeterministicSpectralRegularisation NLARootNaturalRegisterCompiler

theorem inventory_permutation_bound (d : ℕ) (hd : d ∈ writeInventory) :
    registerPermutation d < 1024 := by
  have hb : writeInventory.all (fun i => decide (registerPermutation i < 1024))=true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hb d hd)

theorem wrapper_write_bound (d : ℕ)
    (hd : d ∈ naturalWrites NLAQuotientProductWrapperProgram.wrapperProgram) :
    registerPermutation d < 1024 := by
  have hm : d ∈ (naturalWrites NLAQuotientProductWrapperProgram.wrapperProgram).eraseDups :=
    List.mem_eraseDups.mpr hd
  rw [wrapper_writes_eraseDups] at hm
  exact inventory_permutation_bound d hm

def compiledProgram : Program :=
  renameProgram registerPermutation NLAQuotientProductWrapperProgram.wrapperProgram

theorem compiled_index_frame (ticks : ℕ) (s t : MachineState)
    (he : execute compiledProgram ticks s=some t) (i : ℕ) (hi : 1024 ≤ i) :
    t.indices i=s.indices i :=
  renamed_index_frame registerPermutation NLAQuotientProductWrapperProgram.wrapperProgram
    1024 wrapper_write_bound ticks s t he i hi

theorem renamed_abi (s : MachineState) (i : ℕ) (hi : i ∈ [0,1,15,16,17,18]) :
    (renameState registerPermutation s).indices i=s.indices i :=
  renameState_fixed_index registerPermutation s i (permutation_fixes_abi i hi)

theorem compiled_run (ticks : ℕ) (initial final : MachineState)
    (he : execute NLAQuotientProductWrapperProgram.wrapperProgram ticks initial=some final)
    (hh : Halted NLAQuotientProductWrapperProgram.wrapperProgram final) :
    ∃f,execute compiledProgram ticks (renameState registerPermutation initial)=some f ∧
      Halted compiledProgram f ∧ f.memory=final.memory ∧ f.registers=final.registers ∧
      (∀i,1024 ≤ i → f.indices i=(renameState registerPermutation initial).indices i) :=
  renamed_run registerPermutation NLAQuotientProductWrapperProgram.wrapperProgram
    1024 wrapper_write_bound ticks initial final he hh

end NLARootProductRegisterCertificate
end
