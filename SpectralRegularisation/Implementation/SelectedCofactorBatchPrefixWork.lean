module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchPrefix
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchData NLASelectedCofactorBatchMetadata

structure Output (column : Bool) (k count table output : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (batchProgram column) 21 initial=some final
  pc : final.pc=address column 2
  ready : Ready k count table output 0 final
  memory : final.memory=initial.memory
  reals : final.registers=initial.registers
  indices : ∀i,56100 ≤ i → final.indices i=initial.indices i

theorem prefix_correct (column : Bool) (k count table output : ℕ)
    (s : MachineState) (hp : s.pc=0)
    (hk : s.indices 56000=k) (hc : s.indices 56001=count)
    (ht : s.indices 56002=table) (ho : s.indices 56003=output) :
    ∃final,Output column k count table output s final := by
  let mid:=prepared column 0 1 layoutAssignments s
  have h0 : execute (batchProgram column) 17 s=some mid :=
    setup_execution column 0 1 layoutAssignments (by decide) rfl s
      (by simpa [address] using hp)
  have hCache:=layout_ready column k count table output s hk hc ht ho
  let final:=prepared column 1 2 initialAssignments mid
  have h1 : execute (batchProgram column) 4 mid=some final :=
    setup_execution column 1 2 initialAssignments (by decide) rfl mid
      (prepared_pc column 0 1 layoutAssignments s)
  refine ⟨final,?_,prepared_pc column 1 2 initialAssignments mid,
    initial_ready column k count table output mid hCache,?_,?_,?_⟩
  · rw [show 21=17+4 by omega,execute_add,h0,Option.bind_some]
    exact h1
  · exact (prepared_memory column 1 2 initialAssignments mid).trans
      (prepared_memory column 0 1 layoutAssignments s)
  · exact (prepared_reals column 1 2 initialAssignments mid).trans
      (prepared_reals column 0 1 layoutAssignments s)
  · intro i hi
    exact (setting_high column 1 2 initialAssignments mid (Or.inr (Or.inl rfl)) i hi).trans
      (setting_high column 0 1 layoutAssignments s (Or.inl rfl) i hi)

end NLASelectedCofactorBatchPrefix
