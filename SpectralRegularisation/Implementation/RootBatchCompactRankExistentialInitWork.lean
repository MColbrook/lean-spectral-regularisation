module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutInitializeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode
theorem initial_layout_exists {n r l : ℕ}(s : MachineState)(pc : s.pc=0)(n0 : s.indices 180000=n)(r0 : s.indices 181210=r)(l0 : s.indices 181211=l) :
    ∃ a : MachineState,
    execute (program initArgs) 17 s=some a ∧ Halted (program initArgs) a ∧ a.memory=s.memory ∧ a.registers=s.registers ∧
    Sizes a.indices n r l ∧ a.indices 194070=s.indices 113707+2*n ∧ a.indices 194071=compactWords n r l ∧
    a.indices 194072=s.indices 31+compactWords n r l ∧ a.indices 194074=a.indices 194072 ∧
    ∀ i : ℕ, 20 ≤ i → i∉scratchPorts → a.indices i=s.indices i:=by
  exact ⟨_,init_layout s pc n0 r0 l0⟩
end NLARootBatch.RankStorage
end
