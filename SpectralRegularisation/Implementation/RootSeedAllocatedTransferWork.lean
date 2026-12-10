module

public import SpectralRegularisation.Implementation.RootSeedAllocatedSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedMachine
open DeterministicSpectralRegularisation

theorem basis_output_transfer {q R : ℕ} {s f g : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs)
    (hm : g.memory=f.memory) (hr : g.registers=f.registers) (hi : g.indices=f.indices) :
    NLARootSeedBasisMachine.Output q R s g pairs :=by
  cases h
  constructor <;> simp_all [hm,hr,hi]

theorem characteristic_output_transfer {q R : ℕ} {s f g : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs)
    (hm : g.memory=f.memory) (hr : g.registers=f.registers) (hi : g.indices=f.indices) :
    NLARootSeedCharacteristicMachine.Output q R s g pairs :=by
  obtain ⟨hSeed,hE,hP,hCoefficients,hIndex,hReal⟩:=h
  constructor
  · exact basis_output_transfer hSeed hm hr hi
  · exact (congrFun hi 25).trans hE
  · exact (congrFun hi 26).trans hP
  · simpa only [hm,hi] using hCoefficients
  · intro k hk
    exact (congrFun hi k).trans (hIndex k hk)
  · intro k hk
    exact (congrFun hr k).trans (hReal k hk)

end NLARootSeedAllocatedMachine
end
