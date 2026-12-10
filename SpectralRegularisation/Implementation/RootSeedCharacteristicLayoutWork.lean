module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem capture_layout (s : MachineState) (hL : NLARootSeedBasisMachine.Layout s) :
    NLARootSeedBasisMachine.Layout {run captureAssignments s with pc:=0} :=by
  have h0:=capture_low s 0 (by decide)
  have h15:=capture_low s 15 (by decide)
  have h16:=capture_low s 16 (by decide)
  have h17:=capture_low s 17 (by decide)
  have h18:=capture_low s 18 (by decide)
  have h19:=capture_low s 19 (by decide)
  have h20:=capture_low s 20 (by decide)
  have h21:=capture_low s 21 (by decide)
  have h22:=capture_low s 22 (by decide)
  have h23:=capture_low s 23 (by decide)
  have h24:=capture_low s 24 (by decide)
  constructor
  · simpa only [h0] using hL.count
  · simpa only [h0,h15,h16] using hL.ah
  · simpa only [h0,h16,h17] using hL.hu
  · simpa only [h0,h17,h18] using hL.uv
  · simpa only [h0,h18,h19] using hL.vk
  · simpa only [h0,h19,h20] using hL.kw
  · simpa only [h0,h20,h21] using hL.wx
  · simpa only [h0,h21,h22] using hL.xy
  · simpa only [h0,h22,h23] using hL.yb
  · simpa only [h0,h23,h24] using hL.bc

theorem coefficient_separation (s : MachineState) :
    s.indices 24+2*s.indices 0*s.indices 0 ≤ coefficientBase s :=by
  simp only [coefficientBase,Nat.mul_assoc,le_refl]

theorem last_vector_separation (s : MachineState) (hL : NLARootSeedBasisMachine.Layout s) :
    s.indices 22+2*s.indices 0 ≤ coefficientBase s :=
  hL.vector_before_c.2.trans (by unfold coefficientBase;omega)

theorem monic_setup_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run monicAssignments s=monicState initial s :=by
  simp [monicAssignments,run,applyAssignment,destination,value,monicState,
    h.count,h.ebase,h.pbase,h.zero,hpc]

theorem monic_setup_correct {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute monicSetupProgram 3 s=some (monicState initial s) ∧
      Halted monicSetupProgram (monicState initial s) :=by
  have he:=program_correct monicAssignments s hpc
  rw [monic_setup_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

theorem monic_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (monicState initial s) :=by
  apply h.preserved
  intro i hi
  simp [monicState,Function.update_apply,
    show i ≠ 0 by unfold cacheIndex at hi;omega,
    show i ≠ 15 by unfold cacheIndex at hi;omega,
    show i ≠ 16 by unfold cacheIndex at hi;omega]

theorem monic_high (initial s : MachineState) (i : ℕ) (hi : 63100 ≤ i) :
    (monicState initial s).indices i=s.indices i :=by
  simp [monicState,Function.update_apply,show i ≠ 0 by omega,
    show i ≠ 15 by omega,show i ≠ 16 by omega]

end NLARootSeedCharacteristicMachine
end
