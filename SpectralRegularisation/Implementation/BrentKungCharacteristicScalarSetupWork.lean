module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicArgumentsWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicScalarSetup
open DeterministicSpectralRegularisation NLABrentKungCharacteristicProgram

def scalarReady (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 8 (-1)) 9 0}

theorem scalar_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute scaleLiterals 2 s=some (scalarReady s) := by
  simp [execute,step,scaleLiterals,scalarReady,hpc]

theorem scalar_setup_halted (s : MachineState) : Halted scaleLiterals (scalarReady s) := by
  simp [Halted,scaleLiterals,scalarReady]

theorem scalar_setup_value (s : MachineState) : NLAPolynomialDegree.leadingValue (scalarReady s)=(-1:ℂ) := by
  apply Complex.ext <;> simp [NLAPolynomialDegree.leadingValue,scalarReady]

theorem scalar_setup_frames (s : MachineState) :
    (scalarReady s).memory=s.memory ∧ (scalarReady s).indices=s.indices ∧
      (∀ r,32≤r → (scalarReady s).registers r=s.registers r) := by
  refine ⟨rfl,rfl,?_⟩
  intro r hr
  simp [scalarReady,Function.update_of_ne (by omega : r≠8),Function.update_of_ne (by omega : r≠9)]

end NLABrentKungCharacteristicScalarSetup
