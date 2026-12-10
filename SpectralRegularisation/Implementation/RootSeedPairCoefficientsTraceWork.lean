module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsFieldWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation NLARootComplexPairMix

def zeroResult (s : MachineState) : MachineState :=
  zero1 (zero0 (preparedCoefficients s 2))

def positiveResult (s : MachineState) : MachineState :=
  positive4 (positive3 (positive2 (positive1 (positive0 (preparedCoefficients s 19)))))

theorem zero_execute (s : MachineState) (hpc : s.pc=0) (hz : s.registers 16=0) :
    execute coefficientProgram 18 s=some (zeroResult s) ∧ Halted coefficientProgram (zeroResult s) := by
  have h0:=zero_header_execute s hpc hz
  have h1:=zero0_execute (preparedCoefficients s 2) rfl
  have h2:=zero1_execute (zero0 (preparedCoefficients s 2)) rfl
  exact ⟨execute_join h0 (execute_join h1 h2),by simp [Halted,zeroResult,zero1,coefficientProgram]⟩

theorem positive_execute (s : MachineState) (hpc : s.pc=0)
    (hz : s.registers 16 ≠ 0) (hq : s.registers 9 ≠ 0) :
    execute coefficientProgram 20 s=some (positiveResult s) ∧ Halted coefficientProgram (positiveResult s) := by
  let u:=preparedCoefficients s 19
  let v:=positive0 u
  let w:=positive1 v
  let x:=positive2 w
  let y:=positive3 x
  have h0:=positive_header_execute s hpc hz
  have h1:=positive0_execute u rfl
  have h2:=positive1_execute v rfl
  have hq' : w.registers 9 ≠ 0 := by simpa [w,v,u,positive1,positive0,preparedCoefficients] using hq
  have h3:=positive2_execute w rfl hq'
  have h4:=positive3_execute x rfl
  have h5:=positive4_execute y rfl
  exact ⟨execute_join h0 (execute_join h1 (execute_join h2 (execute_join h3 (execute_join h4 h5)))),
    by simp [Halted,positiveResult,positive4,coefficientProgram]⟩

theorem zero_data (s : MachineState) :
    (zeroResult s).memory=s.memory ∧ (zeroResult s).indices=s.indices ∧
    (∀r, (r < 60 ∨ 79 ≤ r) → (zeroResult s).registers r=s.registers r) ∧
    coefficients (zeroResult s).registers 60=1 ∧ coefficients (zeroResult s).registers 68=1 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro r hr
    simp [zeroResult,zero1,zero0,preparedCoefficients,Function.update_apply,
      show r ≠ 60 by omega,show r ≠ 61 by omega,show r ≠ 62 by omega,show r ≠ 63 by omega,
      show r ≠ 64 by omega,show r ≠ 65 by omega,show r ≠ 66 by omega,show r ≠ 67 by omega,
      show r ≠ 68 by omega,show r ≠ 69 by omega,show r ≠ 70 by omega,show r ≠ 71 by omega,
      show r ≠ 72 by omega,show r ≠ 73 by omega,show r ≠ 74 by omega,show r ≠ 75 by omega,show r ≠ 76 by omega]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coefficients,zeroResult,zero1,zero0,preparedCoefficients] <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coefficients,zeroResult,zero1,zero0,preparedCoefficients] <;> rfl

theorem positive_data (s : MachineState) :
    (positiveResult s).memory=s.memory ∧ (positiveResult s).indices=s.indices ∧
    (∀r, (r < 60 ∨ 79 ≤ r) → (positiveResult s).registers r=s.registers r) ∧
    coefficients (positiveResult s).registers 60=leftValues s.registers ∧
    coefficients (positiveResult s).registers 68=rightValues s.registers := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro r hr
    simp [positiveResult,positive4,positive3,positive2,positive1,positive0,preparedCoefficients,
      Function.update_apply,show r ≠ 60 by omega,show r ≠ 61 by omega,show r ≠ 62 by omega,show r ≠ 63 by omega,
      show r ≠ 64 by omega,show r ≠ 65 by omega,show r ≠ 66 by omega,show r ≠ 67 by omega,
      show r ≠ 68 by omega,show r ≠ 69 by omega,show r ≠ 70 by omega,show r ≠ 71 by omega,
      show r ≠ 72 by omega,show r ≠ 73 by omega,show r ≠ 74 by omega,show r ≠ 75 by omega,
      show r ≠ 76 by omega,show r ≠ 77 by omega,show r ≠ 78 by omega]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coefficients,leftValues,positiveResult,positive4,positive3,positive2,positive1,positive0,preparedCoefficients]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coefficients,rightValues,positiveResult,positive4,positive3,positive2,positive1,positive0,preparedCoefficients,pow_two]

end NLARootSeedPairCoefficients
end
