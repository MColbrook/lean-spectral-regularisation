module

public import SpectralRegularisation.Implementation.RootPairNormalisationFieldWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation

def selectHeader (zeroLength : ℕ) : Program :=
  [.literal 27 0 1,.branchEQ 4 27 2 (2+zeroLength)]

def selectedState (s : MachineState) : MachineState :=
  {s with pc:=0,registers:=Function.update s.registers 27 0}

def selectProgram (zero positive : Program) : Program :=
  embedProgram (selectHeader zero.length) zero
    (positive.map (relocateInstruction (2+zero.length) .halt)) .halt

theorem selectProgram_eq_positive (zero positive : Program) :
    selectProgram zero positive=embedProgram
      (selectHeader zero.length ++ zero.map (relocateInstruction 2 .halt)) positive [] .halt := by
  simp [selectProgram,embedProgram,selectHeader,List.append_assoc]
  intro a ha
  rw [show 2+zero.length=zero.length+1+1 by omega]

theorem header_execute (zero positive : Program) (s : MachineState) (hpc : s.pc=0) :
    execute (selectProgram zero positive) 2 s=
      some {selectedState s with pc:=if s.registers 4=0 then 2 else 2+zero.length} := by
  classical
  by_cases hc : s.registers 4=0
  <;> simp [execute,step,selectProgram,embedProgram,selectHeader,selectedState,hpc,hc]

theorem select_zero (zero positive : Program) (s f : MachineState) (t : ℕ)
    (hpc : s.pc=0) (hc : s.registers 4=0)
    (hr : execute zero t (selectedState s)=some f) (hh : Halted zero f) :
    execute (selectProgram zero positive) (2+t) s=some (relocateState 2 f) ∧
    Halted (selectProgram zero positive) (relocateState 2 f) := by
  have hHead : execute (selectProgram zero positive) 2 s=
      some (relocateState 2 (selectedState s)) := by
    simpa only [hc,ite_true,relocateState,selectedState] using header_execute zero positive s hpc
  have he:=embedProgram_execute (selectHeader zero.length) zero
    (positive.map (relocateInstruction (2+zero.length) .halt)) .halt t (selectedState s) f hr
  have ht:=embedProgram_halt_target (selectHeader zero.length) zero
    (positive.map (relocateInstruction (2+zero.length) .halt)) .halt f hh
  constructor
  · rw [execute_add,hHead]
    simpa [selectProgram,selectHeader] using he
  · simpa [Halted,selectProgram,selectHeader] using ht

theorem select_positive (zero positive : Program) (s f : MachineState) (t : ℕ)
    (hpc : s.pc=0) (hc : s.registers 4 ≠ 0)
    (hr : execute positive t (selectedState s)=some f) (hh : Halted positive f) :
    execute (selectProgram zero positive) (2+t) s=
      some (relocateState (2+zero.length) f) ∧
    Halted (selectProgram zero positive) (relocateState (2+zero.length) f) := by
  let before:=selectHeader zero.length ++ zero.map (relocateInstruction 2 .halt)
  have hB : before.length=2+zero.length := by simp [before,selectHeader] <;> omega
  have hHead : execute (selectProgram zero positive) 2 s=
      some (relocateState (2+zero.length) (selectedState s)) := by
    simpa only [hc,ite_false,relocateState,selectedState,Nat.add_zero] using header_execute zero positive s hpc
  have he:=embedProgram_execute before positive [] .halt t (selectedState s) f hr
  have ht:=embedProgram_halt_target before positive [] .halt f hh
  have hEq : selectProgram zero positive=embedProgram before positive [] .halt :=
    selectProgram_eq_positive zero positive
  rw [← hEq,hB] at he ht
  constructor
  · rw [execute_add,hHead]
    exact he
  · exact ht

end NLARootPairNormalisation
end
