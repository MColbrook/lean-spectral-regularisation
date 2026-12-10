module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGapMathWork

@[expose] public section

/-! Literal paired-word squared-distance kernel. The center is held in
REAL0/1; it reads node Nat114110 in the source array Nat114101 and returns
the exact squared Euclidean distance in REAL9. No source span, norm or
future execution witness is needed for this total ten-step kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorDistance
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector

def distanceProgram : Program := [
  .indexMul 114136 114110 114132 1,
  .indexAdd 114137 114101 114136 2,
  .read 2 114137 3,
  .indexAdd 114138 114137 114131 4,
  .read 3 114138 5,
  .sub 4 0 2 6,.sub 5 1 3 7,
  .mul 6 4 4 8,.mul 7 5 5 9,.add 9 6 7 10,.halt]

def realDifference (s : MachineState) : ℝ :=
  s.registers 0-s.memory (s.indices 114101+2*s.indices 114110)

def imagDifference (s : MachineState) : ℝ :=
  s.registers 1-s.memory (s.indices 114101+2*s.indices 114110+1)

def distanceValue (s : MachineState) : ℝ := (realDifference s)^2+(imagDifference s)^2

def finished (s : MachineState) : MachineState :=
  {s with
    pc:=10
    indices:=Function.update (Function.update (Function.update s.indices
      114136 (2*s.indices 114110)) 114137 (s.indices 114101+2*s.indices 114110))
      114138 (s.indices 114101+2*s.indices 114110+1)
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.registers
        2 (s.memory (s.indices 114101+2*s.indices 114110)))
        3 (s.memory (s.indices 114101+2*s.indices 114110+1)))
        4 (realDifference s)) 5 (imagDifference s))
        6 ((realDifference s)^2)) 7 ((imagDifference s)^2)) 9 (distanceValue s)}

theorem program_length : distanceProgram.length=11 := by decide

theorem program_correct (s : MachineState) (hp : s.pc=0)
    (hOne : s.indices 114131=1) (hTwo : s.indices 114132=2) :
    execute distanceProgram 10 s=some (finished s) := by
  simp [execute,step,distanceProgram,hp,hOne,hTwo,finished,realDifference,
    imagDifference,distanceValue,pow_two,Nat.mul_comm]

theorem program_halted (s : MachineState) : Halted distanceProgram (finished s) := by
  simp [Halted,distanceProgram,finished]

theorem finished_value (s : MachineState) : (finished s).registers 9=distanceValue s := by
  simp [finished]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory := rfl

theorem finished_registers (s : MachineState) (i : ℕ)
    (h2 : i≠2) (h3 : i≠3) (h4 : i≠4) (h5 : i≠5)
    (h6 : i≠6) (h7 : i≠7) (h9 : i≠9) :
    (finished s).registers i=s.registers i := by
  simp [finished,Function.update_apply,h2,h3,h4,h5,h6,h7,h9]

theorem finished_indices (s : MachineState) (i : ℕ)
    (h0 : i≠114136) (h1 : i≠114137) (h2 : i≠114138) :
    (finished s).indices i=s.indices i := by
  simp [finished,Function.update_apply,h0,h1,h2]

theorem distanceValue_meaning (s : MachineState) (i : ℕ)
    (hr : s.registers 0=s.memory (s.indices 114101+2*i))
    (hi : s.registers 1=s.memory (s.indices 114101+2*i+1)) :
    distanceValue s=distanceSq s.memory (s.indices 114101) i (s.indices 114110) := by
  simp only [distanceValue,realDifference,imagDifference,distanceSq,readComplex,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hr,hi]
  ring

end NLAIndividualReferenceSelectorDistance
end
