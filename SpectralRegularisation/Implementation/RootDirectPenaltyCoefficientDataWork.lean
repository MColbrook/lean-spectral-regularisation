module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Approved58-op direct individual/terminal coefficient program and exact raw result. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation NLAPolynomialDegree Matrix
open scoped BigOperators

def order (s : MachineState) : ℕ := s.indices 0
def level (s : MachineState) : ℕ := s.indices 91010
def delta (s : MachineState) : ℝ := s.registers 90000
def radius (s : MachineState) : ℝ := s.registers 106180
def matrix (s : MachineState) : CMatrix (order s) :=
  NLAMatrixMemoryRefinement.readMatrix s.memory (s.indices 118000) (order s)
def column (s : MachineState) : Fin (order s) → ℂ :=
  fun i=>readComplex s.memory (s.indices 118001) i.val
def ordinaryRow (s : MachineState) : Fin (order s) → ℂ :=
  fun j=>readComplex s.memory (s.indices 118002) j.val
def direction (s : MachineState) : CMatrix (order s) :=
  NLARootLocalStagePotential.rowOuter (column s) (ordinaryRow s)
def nu (s : MachineState) : ℝ :=
  (2:ℝ)^24*(order s:ℝ)^2*(level s:ℝ)/(delta s)^2
def coefficient (s : MachineState) : ℂ :=
  ((2*nu s*radius s:ℝ):ℂ)*Matrix.trace ((matrix s)ᴴ*direction s)
def output (s : MachineState) : ℂ := ⟨s.registers 118190,s.registers 118191⟩
def ticks (n : ℕ) : ℕ := 18*n^2+19*n+22

def coefficientProgram : Program := [
  .indexLiteral 118010 0 1,
  .indexLiteral 118011 1 2,
  .indexLiteral 118012 2 3,
  .indexAdd 118020 118000 118010 4,
  .indexAdd 118021 118001 118010 5,
  .indexLiteral 118023 0 6,
  .indexToReal 118000 0 7,
  .indexToReal 118001 91010 8,
  .mul 118002 90000 90000 9,
  .mul 118003 118000 118000 10,
  .literal 118004 16777216 11,
  .mul 118005 118004 118003 12,
  .mul 118005 118005 118001 13,
  .div 118005 118005 118002 14,
  .literal 118007 2 15,
  .mul 118006 118005 118007 16,
  .mul 118006 118006 106180 17,
  .literal 118010 0 18,
  .literal 118011 0 19,
  .indexBranchLT 118023 0 20 55,
  .read 118014 118021 21,
  .indexAdd 118021 118021 118011 22,
  .read 118015 118021 23,
  .indexAdd 118021 118021 118011 24,
  .literal 118012 0 25,
  .literal 118013 0 26,
  .indexAdd 118022 118002 118010 27,
  .indexLiteral 118024 0 28,
  .indexBranchLT 118024 0 29 46,
  .read 118016 118020 30,
  .indexAdd 118020 118020 118011 31,
  .read 118017 118020 32,
  .indexAdd 118020 118020 118011 33,
  .read 118018 118022 34,
  .indexAdd 118022 118022 118011 35,
  .read 118019 118022 36,
  .indexAdd 118022 118022 118011 37,
  .mul 118020 118016 118018 38,
  .mul 118021 118017 118019 39,
  .add 118020 118020 118021 40,
  .mul 118022 118016 118019 41,
  .mul 118023 118017 118018 42,
  .sub 118022 118022 118023 43,
  .add 118012 118012 118020 44,
  .add 118013 118013 118022 45,
  .indexAdd 118024 118024 118011 28,
  .mul 118020 118014 118012 47,
  .mul 118021 118015 118013 48,
  .sub 118020 118020 118021 49,
  .mul 118022 118014 118013 50,
  .mul 118023 118015 118012 51,
  .add 118022 118022 118023 52,
  .add 118010 118010 118020 53,
  .add 118011 118011 118022 54,
  .indexAdd 118023 118023 118011 19,
  .mul 118190 118006 118010 56,
  .mul 118191 118006 118011 57,
  .halt]

structure Result (initial final : MachineState) : Prop where
  nu_value : final.registers 118005=nu initial
  multiplier_value : final.registers 118006=2*nu initial*radius initial
  trace_value : (⟨final.registers 118010,final.registers 118011⟩:ℂ)=
    Matrix.trace ((matrix initial)ᴴ*direction initial)
  value : output final=coefficient initial
  memory : final.memory=initial.memory
  indices : ∀ i : ℕ,(i<118003 ∨ 118200 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i : ℕ,(i<118000 ∨ 118200 ≤ i) → final.registers i=initial.registers i

theorem program_length : coefficientProgram.length=58 := rfl

end NLARootDirectPenaltyCoefficient
end
