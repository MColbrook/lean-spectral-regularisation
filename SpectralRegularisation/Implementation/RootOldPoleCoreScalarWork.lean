module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual scalar core K=sigma*alpha*beta*c^2, stored as one paired
complex word at the live frontier. The exact stored positive-real core
will couple the flat q vector to the old-pole low-rank representation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleCoreScalar
open DeterministicSpectralRegularisation NLAPolynomialDegree

def coreScalar (s : MachineState) : ℝ :=
  s.registers 106134*s.registers 106102*s.registers 106103*(s.registers 106150)^2

def coreProgram : Program := [
  .indexLiteral 106090 0 1,.indexLiteral 106091 1 2,
  .indexAdd 106160 31 106090 3,.indexAdd 106161 106160 106091 4,
  .mul 106162 106150 106150 5,.mul 106163 106102 106103 6,
  .mul 106164 106134 106163 7,.mul 106165 106164 106162 8,
  .write 106160 106165 9,.literal 106166 0 10,.write 106161 106166 11,
  .indexAdd 31 106161 106091 12,.halt]

def computed (s : MachineState) : MachineState :=
  let c2 := s.registers 106150*s.registers 106150
  let ab := s.registers 106102*s.registers 106103
  let sab := s.registers 106134*ab
  let value := sab*c2
  {s with
    pc := 12
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 106090 0) 106091 1) 106160 (s.indices 31))
      106161 (s.indices 31+1)) 31 (s.indices 31+2)
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update s.registers 106162 c2) 106163 ab) 106164 sab) 106165 value) 106166 0
    memory := Function.update (Function.update s.memory (s.indices 31) value) (s.indices 31+1) 0}

theorem coreProgram_correct (s : MachineState) (hp : s.pc=0) :
    execute coreProgram 12 s=some (computed s) ∧ Halted coreProgram (computed s) := by
  constructor
  · simp [execute,step,coreProgram,computed,hp,Nat.add_assoc]
  · rfl

theorem computed_core (s : MachineState) :
    (computed s).indices 106160=s.indices 31 ∧ (computed s).indices 31=s.indices 31+2 ∧
      (computed s).registers 106165=coreScalar s ∧
      readComplex (computed s).memory ((computed s).indices 106160) 0=(coreScalar s:ℂ) := by
  refine ⟨by simp [computed],by simp [computed],?_,?_⟩
  · simp only [computed,Function.update_of_ne (by decide : (106165:ℕ)≠106166),Function.update_self]
    unfold coreScalar
    ring
  · apply Complex.ext <;> simp [computed,readComplex,coreScalar,←Complex.ofReal_pow] <;> ring

theorem computed_memory_frame (s : MachineState) (a : ℕ)
    (ha : a < s.indices 31 ∨ s.indices 31+2 ≤ a) : (computed s).memory a=s.memory a := by
  simp only [computed,Function.update_of_ne (by omega : a≠s.indices 31+1),
    Function.update_of_ne (by omega : a≠s.indices 31)]

theorem computed_index_frame (s : MachineState) (i : ℕ)
    (h31 : i≠31) (h90 : i≠106090) (h91 : i≠106091) (h160 : i≠106160) (h161 : i≠106161) :
    (computed s).indices i=s.indices i := by
  simp only [computed,Function.update_of_ne h31,Function.update_of_ne h161,
    Function.update_of_ne h160,Function.update_of_ne h91,Function.update_of_ne h90]

theorem computed_real_frame (s : MachineState) (i : ℕ) (hi : i < 106162 ∨ 106167 ≤ i) :
    (computed s).registers i=s.registers i := by
  simp only [computed,Function.update_of_ne (by omega : i≠106166),
    Function.update_of_ne (by omega : i≠106165),Function.update_of_ne (by omega : i≠106164),
    Function.update_of_ne (by omega : i≠106163),Function.update_of_ne (by omega : i≠106162)]

theorem core_positive (s : MachineState) (hs : 0 < s.registers 106134)
    (ha : 0 < s.registers 106102) (hb : 0 < s.registers 106103)
    (hc : 0 < s.registers 106150) : 0 < coreScalar s := by
  unfold coreScalar
  positivity

end NLARootOldPoleCoreScalar
end
