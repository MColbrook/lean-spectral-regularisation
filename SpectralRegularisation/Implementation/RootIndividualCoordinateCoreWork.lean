module

public import SpectralRegularisation.Implementation.RootIndividualCoordinateLayoutWork

@[expose] public section

/-! Write the original phase scalar and its rescaled 1-by-1 core as
complex words. The real and imaginary parts are computed by the RAM. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open DeterministicSpectralRegularisation NLAPolynomialDegree

def coreCode : Program := [
  .indexLiteral 128330 1 1,.indexAdd 128331 128313 128330 2,.indexAdd 128332 128314 128330 3,
  .mul 128330 128320 128321 4,.mul 128331 127040 128330 5,.mul 128332 127041 128330 6,
  .write 128313 127040 7,.write 128331 127041 8,.write 128314 128331 9,.write 128332 128332 10,.halt]

def rawScalar (s : MachineState) : ℂ := ⟨s.registers 127040,s.registers 127041⟩

def scalarWritten (s : MachineState) : MachineState :=
  let raw:=s.indices 128313
  let scaled:=s.indices 128314
  let factor:=s.registers 128320*s.registers 128321
  {s with pc:=10
          indices:=Function.update (Function.update (Function.update s.indices 128330 1) 128331 (raw+1)) 128332 (scaled+1)
          registers:=Function.update (Function.update (Function.update s.registers 128330 factor)
            128331 (s.registers 127040*factor)) 128332 (s.registers 127041*factor)
          memory:=Function.update (Function.update (Function.update (Function.update s.memory raw (s.registers 127040))
            (raw+1) (s.registers 127041)) scaled (s.registers 127040*factor)) (scaled+1) (s.registers 127041*factor)}

theorem core_exec (s : MachineState) (pc : s.pc=0) :
    execute coreCode 10 s=some (scalarWritten s) ∧ Halted coreCode (scalarWritten s) := by
  constructor
  · simp [coreCode,execute,step,scalarWritten,pc,Function.update]
  · rfl

theorem core_words (s : MachineState) (sep : s.indices 128313+2 ≤ s.indices 128314) :
    NLAPolynomialDegree.readComplex (scalarWritten s).memory (s.indices 128313) 0=rawScalar s ∧
      NLAPolynomialDegree.readComplex (scalarWritten s).memory (s.indices 128314) 0=
        rawScalar s*(s.registers 128320:ℂ)*(s.registers 128321:ℂ) := by
  have e1 : s.indices 128313≠s.indices 128314:=by omega
  have e2 : s.indices 128313≠s.indices 128314+1:=by omega
  have e3 : s.indices 128313+1≠s.indices 128314:=by omega
  constructor <;> apply Complex.ext <;>
    simp [NLAPolynomialDegree.readComplex,scalarWritten,rawScalar,Function.update,e1,e2,e3,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem core_memory (s : MachineState) (i : ℕ)
    (h : i<s.indices 128313 ∨ s.indices 128314+2 ≤ i) (sep : s.indices 128313+2 ≤ s.indices 128314) :
    (scalarWritten s).memory i=s.memory i := by
  simp [scalarWritten,Function.update_of_ne (by omega : i≠s.indices 128313),
    Function.update_of_ne (by omega : i≠s.indices 128313+1),
    Function.update_of_ne (by omega : i≠s.indices 128314),Function.update_of_ne (by omega : i≠s.indices 128314+1)]

theorem core_indices (s : MachineState) (i : ℕ) (hi : i < 128330 ∨ 128332 < i) :
    (scalarWritten s).indices i=s.indices i := by
  simp [scalarWritten,Function.update_of_ne (by omega : i≠128330),
    Function.update_of_ne (by omega : i≠128331),Function.update_of_ne (by omega : i≠128332)]

end NLARootIndividualCoordinateCall
end
