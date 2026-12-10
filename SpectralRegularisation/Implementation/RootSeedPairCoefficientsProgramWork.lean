module

public import SpectralRegularisation.Implementation.RootPairNormalisationExecutionWork

@[expose] public section

/-! Ordinary coefficient writer after the executed pair normalizer. The zero
branch writes two identities without dividing. The positive branch uses the
well-scaled quotient upper^2/q and the actual normalized components. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation

def coefficientProgram : Program := [
  .literal 76 0 1,
  .branchEQ 16 76 2 19,
  .literal 60 1 3,
  .literal 61 0 4,
  .literal 62 0 5,
  .literal 63 0 6,
  .literal 64 0 7,
  .literal 65 0 8,
  .literal 66 1 9,
  .literal 67 0 10,
  .literal 68 1 11,
  .literal 69 0 12,
  .literal 70 0 13,
  .literal 71 0 14,
  .literal 72 0 15,
  .literal 73 0 16,
  .literal 74 1 17,
  .literal 75 0 18,
  .halt,
  .copy 60 10 20,
  .sub 61 76 11 21,
  .copy 62 12 22,
  .sub 63 76 13 23,
  .sub 64 76 12 24,
  .sub 65 76 13 25,
  .copy 66 10 26,
  .copy 67 11 27,
  .mul 77 14 14 28,
  .div 78 77 9 29,
  .mul 68 78 10 30,
  .mul 69 78 11 31,
  .mul 70 78 64 32,
  .mul 71 78 13 33,
  .mul 72 78 12 34,
  .mul 73 78 13 35,
  .mul 74 78 10 36,
  .mul 75 78 61 37,
  .halt]

def preparedCoefficients (s : MachineState) (pc : ℕ) : MachineState :=
  {s with pc:=pc,registers:=Function.update s.registers 76 0}

def coefficients (r : ℕ → ℝ) (base : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ⟨r (base+2*(2*i.val+j.val)),r (base+2*(2*i.val+j.val)+1)⟩

def leftValues (r : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨r 10,-r 11⟩,⟨r 12,-r 13⟩;⟨-r 12,-r 13⟩,⟨r 10,r 11⟩]

def rightValues (r : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t:=(r 14)^2/r 9
  !![⟨t*r 10,t*r 11⟩,⟨t*(-r 12),t*r 13⟩;⟨t*r 12,t*r 13⟩,⟨t*r 10,t*(-r 11)⟩]

end NLARootSeedPairCoefficients
end
