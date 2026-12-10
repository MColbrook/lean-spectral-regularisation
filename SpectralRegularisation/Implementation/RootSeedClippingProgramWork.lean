module

public import SpectralRegularisation.Implementation.RootSeedMatrixFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation

/-- Raw ABI n0,H15,eta88; only six low real registers and index48800..48806 are scratch. -/
def clipProgram : Program := [
  .literal 5 0 1,
  .mul 4 88 88 2,
  .indexLiteral 48800 1 3,
  .indexLiteral 48801 2 4,
  .indexLiteral 48802 0 5,
  .indexMul 48803 48801 0 6,
  .indexAdd 48803 48803 48801 7,
  .indexMul 48804 48801 0 8,
  .indexAdd 48804 15 48804 9,
  .indexAdd 48805 48802 48800 10,
  .indexBranchLT 48805 0 11 22,
  .read 0 48804 12,
  .indexAdd 48806 48804 48800 13,
  .read 1 48806 14,
  .mul 2 0 0 15,
  .mul 3 1 1 16,
  .add 2 2 3 17,
  .branchLT 2 4 18 20,
  .write 48804 88 19,
  .write 48806 5 20,
  .indexAdd 48804 48804 48803 21,
  .indexAdd 48802 48802 48800 9,
  .halt]

def cellAt (memory : ℕ → ℝ) (address : ℕ) : ℂ := ⟨memory address,memory (address+1)⟩

def clipWrite (memory : ℕ → ℝ) (address : ℕ) (eta : ℝ) : ℕ → ℝ :=
  if Complex.normSq (cellAt memory address) < eta^2 then
    Function.update (Function.update memory address eta) (address+1) 0
  else memory

def clipFold (memory : ℕ → ℝ) (base n : ℕ) (eta : ℝ) : ℕ → (ℕ → ℝ)
  | 0 => memory
  | k+1 => clipWrite (clipFold memory base n eta k) (base+2*n+k*(2*n+2)) eta

theorem clipProgram_length : clipProgram.length=23:=rfl

end NLARootSeedClippingMachine
end
