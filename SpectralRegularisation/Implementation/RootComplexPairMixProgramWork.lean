module

public import SpectralRegularisation

@[expose] public section

/-! In-place two-vector complex mixer. Inputs count0, bases15/16, real-word
stride17; coefficients60..67. Both complex cells are read before either write.
Private naturals48500..48505; real scratch0..9. No initialized scratch input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

def mixProgram : Program := [
  .indexLiteral 48504 1 1,
  .indexLiteral 48500 0 2,
  .indexBranchLT 48500 0 3 47,
  .indexMul 48501 48500 17 4,
  .indexAdd 48502 15 48501 5,
  .indexAdd 48503 16 48501 6,
  .read 0 48502 7,
  .indexAdd 48505 48502 48504 8,
  .read 1 48505 9,
  .read 2 48503 10,
  .indexAdd 48505 48503 48504 11,
  .read 3 48505 12,
  .mul 8 60 0 13,
  .mul 9 61 1 14,
  .sub 4 8 9 15,
  .mul 8 60 1 16,
  .mul 9 61 0 17,
  .add 5 8 9 18,
  .mul 8 62 2 19,
  .mul 9 63 3 20,
  .sub 8 8 9 21,
  .add 4 4 8 22,
  .mul 8 62 3 23,
  .mul 9 63 2 24,
  .add 8 8 9 25,
  .add 5 5 8 26,
  .mul 8 64 0 27,
  .mul 9 65 1 28,
  .sub 6 8 9 29,
  .mul 8 64 1 30,
  .mul 9 65 0 31,
  .add 7 8 9 32,
  .mul 8 66 2 33,
  .mul 9 67 3 34,
  .sub 8 8 9 35,
  .add 6 6 8 36,
  .mul 8 66 3 37,
  .mul 9 67 2 38,
  .add 8 8 9 39,
  .add 7 7 8 40,
  .write 48502 4 41,
  .indexAdd 48505 48502 48504 42,
  .write 48505 5 43,
  .write 48503 6 44,
  .indexAdd 48505 48503 48504 45,
  .write 48505 7 46,
  .indexAdd 48500 48500 48504 2,
  .halt]

def initialisedMix (s : MachineState) : MachineState :=
  {s with pc:=2,indices:=Function.update (Function.update s.indices 48504 1) 48500 0}

def preparedMix (s : MachineState) : MachineState :=
  let d:=s.indices 48500*s.indices 17
  let a:=s.indices 15+d
  let b:=s.indices 16+d
  let i:=Function.update s.indices 48501 d
  let i:=Function.update i 48502 a
  let i:=Function.update i 48503 b
  let i:=Function.update i 48505 (b+1)
  let r:=Function.update s.registers 0 (s.memory a)
  let r:=Function.update r 1 (s.memory (a+1))
  let r:=Function.update r 2 (s.memory b)
  let r:=Function.update r 3 (s.memory (b+1))
  {s with pc:=12,registers:=r,indices:=i}

def writeFour (mem : ℕ → ℝ) (a b : ℕ) (x0 x1 y0 y1 : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update (Function.update mem a x0)
    (a+1) x1) b y0) (b+1) y1

def writtenMix (s : MachineState) : MachineState :=
  {s with pc:=46,memory:=writeFour s.memory (s.indices 48502) (s.indices 48503) (s.registers 4) (s.registers 5) (s.registers 6) (s.registers 7),indices:=Function.update s.indices 48505 (s.indices 48503+1)}

def advancedMix (s : MachineState) : MachineState :=
  {s with pc:=2,indices:=Function.update s.indices 48500 (s.indices 48500+1)}

def mixFirst (c : ℕ → ℝ) (x y : ℂ) : ℂ :=
  (⟨c 60,c 61⟩ : ℂ)*x+(⟨c 62,c 63⟩ : ℂ)*y

def mixSecond (c : ℕ → ℝ) (x y : ℂ) : ℂ :=
  (⟨c 64,c 65⟩ : ℂ)*x+(⟨c 66,c 67⟩ : ℂ)*y

end NLARootComplexPairMix
end
