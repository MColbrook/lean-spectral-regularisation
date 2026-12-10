module

public import SpectralRegularisation.Implementation.RootTerminalCompactClockWork

@[expose] public section
/-! Export the intermediate polynomial bound from the checked root_input_linear
proof before applying quantitative estimates to the ceiling logarithm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open DeterministicSpectralRegularisation NLARootIndividualReference
theorem raw_input_polynomial {n L front : ℕ} (F : ℕ) (level : 1≤L) (limit : front≤F*L^8) :
    n+2*NLALocalIterationRootPrecisionProgram.requestedBits n L+
      NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))+3≤rootScale n F*L^8 := by
  let a:=L^8
  have one : 1≤a:=one_le_pow₀ level
  have size : (256*n*(L+1))^8≤(512*n)^8*a:=by
    rw [←Nat.mul_pow];apply Nat.pow_le_pow_left
    calc
      256*n*(L+1) ≤ 256*n*(2*L) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have bits : 2*NLALocalIterationRootPrecisionProgram.requestedBits n L≤(128*n*n*((512*n)^8+1))*a:=by
    unfold NLALocalIterationRootPrecisionProgram.requestedBits NLALocalIterationRootPrecisionProgram.exponent
    calc
      _ = (128*n*n)*((256*n*(L+1))^8+1) := by ring
      _ ≤ (128*n*n)*((512*n)^8*a+a) := Nat.mul_le_mul_left _ (Nat.add_le_add size one)
      _ = _ := by ring
  let addend:=n+2*(n+1)+(10+67*2)*(n+1)+3
  have rest : addend≤addend*a:=Nat.le_mul_of_pos_right _ one
  let input:=n+2*NLALocalIterationRootPrecisionProgram.requestedBits n L+
    NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))+3
  have cap : input≤rootScale n F*a:=by
    calc
      _ = 2*NLALocalIterationRootPrecisionProgram.requestedBits n L+front+addend := by simp only [input,addend,NLARootCirclePreparationProgram.workspaceEnd];ring
      _ ≤ (128*n*n*((512*n)^8+1))*a+F*a+addend*a := Nat.add_le_add (Nat.add_le_add bits limit) rest
      _ ≤ _ := by dsimp only [rootScale,addend];ring_nf;omega
  exact cap
#print axioms raw_input_polynomial
end NLARootTerminalClock
end
