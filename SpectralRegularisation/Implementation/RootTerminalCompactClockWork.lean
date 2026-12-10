module

public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork
public import SpectralRegularisation.Implementation.RootTerminalRootLogBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open DeterministicSpectralRegularisation NLARootIndividualReference
open scoped BigOperators

def rootScale (n F : ℕ) := n+128*n*n*((512*n)^8+1)+F+2*(n+1)+(10+67*2)*(n+1)+4

theorem root_input_linear {n L front : ℕ} (F : ℕ) (level : 1≤L) (limit : front≤F*L^8) :
    (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
      (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))))^12≤
        (2*33^12)*rootScale n F*L^8 := by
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
  have pos : 1 ≤ input:=by dsimp only [input];omega
  change (Nat.clog 2 input+1)^12≤_
  have step:=clog12_linear input
  rw [max_eq_right pos] at step
  calc
    _ ≤ (2*33^12)*input := step
    _ ≤ (2*33^12)*(rootScale n F*a) := Nat.mul_le_mul_left _ cap
    _ = _ := (Nat.mul_assoc _ _ _).symm
#print axioms root_input_linear
end NLARootTerminalClock
end

