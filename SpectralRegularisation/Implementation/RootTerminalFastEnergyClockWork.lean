module

public import SpectralRegularisation.Implementation.RootTerminalFixedEnergyWindowWork
public import SpectralRegularisation.Implementation.RootTerminalFastNormSearchWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm
open NLARootLocalStagePotential NLARootIndividualReference

theorem nat_below_binary (n : ℕ) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0<(2:ℕ)^n:=by positivity
    rw [Nat.pow_succ]
    omega

theorem calibration_depth_bound (n L : ℕ) (level : 1≤L) :
    Nat.clog 2 ((256*n*L)^8*(32*n)+1+1)+1≤100*(n+1)*L := by
  let a:=8+n+L
  let e:=8*a+5+n
  have prod : 256*n*L≤2^a := by
    calc
      _ ≤ (2^8*2^n)*2^L := Nat.mul_le_mul (Nat.mul_le_mul_left 256 (nat_below_binary n)) (nat_below_binary L)
      _ = _ := by simp [a,Nat.pow_add]
  have small : 32*n≤2^(5+n) := by
    simpa [Nat.pow_add] using Nat.mul_le_mul_left 32 (nat_below_binary n)
  have cap : (256*n*L)^8*(32*n) ≤ 2^e := by
    calc
      _ ≤ (2^a)^8*2^(5+n) := Nat.mul_le_mul (Nat.pow_le_pow_left prod 8) small
      _ = _ := by simp only [e,←pow_mul,←pow_add];congr 1;omega
  have ep : 1≤e:=by dsimp [e,a];omega
  have atLeastTwo : 2≤2^e := by simpa using Nat.pow_le_pow_right (by decide : 0<2) ep
  have cover : (256*n*L)^8*(32*n)+1+1≤2^(e+1) := by rw [Nat.pow_succ 2 e];omega
  have clog : Nat.clog 2 ((256*n*L)^8*(32*n)+1+1) ≤ e+1 :=
    Nat.clog_le_of_le_pow cover
  have boundn : n≤n*L:=Nat.le_mul_of_pos_right _ level
  dsimp only [e,a] at clog
  nlinarith only [clog,level,boundn]

theorem energy_clock_quadratic (n L : ℕ) (level : 1≤L) :
    12*(Nat.clog 2 ((256*n*L)^8*(32*n)+1+1)+1)^2≤120000*(n+1)^2*L^2 := by
  have bound:=Nat.pow_le_pow_left (calibration_depth_bound n L level) 2
  calc
    _ ≤ 12*(100*(n+1)*L)^2:=Nat.mul_le_mul_left 12 bound
    _ = _ := by ring

#print axioms energy_clock_quadratic
end NLARootTerminalFastNorm
end
