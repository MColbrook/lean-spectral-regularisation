module

public import SpectralRegularisation.Implementation.RootTerminalLoopMachineAmplitudeWork
public import SpectralRegularisation.Implementation.RootTerminalCompactRootChargeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
namespace NLARootTerminalClock
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
open NLAPolynomialClientRuntime NLAPhaseWeightLayout NLAFastWeightedPhaseRuntime

def phasePad (n A : ℕ) := padCount (2*n+1) A
def phaseCircle (n A : ℕ) := circleSize (2*n+1) A
def weightPay (n A : ℕ) : ℝ := NLAPhaseWeightRuntime.clockConstant 7*(phasePad n A:ℝ)^exponent 7
def circlePay (n A : ℕ) : ℝ :=
  NLAPhaseMultipointRuntime.clockConstant 7*((Nat.clog 2 (phaseCircle n A):ℝ)+4)^2*(phaseCircle n A:ℝ)^exponent 7
def fixedPhase (be : UniformBackend) (n : ℕ) := NLARootFirstIndividualPhase.clock be n 0 0-weightPay n 0-circlePay n 0
def phaseScale (n U : ℕ) := 401*(2*n+2+128*U)+10
def phaseCoefficient (be : UniformBackend) (n U : ℕ) : ℝ :=
  abs (fixedPhase be n)+13*(U:ℝ)+(abs (NLAPhaseWeightRuntime.clockConstant 7)+abs (NLAPhaseMultipointRuntime.clockConstant 7))*(phaseScale n U:ℝ)^4

theorem phase_sizes {n L Ab A : ℕ} (U : ℕ) (level : 1≤L) (amp : Ab≤U*L) (pad : A≤2*Ab) :
    1≤phasePad n A ∧ 1≤phaseCircle n A ∧ phasePad n A≤phaseScale n U*L ∧ phaseCircle n A+4≤phaseScale n U*L := by
  let c:=2*n+2+128*U
  have two : 2*n+2≤(2*n+2)*L:=Nat.le_mul_of_pos_right _ level
  have pu : phasePad n A≤c*L:=by
    simp only [phasePad,padCount,taylorCount]
    dsimp only [c]
    rw [Nat.add_mul,Nat.mul_assoc 128 U L]
    omega
  have nn : 1≤phasePad n A:=by simp only [phasePad,padCount,taylorCount];omega
  have c1 : 1≤phaseCircle n A:=by simp [phaseCircle,circleSize]
  have cy : phaseCircle n A+4≤401*phasePad n A+10:=by
    unfold phaseCircle circleSize NLAPhaseMultipointProgram.sampleCount NLAPhaseMultipointProgram.mesh outputCount phasePad
    omega
  have scale : phaseScale n U=401*c+10:=rfl
  rw [scale]
  refine ⟨nn,c1,?_,?_⟩
  · exact pu.trans (Nat.mul_le_mul_right L (by omega))
  · calc
      _ ≤ 401*(c*L)+10 := cy.trans (by omega)
      _ ≤ _ := by
        calc
          401*(c*L)+10 ≤ 401*(c*L)+10*L := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ level) _
          _ = (401*c+10)*L := by ring

theorem phase_clock_quartic (be : UniformBackend) {n L Ab A : ℕ} (U : ℕ) (level : 1≤L)
    (amp : Ab≤U*L) (pad : A≤2*Ab) : NLARootFirstIndividualPhase.clock be n Ab A≤phaseCoefficient be n U*(L:ℝ)^4 := by
  let G:=(phaseScale n U:ℝ)
  let Y:=G*(L:ℝ)
  obtain ⟨pn,sn,pb,sb⟩:=phase_sizes U level amp pad
  have yl : (1:ℝ)≤Y:=by dsimp only [Y,G];exact_mod_cast pn.trans pb
  have squareBound (x : ℕ) (pos : 1≤x) (bound : x≤phaseScale n U*L) : (x:ℝ)^exponent 7≤Y^2 := by
    have le : (x:ℝ)≤Y:=by dsimp only [Y,G];exact_mod_cast bound
    have one : (1:ℝ)≤x:=by exact_mod_cast pos
    have e : exponent 7≤(2:ℝ):=by norm_num [exponent]
    have h:=Real.rpow_le_rpow_of_exponent_le one e
    rw [Real.rpow_two] at h
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg x) le 2)
  have ratioNat : Nat.clog 2 (phaseCircle n A)≤phaseCircle n A:=
    Nat.clog_le_of_le_pow (NLARootInitialAdoptionPrecision.natural_le_two_power _)
  have ratio : (Nat.clog 2 (phaseCircle n A):ℝ)+4≤Y:=by dsimp only [Y,G];exact_mod_cast (Nat.add_le_add_right ratioNat 4).trans sb
  have py:=squareBound _ pn pb
  have sy:=squareBound _ sn ((Nat.le_add_right _ _).trans sb)
  have sq : Y^2≤Y^4:=pow_le_pow_right₀ yl (by decide)
  have weighted : weightPay n A≤abs (NLAPhaseWeightRuntime.clockConstant 7)*Y^4:=
    mul_le_mul (le_abs_self _) (py.trans sq) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)
  have circle : circlePay n A≤abs (NLAPhaseMultipointRuntime.clockConstant 7)*Y^4:=by
    unfold circlePay
    rw [mul_assoc,show Y^4=Y^2*Y^2 by ring]
    exact mul_le_mul (le_abs_self _) (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio 2) sy
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)) (by positivity) (abs_nonneg _)
  have eq : NLARootFirstIndividualPhase.clock be n Ab A=fixedPhase be n+13*(Ab:ℝ)+weightPay n A+circlePay n A:=by
    simp only [fixedPhase,NLARootFirstIndividualPhase.clock,NLAFastComputedPhaseRuntime.costBound,costBound,weightPay,circlePay,
      phasePad,phaseCircle,Nat.cast_zero];ring
  have lv : (1:ℝ)≤L:=by exact_mod_cast level
  have lv4 : (L:ℝ)≤(L:ℝ)^4:=by simpa only [pow_one] using pow_le_pow_right₀ lv (by decide : 1≤4)
  have costA : (Ab:ℝ)≤(U:ℝ)*(L:ℝ)^4:=(by exact_mod_cast amp : (Ab:ℝ)≤(U:ℝ)*(L:ℝ)).trans
    (mul_le_mul_of_nonneg_left lv4 (Nat.cast_nonneg U))
  have p0 : fixedPhase be n≤abs (fixedPhase be n)*(L:ℝ)^4:=(le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ lv))
  rw [eq]
  calc
    _ ≤ abs (fixedPhase be n)*(L:ℝ)^4+13*((U:ℝ)*(L:ℝ)^4)+abs (NLAPhaseWeightRuntime.clockConstant 7)*Y^4+
        abs (NLAPhaseMultipointRuntime.clockConstant 7)*Y^4 :=
      add_le_add (add_le_add (add_le_add p0 (mul_le_mul_of_nonneg_left costA (by norm_num))) weighted) circle
    _ = _ := by dsimp only [phaseCoefficient,Y,G];ring
#print axioms phase_clock_quartic
end NLARootTerminalClock
end

