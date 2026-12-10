module

public import SpectralRegularisation.Implementation.BalancedRecoveryClockLeavesWork
public import SpectralRegularisation.Implementation.BalancedRecoveryLaurentExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryExpReverseProgramWork
public import SpectralRegularisation.Implementation.BalancedRecoveryQuotientProgramWork
public import SpectralRegularisation.Implementation.RootCirclePreparationExecutionWork

@[expose] public section

/-! Arithmetic absorption of the exact stage clocks, including actual dyadic
depth, inverse, compact remainder, exp and both affine preparations. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClockStages
open NLABalancedRecoveryClockGeometry NLABalancedRecoveryClockLeaves

def unit (m : ℕ) : ℝ := baseConstant*mass m
def linear (m b : ℕ) : ℝ := unit m*(logSize m b:ℝ)
def square (m b : ℕ) : ℝ := unit m*(logSize m b:ℝ)^2
def cubic (m b : ℕ) : ℝ := unit m*(logSize m b:ℝ)^3

theorem unit_bounds (m b : ℕ) (hm : 2 ≤ m) :
    1 ≤ unit m ∧ (m:ℝ) ≤ unit m ∧ 1 ≤ (logSize m b:ℝ) := by
  obtain ⟨hL,hR,hmR⟩:=size_bounds m b (by omega)
  have hB:=base_bounds.1
  have hRU : mass m ≤ unit m := by unfold unit;nlinarith
  exact ⟨by linarith,by linarith,hL⟩

theorem scale_bounds (m b : ℕ) (hm : 2 ≤ m) :
    unit m ≤ linear m b ∧ (logSize m b:ℝ) ≤ linear m b ∧
    linear m b ≤ square m b ∧ square m b ≤ cubic m b ∧ 1 ≤ cubic m b := by
  obtain ⟨hU,hmU,hL⟩:=unit_bounds m b hm
  have hUS : unit m ≤ linear m b := by unfold linear;nlinarith
  have hLS : (logSize m b:ℝ) ≤ linear m b := by unfold linear;nlinarith
  have h12 : linear m b ≤ square m b := by
    unfold linear square
    have h:=mul_le_mul_of_nonneg_left (show (logSize m b:ℝ) ≤ (logSize m b:ℝ)^2 by nlinarith) (show 0 ≤ unit m by linarith)
    exact h
  have h23 : square m b ≤ cubic m b := by
    unfold square cubic
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [sq_nonneg ((logSize m b:ℝ)-1)]
  exact ⟨hUS,hLS,h12,h23,by linarith⟩

theorem division_arithmetic (m b P K N D A : ℕ) (hm : 2 ≤ m)
    (hPpos : 0<P) (hP : P ≤ 10*m) (hK : K ≤ 6*logSize m b)
    (hN : N ≤ 5*m) (hD : D ≤ 5*m) (hA : A ≤ 5*m) :
    ((K*(2*NLAToomRootExecution.rootClock 4 P+48*P+102)+
      2*NLAToomRootExecution.rootClock 4 P+95*P+52*N+11*D+23*A+3*K+1000*m+1000:ℕ):ℝ) ≤
      10000*linear m b := by
  obtain ⟨hU,hmU,hL⟩:=unit_bounds m b hm
  obtain ⟨hUL,hLL,hLS,hSC,h1C⟩:=scale_bounds m b hm
  have hT0:=toom_bound m P hPpos hP
  have hT : (NLAToomRootExecution.rootClock 4 P:ℝ) ≤ 100*unit m := by
    simpa only [unit,mul_assoc] using hT0
  have hp : (P:ℝ) ≤ 10*unit m := by
    have h : (P:ℝ) ≤ 10*(m:ℝ) := by exact_mod_cast hP
    nlinarith
  have hn : (N:ℝ) ≤ 5*unit m := by
    have h : (N:ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast hN
    nlinarith
  have hd : (D:ℝ) ≤ 5*unit m := by
    have h : (D:ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast hD
    nlinarith
  have ha : (A:ℝ) ≤ 5*unit m := by
    have h : (A:ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast hA
    nlinarith
  have hk : (K:ℝ) ≤ 6*(logSize m b:ℝ) := by exact_mod_cast hK
  have hInner : 2*(NLAToomRootExecution.rootClock 4 P:ℝ)+48*(P:ℝ)+102 ≤ 782*unit m := by linarith
  have hProd : (K:ℝ)*(2*(NLAToomRootExecution.rootClock 4 P:ℝ)+48*(P:ℝ)+102) ≤ 4692*linear m b := by
    calc
      _ ≤ (6*(logSize m b:ℝ))*(782*unit m) := by gcongr
      _=4692*linear m b := by unfold linear;ring
  push_cast
  linarith

theorem capacity_bound (m A D : ℕ) (hm : 2 ≤ m) (hA : A ≤ 5*m) (hD : D ≤ 5*m) :
    0<NLATruncatedReciprocalMachine.workCapacity A D ∧
      NLATruncatedReciprocalMachine.workCapacity A D ≤ 10*m := by
  obtain ⟨hpos,hbound⟩:=ceil_capacity_bound (max A D)
  have hmax : max 1 (max A D) ≤ 5*m := by omega
  unfold NLATruncatedReciprocalMachine.workCapacity
  exact ⟨hpos,by omega⟩

theorem loop_log_bound (m b A D : ℕ) (hA : A ≤ 5*m) (hD : D ≤ 5*m) :
    Nat.clog 2 (max A D) ≤ 6*logSize m b := by
  have h:=clog_scaled_bound m b (max A D) (by unfold inputSize;omega)
  unfold logSize;omega

theorem crop_bound (m b : ℕ) (hm : 2 ≤ m) :
    (NLABalancedRecoveryInverseCropProgram.rootClock 4 m (4*m+2):ℝ) ≤ 10000*linear m b := by
  let P:=NLABalancedRecoveryInverseCropProgram.capacity m (4*m+2)
  let K:=Nat.clog 2 (max (m+1) (4*m+2-m))
  have hp:=capacity_bound m (m+1) (4*m+2-m) hm (by omega) (by omega)
  have hk:=loop_log_bound m b (m+1) (4*m+2-m) (by omega) (by omega)
  have h:=division_arithmetic m b P K (4*m+2) (4*m+2-m) (m+1) hm hp.1 hp.2 hk (by omega) (by omega) (by omega)
  have hn : NLABalancedRecoveryInverseCropProgram.rootClock 4 m (4*m+2) ≤
      K*(2*NLAToomRootExecution.rootClock 4 P+48*P+102)+
      2*NLAToomRootExecution.rootClock 4 P+95*P+52*(4*m+2)+11*(4*m+2-m)+23*(m+1)+3*K+1000*m+1000 := by
    dsimp only [NLABalancedRecoveryInverseCropProgram.rootClock,P,K];omega
  exact (Nat.cast_le.mpr hn).trans h

theorem quotient_bound (m b k : ℕ) (hm : 2 ≤ m) (hk : k ≤ m) :
    (NLABalancedRecoveryQuotientProgram.rootClock 4 m k:ℝ) ≤ 10000*linear m b := by
  let P:=NLABalancedRecoveryQuotientProgram.capacity m k
  let K:=Nat.clog 2 (max (k+1) ((m+1)-k))
  have hp:=capacity_bound m (k+1) ((m+1)-k) hm (by omega) (by omega)
  have hlog:=loop_log_bound m b (k+1) ((m+1)-k) (by omega) (by omega)
  have h:=division_arithmetic m b P K (m+1) ((m+1)-k) (k+1) hm hp.1 hp.2 hlog (by omega) (by omega) (by omega)
  have hn : NLABalancedRecoveryQuotientProgram.rootClock 4 m k ≤
      K*(2*NLAToomRootExecution.rootClock 4 P+48*P+102)+
      2*NLAToomRootExecution.rootClock 4 P+95*P+52*(m+1)+11*((m+1)-k)+23*(k+1)+3*K+1000*m+1000 := by
    dsimp only [NLABalancedRecoveryQuotientProgram.rootClock,P,K];omega
  exact (Nat.cast_le.mpr hn).trans h

theorem preparation_bound (m b n : ℕ) (hm : 2 ≤ m) (hn : n ≤ m) :
    (NLARootCirclePreparationExecution.preparationClock 4 n:ℝ) ≤ 1000*linear m b := by
  obtain ⟨hU,hmU,hL⟩:=unit_bounds m b hm
  obtain ⟨hUL,hLL,hLS,hSC,h1C⟩:=scale_bounds m b hm
  have hT0:=toom_bound m (n+1) (by omega) (by omega)
  have hT : (NLAToomRootExecution.rootClock 4 (n+1):ℝ) ≤ 100*unit m := by
    simpa only [unit,mul_assoc] using hT0
  have hl:=log_bound m b (n+1) (by unfold inputSize;omega)
  have hn' : ((n+1:ℕ):ℝ) ≤ 2*unit m := by
    have h : n+1 ≤ 2*m := by omega
    have h' : ((n+1:ℕ):ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast h
    linarith
  unfold NLARootCirclePreparationExecution.preparationClock NLATaylorTranslationExecution.clock
  push_cast at hn' ⊢
  linarith

theorem exp_reverse_bound (m b k : ℕ) (hm : 2 ≤ m) (hk : k ≤ m) :
    (NLABalancedRecoveryExpReverseProgram.rootClock 4 k:ℝ) ≤ 1000*square m b := by
  obtain ⟨hU,hmU,hL⟩:=unit_bounds m b hm
  obtain ⟨hUL,hLL,hLS,hSC,h1C⟩:=scale_bounds m b hm
  have hE:=exp_bound m b k hm hk
  have h' : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hk
  unfold NLABalancedRecoveryExpReverseProgram.rootClock
  have hE' : (NLAPolynomialExpExecution.expClock 4 (k+1) (k+1):ℝ) ≤ 576*square m b := by
    simpa only [square,unit,mul_assoc,mul_comm,mul_left_comm] using hE
  push_cast
  linarith

theorem denominator_bound (m b : ℕ) (hm : 2 ≤ m) :
    (NLABalancedRecoveryInverseExecution.denominatorBudget 4 m b:ℝ) ≤ 1000*square m b := by
  obtain ⟨hU,hmU,hL⟩:=unit_bounds m b hm
  obtain ⟨hUL,hLL,hLS,hSC,h1C⟩:=scale_bounds m b hm
  have hp0:=product_bound m b hm
  have hp : (NLABrentKungModularProductProgram.productClock 4 m:ℝ) ≤ 6*linear m b := by
    simpa only [linear,unit,mul_assoc,mul_comm,mul_left_comm] using hp0
  have hd:=recoveryDepth_le_logSize m b
  have hd' : (NLABalancedRecoveryInverseExecution.recoveryDepth b m:ℝ) ≤ 42*(logSize m b:ℝ) := by exact_mod_cast hd
  have hl1:=log_bound m b (m+1) (by unfold inputSize;omega)
  have hl2:=log_bound m b (2*m) (by unfold inputSize;omega)
  have hstep : (NLABrentKungModularProductProgram.productClock 4 m:ℝ)+10 ≤ 16*linear m b := by linarith
  have hProd : (NLABalancedRecoveryInverseExecution.recoveryDepth b m:ℝ)*
      ((NLABrentKungModularProductProgram.productClock 4 m:ℝ)+10) ≤ 672*square m b := by
    calc
      _ ≤ (42*(logSize m b:ℝ))*(16*linear m b) := by gcongr
      _=672*square m b := by unfold linear square;ring
  unfold NLABalancedRecoveryInverseExecution.denominatorBudget NLADyadicRecoveryPowerProgram.rootClock
  push_cast
  linarith

theorem inverse_bound (m b : ℕ) (hm : 2 ≤ m) :
    NLABalancedRecoveryInverseExecution.inverseBudget 4 2 m b ≤ 6500*cubic m b := by
  have hD:=denominator_bound m b hm
  have hG:=gcd_term_bound m b hm
  have hG' : NLAPolynomialFullGcdOuterRate.monicClockConstant 2*
      ((Nat.clog 2 (4*m+3):ℝ)+1)^3*((4*m+2:ℕ):ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent 2 ≤ 5400*cubic m b := by
    simpa only [cubic,unit,mul_assoc,mul_comm,mul_left_comm] using hG
  obtain ⟨_,_,_,hSC,h1C⟩:=scale_bounds m b hm
  unfold NLABalancedRecoveryInverseExecution.inverseBudget
  linarith

theorem laurent_bound (m b : ℕ) (hm : 2 ≤ m) :
    NLABalancedRecoveryLaurentExecution.laurentBudget 4 2 m b ≤ 20000*cubic m b := by
  have hI:=inverse_bound m b hm
  have hC:=crop_bound m b hm
  have hR:=row_bound m b hm
  have hR' : (NLABrentKungRawLaurentRowProgram.rawRowClock 4 m:ℝ) ≤ 24*linear m b := by
    simpa only [linear,unit,mul_assoc,mul_comm,mul_left_comm] using hR
  obtain ⟨_,_,hLS,hSC,h1C⟩:=scale_bounds m b hm
  unfold NLABalancedRecoveryLaurentExecution.laurentBudget NLABalancedRecoveryCompactInverseExecution.compactBudget
  linarith

end NLABalancedRecoveryClockStages
end
