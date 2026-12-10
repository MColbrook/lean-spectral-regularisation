module

public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseProgramWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdProductGrowthWork

@[expose] public section

/-! Analysis of the actual frozen nonbase continuation clock. Reuses the
checked Toom root-clock envelope of PolynomialHalfGcdProductGrowthWork.
The natural ceilings and real powers below are proof-side bounds, not
additional machine instructions. No execution certificate is assumed. -/
noncomputable section
namespace NLAPolynomialFullGcdNonbaseRate
open NLAPolynomialHalfGcdProductGrowth
open NLAPolynomialFullGcdNonbaseProgram

def rootScale (a : ℕ) : ℝ := productBase a * (4:ℝ)^exponent a

def rateConstant (a : ℕ) : ℝ := 6000*(rootScale a+1)

theorem rootScale_positive (a : ℕ) : 0 < rootScale a :=
  mul_pos (productBase_positive a) (Real.rpow_pos_of_pos (by norm_num) _)

theorem rateConstant_positive (a : ℕ) : 0 < rateConstant a := by
  have := rootScale_positive a
  unfold rateConstant
  positivity

theorem remainder_geometry (S P N M : ℕ) (hS : 0 < S) (hP : P ≤ 2*S)
    (hM : 1 ≤ M) (hMN : M ≤ N) (hNS : N ≤ S) :
    let L:=N-(M-1)
    let Q:=NLATruncatedReciprocalMachine.workCapacity M L
    let c:=Nat.clog 2 (S+1)+1
    L ≤ S ∧ Q ≤ 2*S ∧ P+Q ≤ 4*S ∧
      Nat.clog 2 (max M L) ≤ c ∧ Nat.clog 2 N ≤ c ∧
      Nat.clog 2 M ≤ c ∧ Nat.clog 2 ((N-1)*(M-1)+1) ≤ 2*c := by
  let L:=N-(M-1)
  have hL : L ≤ S := (Nat.sub_le _ _).trans hNS
  have hMS : M ≤ S := hMN.trans hNS
  have hMax : max 1 (max M L) ≤ S := max_le (by omega) (max_le hMS hL)
  have hQ : NLATruncatedReciprocalMachine.workCapacity M L < 2*max 1 (max M L) := by
    simpa only [NLATruncatedReciprocalMachine.workCapacity,
      NLAFixedArityToom.paddedCount,NLAFixedArityToom.paddingLevel] using
      NLAFixedArityToom.paddedCount_lt_radix_mul 2 (max M L) (by decide)
  have hQS : NLATruncatedReciprocalMachine.workCapacity M L ≤ 2*S := by omega
  have hK := Nat.clog_mono_right 2 (show max M L ≤ S+1 by omega)
  have hCN := Nat.clog_mono_right 2 (show N ≤ S+1 by omega)
  have hCM := Nat.clog_mono_right 2 (show M ≤ S+1 by omega)
  have hProd : (N-1)*(M-1)+1 ≤ (S+1)^2 := by
    have hmul:=Nat.mul_le_mul ((Nat.sub_le N 1).trans hNS) ((Nat.sub_le M 1).trans hMS)
    nlinarith
  have hPow:=Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (S+1)) 2
  have hProdPow : (N-1)*(M-1)+1 ≤ 2^(2*(Nat.clog 2 (S+1)+1)) := by
    apply hProd.trans
    apply hPow.trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ))
    omega
  have hCP:=Nat.clog_le_of_le_pow hProdPow
  dsimp only
  change L ≤ S ∧ NLATruncatedReciprocalMachine.workCapacity M L ≤ 2*S ∧
    P+NLATruncatedReciprocalMachine.workCapacity M L ≤ 4*S ∧
    Nat.clog 2 (max M L) ≤ Nat.clog 2 (S+1)+1 ∧ Nat.clog 2 N ≤ Nat.clog 2 (S+1)+1 ∧
    Nat.clog 2 M ≤ Nat.clog 2 (S+1)+1 ∧ Nat.clog 2 ((N-1)*(M-1)+1) ≤ 2*(Nat.clog 2 (S+1)+1)
  exact ⟨hL,hQS,by omega,by omega,by omega,by omega,hCP⟩

theorem nonbaseClock_natural_bound (k S P N M : ℕ) (hS : 0 < S) (hP : P ≤ 2*S)
    (hM : 1 ≤ M) (hMN : M ≤ N) (hNS : N ≤ S) :
    let L:=N-(M-1)
    let Q:=NLATruncatedReciprocalMachine.workCapacity M L
    nonbaseClock k P N M ≤ 3000*(Nat.clog 2 (S+1)+1)*
      (NLAToomRootExecution.rootClock k Q+NLAToomRootExecution.rootClock k (P+Q)+S+1) := by
  let L:=N-(M-1)
  let Q:=NLATruncatedReciprocalMachine.workCapacity M L
  let W:=P+Q
  let K:=Nat.clog 2 (max M L)
  let c:=Nat.clog 2 (S+1)+1
  let rq:=NLAToomRootExecution.rootClock k Q
  let rw:=NLAToomRootExecution.rootClock k W
  let T:=rq+rw+S+1
  obtain ⟨hL,hQ,hW,hK,hCN,hCM,hCP⟩:=remainder_geometry S P N M hS hP hM hMN hNS
  change L ≤ S at hL
  change Q ≤ 2*S at hQ
  change W ≤ 4*S at hW
  change K ≤ c at hK
  change Nat.clog 2 N ≤ c at hCN
  change Nat.clog 2 M ≤ c at hCM
  change Nat.clog 2 ((N-1)*(M-1)+1) ≤ 2*c at hCP
  have hc : 1 ≤ c := by dsimp [c];omega
  have hT : 1 ≤ T := by dsimp [T];omega
  have hFactor : 2*rq+48*Q+102 ≤ 102*T := by dsimp [T];omega
  have hMul := Nat.mul_le_mul hK hFactor
  have hMul' : K*(2*rq+48*Q+102) ≤ 102*(c*T) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hMul
  have hRest : 2*rq+113*Q+52*N+11*L+72*M+3*K+503+16+
      22*(Nat.clog 2 N+Nat.clog 2 M+Nat.clog 2 ((N-1)*(M-1)+1))+121+
      8*rw+151*W+88*(2*W-1)+76*P+665+3 ≤ 2000*T+100*c := by
    have hSub : 2*W-1 ≤ 2*W := Nat.sub_le _ _
    dsimp [T]
    omega
  have hTc : T ≤ c*T := by nlinarith
  have hcT : c ≤ c*T := by nlinarith
  dsimp only
  change K*(2*rq+48*Q+102)+2*rq+113*Q+52*N+11*L+72*M+3*K+503+16+
      22*(Nat.clog 2 N+Nat.clog 2 M+Nat.clog 2 ((N-1)*(M-1)+1))+121+
      8*rw+151*W+88*(2*W-1)+76*P+665+3 ≤ 3000*c*T
  nlinarith

theorem rootClock_at_scale (a S Q : ℕ) (ha : 0 < a) (hS : 0 < S) (hQ : Q ≤ 4*S) :
    (NLAToomRootExecution.rootClock (2^a) Q:ℝ) ≤ rootScale a*(S:ℝ)^exponent a := by
  have hMax : max 1 Q ≤ 4*S := max_le (by omega) hQ
  have hp : 0 ≤ exponent a := (by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one a)
  calc
    _ ≤ productBase a*((max 1 Q:ℕ):ℝ)^exponent a := rootClock_bound_all a Q ha
    _ ≤ productBase a*(4*(S:ℝ))^exponent a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hMax : ((max 1 Q:ℕ):ℝ) ≤ 4*(S:ℝ)) hp) (productBase_positive a).le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
      unfold rootScale
      ring

theorem nonbaseClock_with_rate (a : ℕ) (ha : 0 < a)
    (S P N M : ℕ) (hS : 0 < S) (hP : P ≤ 2*S)
    (hM : 1 ≤ M) (hMN : M ≤ N) (hNS : N ≤ S) :
    (nonbaseClock (2^a) P N M:ℝ) ≤ rateConstant a*
      ((Nat.clog 2 (S+1)+1:ℕ):ℝ)^2*(S:ℝ)^exponent a := by
  let Q:=NLATruncatedReciprocalMachine.workCapacity M (N-(M-1))
  let c:ℝ:=((Nat.clog 2 (S+1)+1:ℕ):ℝ)
  let R:ℝ:=(S:ℝ)^exponent a
  obtain ⟨hL,hQ,hW,hK,hCN,hCM,hCP⟩:=remainder_geometry S P N M hS hP hM hMN hNS
  change Q ≤ 2*S at hQ
  change P+Q ≤ 4*S at hW
  have hRootQ:=rootClock_at_scale a S Q ha hS (by omega)
  have hRootW:=rootClock_at_scale a S (P+Q) ha hS hW
  have hSR : (S:ℝ) ≤ R := Real.self_le_rpow_of_one_le (by exact_mod_cast hS) (exponent_ge_one a)
  have hOneR : 1 ≤ R := (by exact_mod_cast hS : (1:ℝ) ≤ S).trans hSR
  have hc : 1 ≤ c := by dsimp [c];norm_cast;omega
  have hT : ((NLAToomRootExecution.rootClock (2^a) Q+
      NLAToomRootExecution.rootClock (2^a) (P+Q)+S+1:ℕ):ℝ) ≤ (2*rootScale a+2)*R := by
    push_cast
    change _ ≤ (2*rootScale a+2)*(S:ℝ)^exponent a
    dsimp [R] at hSR hOneR
    nlinarith
  have hNatural:=nonbaseClock_natural_bound (2^a) S P N M hS hP hM hMN hNS
  change nonbaseClock (2^a) P N M ≤ 3000*(Nat.clog 2 (S+1)+1)*
    (NLAToomRootExecution.rootClock (2^a) Q+NLAToomRootExecution.rootClock (2^a) (P+Q)+S+1) at hNatural
  have hCast:=(Nat.cast_le (α:=ℝ)).mpr hNatural
  push_cast at hCast
  have hRate:=rateConstant_positive a
  have hC2 : c ≤ c^2 := by nlinarith only [hc]
  calc
    _ ≤ 3000*c*((NLAToomRootExecution.rootClock (2^a) Q+
      NLAToomRootExecution.rootClock (2^a) (P+Q)+S+1:ℕ):ℝ) := by simpa only [c,Nat.cast_add,Nat.cast_one] using hCast
    _ ≤ 3000*c*((2*rootScale a+2)*R) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = rateConstant a*c*R := by unfold rateConstant;ring
    _ ≤ rateConstant a*c^2*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 hRate.le) (by dsimp [R];positivity)

theorem matrixJoinClock_with_rate (a : ℕ) (ha : 0 < a) (S : ℕ) (hS : 0 < S) :
    ((8*NLAToomRootExecution.rootClock (2^a) (2*S)+228*(2*S)+88*(2*(2*S)-1)+673:ℕ):ℝ) ≤
      rateConstant a*(S:ℝ)^exponent a := by
  have hRoot:=rootClock_at_scale a S (2*S) ha hS (by omega)
  have hSR : (S:ℝ) ≤ (S:ℝ)^exponent a :=
    Real.self_le_rpow_of_one_le (by exact_mod_cast hS) (exponent_ge_one a)
  have hOneR : 1 ≤ (S:ℝ)^exponent a := (by exact_mod_cast hS : (1:ℝ) ≤ S).trans hSR
  have hSub : ((2*(2*S)-1:ℕ):ℝ) ≤ 4*(S:ℝ) := by exact_mod_cast (show 2*(2*S)-1 ≤ 4*S by omega)
  have hPositive:=rootScale_positive a
  have hR : 0 ≤ (S:ℝ)^exponent a := by positivity
  push_cast
  unfold rateConstant
  nlinarith [mul_nonneg hPositive.le hR]

end NLAPolynomialFullGcdNonbaseRate
end
