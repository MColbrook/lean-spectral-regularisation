module

/- Quasilinear bound for the actual monic reciprocal integer clock.
   The underlying root clock is the checked quotient-FFT wrapper. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalExecutionWork
public import SpectralRegularisation.Implementation.FFTClientScalarLogBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchedMonicReciprocalRuntime
open NLAFFTClientScalarLogBounds

def clockConstant : ℕ := 16*NLAQuotientProductWrapperRuntime.clockConstant+1000

theorem clockConstant_positive : 0 < clockConstant := by unfold clockConstant; omega

theorem monic_clock_bound (K n : ℕ) :
    NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n ≤
      clockConstant*(n+2)*(logSize (n+2))^4 := by
  let S := n+2
  let P := 2^Nat.clog 2 (n+1)
  let J := logSize S
  let C := NLAQuotientProductWrapperRuntime.clockConstant
  let V := S*J^3
  have hS : 0<S := by dsimp only [S]; omega
  have hP : P ≤ 2*(n+1) := by
    have h := NLAFixedArityToom.paddedCount_lt_radix_mul 2 (n+1) (by decide)
    simpa only [NLAFixedArityToom.paddedCount,NLAFixedArityToom.paddingLevel,
      Nat.max_eq_right (by omega : 1≤n+1)] using h.le
  have hroot := product_relative K P S hS (by dsimp only [S]; omega)
  have hlog : Nat.clog 2 (n+1) ≤ J := by
    have h := clog_relative (n+1) S (by dsimp only [S]; omega)
    omega
  have hJ : 1≤J := (by decide : 1≤8).trans (logSize_ge S)
  have hpow : 1≤J^3 := by simpa only [one_pow] using Nat.pow_le_pow_left hJ 3
  have hSV : S≤V := by dsimp only [V]; nlinarith only [hpow]
  have hV : 1≤V := by omega
  have hPS : P≤2*S := by dsimp only [S]; omega
  have hnS : n+1≤S := by dsimp only [S]; omega
  have hpredS : n-1≤S := by dsimp only [S]; omega
  have hrootV : NLAQuotientProductClientBackend.rootClock K P ≤ 8*C*V := by
    simpa only [V,J,C,Nat.mul_assoc] using hroot
  have hinside : 2*NLAQuotientProductClientBackend.rootClock K P+48*P+102 ≤ (16*C+198)*V := by
    nlinarith only [hrootV,hPS,hSV,hV]
  have htail : 38*P+125+11*(n+1)+19*(n-1)+62 ≤ 400*V := by
    nlinarith only [hPS,hnS,hpredS,hSV,hV]
  have htimes := Nat.mul_le_mul hlog hinside
  have htailJ : 400*V ≤ J*(400*V) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (400*V) hJ
  have hlinear : 3*Nat.clog 2 (n+1) ≤ 3*J*V := by nlinarith only [hlog,hV]
  have hmax : max (n+1) (n-1)=n+1 := Nat.max_eq_left (by omega)
  have heq : NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n =
      Nat.clog 2 (n+1)*(2*NLAQuotientProductClientBackend.rootClock K P+48*P+102)+
        (38*P+125+11*(n+1)+19*(n-1)+62)+3*Nat.clog 2 (n+1) := by
    simp only [NLAFFTClientBatchedMonicReciprocalExecution.monicClock,
      NLAFFTClientBatchedModularReciprocalMachine.clock,
      NLAFFTClientBatchedModularReciprocalMachine.capacity,
      NLATruncatedReciprocalMachine.workCapacity,hmax]
    dsimp only [P]
    ring
  rw [heq]
  change _ ≤ (16*C+1000)*S*J^4
  calc
    _ ≤ J*((16*C+198)*V)+J*(400*V)+3*J*V := by omega
    _ = (16*C+601)*S*J^4 := by dsimp only [V]; ring
    _ ≤ _ := by gcongr <;> omega

end NLAFFTClientBatchedMonicReciprocalRuntime
