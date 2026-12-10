module

/- Attributed logarithmic adaptation of BatchedGeneralQRemainderRuntimeWork.lean; original
SHA256 c6a5c76b8e8cfbde7ca202d270ff7a3df9138d7efb9a48a8cb3229215ca1f2e4. Uses the checked
quotient-FFT clocks at fixed32, a literal linear degree and retained logarithms. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPrefixWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPaddingWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderProductsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientRuntimeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedRemainderScalarClockWork

@[expose] public section

/-! One shared fixed scheme pays for the old whole quotient and all three
actual one-side suffix clocks. RHS width is arbitrary; no square padding
in that width is hidden in this bound. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderRuntime
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderPrefix NLAFFTClientBatchedGeneralQRemainderPadding
open NLAFFTClientBatchedGeneralQRemainderProducts NLAFFTClientBatchedGeneralQLiftRuntime

def modelClock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedGeneralQQuotientRuntime.modelClock K q R L+paddingClock L+
    productsClock K q R L (quotientBase L)+68

theorem linear_extra_bound (L : Layout) (hn : 0<L.n) :
    paddingClock L+18*(L.rhs*count L)+110 ≤ 1024*((L.width+L.rhs+1)*L.n) := by
  have hS : count L ≤ 2*L.n:=Nat.sub_le _ _
  have hT : quotientCount L ≤ 2*L.n:=Nat.sub_le _ _
  have hM : modulusCount L ≤ 2*L.n := by
    have h:=Nat.min_le_left (L.n+1) (count L)
    change min (L.n+1) (count L) ≤ 2*L.n
    omega
  have h1 : 8*count L+12*L.n+41 ≤ 69*L.n:=by omega
  have h2 : 8*count L+12*modulusCount L+41 ≤ 81*L.n:=by omega
  have h3 : 8*count L+12*quotientCount L+41 ≤ 81*L.n:=by omega
  have hh1:=Nat.mul_le_mul_left L.rhs h1
  have hh3:=Nat.mul_le_mul_left L.rhs h3
  have hh4:=Nat.mul_le_mul_left (18*L.rhs) hS
  have hp : 0 ≤ L.width*L.n:=Nat.zero_le _
  dsimp only [paddingClock]
  nlinarith only [hh1,h2,hh3,hh4,hn,hp]

theorem exists_uniform_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,
      2 ≤ q ∧ q*q ≤ R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧
      ∀ L : Layout,0<L.n → L.width ≤ 16*L.n →
        (modelClock 32 q R L:ℝ) ≤ C*sourceEnvelope (liftLayout L) := by
  obtain ⟨q,R,scheme,Cq,hq,hRank,hGap,hCq,hQuotient⟩:=NLAFFTClientBatchedGeneralQQuotientRuntime.exists_uniform_clock
  obtain ⟨Cs,hCs,hScalar⟩:=NLAFFTClientBatchedRemainderScalarClock.fixed_three_clocks q R hq hRank hGap 1024
  refine ⟨q,R,scheme,Cq+Cs,hq,hRank,hGap,by positivity,?_⟩
  intro L hn hw
  let B:=quotientBase L
  have hThree:=hScalar L.n L.width L.rhs (commonLayout L B) (firstLayout L B) (secondLayout L B)
    hn hw rfl rfl rfl (by dsimp only [commonLayout,count];omega)
      rfl rfl rfl (by dsimp only [firstLayout];omega)
        rfl rfl rfl (by dsimp only [secondLayout];omega)
  have hThree' : ((NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (commonLayout L B)+
      NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (firstLayout L B)+
      NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (secondLayout L B)+
      1024*((L.width+L.rhs+1)*L.n):ℕ):ℝ) ≤ Cs*sourceEnvelope (liftLayout L):=hThree
  have hNat : modelClock 32 q R L ≤ NLAFFTClientBatchedGeneralQQuotientRuntime.modelClock 32 q R L+
      (NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (commonLayout L B)+
        NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (firstLayout L B)+
        NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (secondLayout L B)+
          1024*((L.width+L.rhs+1)*L.n)) := by
    have h:=linear_extra_bound L hn
    dsimp only [modelClock,productsClock,B]
    omega
  calc
    (modelClock 32 q R L:ℝ) ≤
        ((NLAFFTClientBatchedGeneralQQuotientRuntime.modelClock 32 q R L+
          (NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (commonLayout L B)+
            NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (firstLayout L B)+
            NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (secondLayout L B)+
              1024*((L.width+L.rhs+1)*L.n)):ℕ):ℝ) := by exact_mod_cast hNat
    _ = (NLAFFTClientBatchedGeneralQQuotientRuntime.modelClock 32 q R L:ℝ)+
        ((NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (commonLayout L B)+
          NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (firstLayout L B)+
          NLAFFTClientBatchedScalarColumnProductExecution.clock 32 q R (secondLayout L B)+
            1024*((L.width+L.rhs+1)*L.n):ℕ):ℝ) := by rw [Nat.cast_add]
    _ ≤ Cq*sourceEnvelope (liftLayout L)+Cs*sourceEnvelope (liftLayout L) :=
      add_le_add (hQuotient L hn hw) hThree'
    _ = (Cq+Cs)*sourceEnvelope (liftLayout L) := by ring

end NLAFFTClientBatchedGeneralQRemainderRuntime
