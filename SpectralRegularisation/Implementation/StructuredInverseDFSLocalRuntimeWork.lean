module

public import SpectralRegularisation.Implementation.StructuredInverseDFSClockWork
public import SpectralRegularisation.Implementation.StructuredInverseSchurRuntimeWork
public import SpectralRegularisation.Implementation.StructuredInverseAfterChildRuntimeWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSLocalRuntime
open NLAStructuredInverseDFSClock NLAStructuredInverseDFSLayout
  NLAStructuredInverseDFSFirstPrefix NLAStructuredInverseDFSSecondDescent
  NLAStructuredInverseDFSSecondParent

theorem bodyClock_overhead (q R n w base : ℕ) :
    bodyClock q R n w base=
      NLAStructuredInverseSchurProgram.schurClock q R (firstData (n+n) n w base)+
      NLAStructuredInverseAfterChildProgram.afterChildClock q R (afterData (n+n) n w base)+
      (96*n*n+72*n*w+183*n+52*w+686)+
      11*NLANaturalStackFrames.decodeWork [n+n,1,n]+11*NLANaturalStackFrames.decodeWork [n+n,2,n] := by
  dsimp only [bodyClock,firstPrefixClock,NLAStructuredInverseDFSPreparationModel.preparationClock,
    NLAStructuredInverseDFSChildCopyProgram.copyClock,secondDescentClock,
    NLAStructuredInverseDFSFirstParent.firstParentClock,NLAStructuredInverseDFSResultCopy.copyClock,
    NLAStructuredInverseDFSSchurCall.schurCallClock,secondParentClock,
    NLAStructuredInverseDFSAfterReady.afterReadyClock]
  ring

theorem bodyClock_quadratic_overhead (q R n w base : ℕ) (hn : 1 ≤ n) (hw : w ≤ n) :
    bodyClock q R n w base ≤
      NLAStructuredInverseSchurProgram.schurClock q R (firstData (n+n) n w base)+
      NLAStructuredInverseAfterChildProgram.afterChildClock q R (afterData (n+n) n w base)+2000*n*n := by
  rw [bodyClock_overhead]
  have hd1 := NLAStructuredInverseDFSReturnProgram.frame_decode_bound (n+n) n 1 (by omega) (by decide)
  have hd2 := NLAStructuredInverseDFSReturnProgram.frame_decode_bound (n+n) n 2 (by omega) (by decide)
  have hnn : n ≤ n*n := by nlinarith
  have hnw : n*w ≤ n*n := Nat.mul_le_mul_left n hw
  nlinarith

end NLAStructuredInverseDFSLocalRuntime

