module

public import SpectralRegularisation.Implementation.StructuredInverseDFSFirstChildValueWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSSecondCallWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSSecondParentWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSAssemblyFrames
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSPreparedNode
  NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients

theorem Gathered.interval_transfer (n w base : ℕ) (original before after : ℕ → ℝ)
    (h : Gathered n w base original before)
    (hm : ∀ x, base ≤ x → x < firstBase (n+n) n w base → after x=before x) :
    Gathered n w base original after := by
  have hRead (addr rows cols : ℕ) (hlo : base ≤ addr)
      (hhi : addr+2*rows*cols ≤ firstBase (n+n) n w base) :
      readRect after addr rows cols=readRect before addr rows cols :=
    readRect_interval_frame before after base addr rows cols (firstBase (n+n) n w base) hlo hhi hm
  constructor
  all_goals apply Eq.trans (hRead _ _ _ ?_ ?_)
  all_goals first
    | exact h.principal_eq
    | exact h.upper_eq
    | exact h.lower_eq
    | exact h.lowerRight_eq
    | exact h.leftV_eq
    | exact h.rightV_eq
    | (dsimp only [firstBase,rightV,leftV,lowerRight,lower,upper,principal,inputEnd,inputNodes,inputV,inputU];nlinarith)

theorem RawFrame.blocks (d : NLAStructuredInverseSchurProgram.Data) (before after : ℕ → ℝ)
    (h : RawFrame d before after) :
    readRect after d.b d.n d.n=readRect before d.b d.n d.n ∧
    readRect after d.c d.n d.n=readRect before d.c d.n d.n ∧
    readRect after d.lowerRight d.n d.n=readRect before d.lowerRight d.n d.n := by
  refine ⟨?_,?_,?_⟩
  all_goals apply readRect_interval_frame before after _ _ _ _ _ le_rfl le_rfl
  all_goals first
    | exact h (d.b,2*d.n*d.n) (by simp [rawSpans])
    | exact h (d.c,2*d.n*d.n) (by simp [rawSpans])
    | exact h (d.lowerRight,2*d.n*d.n) (by simp [rawSpans])

theorem inputEnd_le_child (N n w base : ℕ) :
    inputEnd N w base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
  dsimp only [NLAStructuredInverseDFSLayout.childBase,secondInverse,firstBase,rightV,leftV,
    lowerRight,lower,upper,principal,inputEnd,inputNodes,inputV,inputU,
    NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
    NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
    NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
    NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
    NLAStructuredInverseSchurProgram.leftFactor,NLAStructuredInverseSchurProgram.thinWords,
    NLAStructuredInverseSchurProgram.squareWords,firstData]
  omega

theorem secondInverse_le_child (N n w base : ℕ) :
    secondInverse N n w base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
  dsimp only [NLAStructuredInverseDFSLayout.childBase];omega

end NLAStructuredInverseDFSAssemblyFrames

