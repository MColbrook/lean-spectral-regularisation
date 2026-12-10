module

public import SpectralRegularisation.Implementation.StructuredInverseDFSExecutionWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSClock
open DeterministicSpectralRegularisation NLAStructuredInverseDFSFirstPrefix
  NLAStructuredInverseDFSLeaf NLAStructuredInverseDFSSecondDescent NLAStructuredInverseDFSSecondParent

/-- The sum of every nonrecursive executed phase of one internal node,
including both relative-metadata returns and every branch/setup instruction. -/
def bodyClock (q R n w base : ℕ) : ℕ :=
  firstPrefixClock n w+3*n+35+
  (11*NLANaturalStackFrames.decodeWork [n+n,1,n]+133)+
  secondDescentClock q R (n+n) n w base+
  (11*NLANaturalStackFrames.decodeWork [n+n,2,n]+133)+
  secondParentClock q R (n+n) n w base

theorem bodyClock_base_eq (q R n w base : ℕ) : bodyClock q R n w base=bodyClock q R n w 0 := by
  rfl

/-- Actual charged recurrence; it terminates dense leaves when order ≤2w. -/
def treeClock (q R : ℕ) : ℕ → ℕ → ℕ
  | 0,w => 2+leafClock q R 1
  | level+1,w => if 2*w<2^(level+1) then
      2+2*treeClock q R level w+bodyClock q R (2^level) w 0
    else 2+leafClock q R (2^(level+1))

end NLAStructuredInverseDFSClock

