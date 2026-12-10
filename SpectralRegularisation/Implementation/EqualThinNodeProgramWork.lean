module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeThinCallWork
public import SpectralRegularisation.Implementation.NodewiseCompleteRootWork

@[expose] public section

noncomputable section
namespace NLAEqualThinNodeProgram
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAThinNodeMaterializeProgram

/-- Cache the ordinary diagonal pointer before the reused allocation call.
Both setup instructions and the inter-call continuation are charged. -/
def diagonalArguments : List Assignment := [.literal 2141 0,.add 2151 2107 2141]

/-- The cached ordinary diagonal pointer is2151. Its span must precede the
output; all other runtime data/layout are the frozen thin-node interface. -/
def completionArguments : List Assignment := [
  .add 0 2100 2141,.add 20 2140 2141,.add 21 2104 2141,
  .add 22 2105 2141,.add 23 2106 2141,.add 24 2151 2141]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program diagonalArguments,program allocationArguments,
  program thinArguments,NLAUniformThinProductProgram.thinProductProgram scheme,
  program completionArguments,NLANodewiseCompleteProgram.completeProgram]

def completionProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def completionClock (q R : ℕ) (d : Data) : ℕ :=
  NLAUniformThinProductRoot.rootClock q R d.n d.w+NLANodewiseCompleteRoot.rootClock d.n+35

def completedMatrix (d : Data) (diag : ℕ) (memory : ℕ → ℝ) : Matrix (Fin d.n) (Fin d.n) ℂ :=
  fun i j => if NLANodewiseQuotient.complexWord memory (d.a+2*i.val) =
      NLANodewiseQuotient.complexWord memory (d.b+2*j.val)
    then NLANodewiseQuotient.complexWord memory (diag+2*i.val)
    else (NLARectangularCropRoot.readRect memory d.u d.n d.w*
      NLARectangularCropRoot.readRect memory d.v d.w d.n) i j /
        (NLANodewiseQuotient.complexWord memory (d.a+2*i.val)-
          NLANodewiseQuotient.complexWord memory (d.b+2*j.val))

end NLAEqualThinNodeProgram
