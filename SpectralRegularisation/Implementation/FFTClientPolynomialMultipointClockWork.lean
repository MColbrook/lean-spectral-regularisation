module

/- Attributed extraction of unchanged explicit integer clocks from the pinned multipoint body and loop. This module proves no execution fact. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointPrefixWork

@[expose] public section

namespace NLAFFTClientPolynomialMultipointBody
open NLAFFTClientPolynomialMultipointLayout
def bodyClock (k K a : ℕ) : ℕ :=
  3*width K (a+1)+2^a*(NLAFFTClientPolynomialRemainderPairTree.pairClock k (width K (a+1))+13)+47

end NLAFFTClientPolynomialMultipointBody

namespace NLAFFTClientPolynomialMultipointLoop
open NLAFFTClientPolynomialMultipointBody
def loopClock (k K : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 1
  | a,r+1 => bodyClock k K a+2+loopClock k K (a+1) r

end NLAFFTClientPolynomialMultipointLoop
