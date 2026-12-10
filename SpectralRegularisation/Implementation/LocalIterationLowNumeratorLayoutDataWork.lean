module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorDataWork

@[expose] public section

/-! Concrete shared arena for the exact padded Gram-Schmidt and physical
rank compaction. Working transposes/conjugates are copied back with
disjoint ordinary copies; no square padding or dense B is materialized.
Sizes are real-word counts; all complex blocks use two words per entry. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorLayout

def reserve (d r F : ℕ) : ℕ := F+2*(d*r)+2*(r*r)+r
def basisStar (d r F : ℕ) : ℕ := reserve d r F+4*d+2*r+16
def coefficientStar (d r F : ℕ) : ℕ := basisStar d r F+2*(d*r)
def norms (d r F : ℕ) : ℕ := coefficientStar d r F+2*(r*r)
def input (d r F : ℕ) : ℕ := norms d r F+r
def projection (d r F : ℕ) : ℕ := input d r F+2*d
def transposeBuffer (d r F : ℕ) : ℕ := projection d r F+2*r
def basisPlain (d r F : ℕ) : ℕ := transposeBuffer d r F+2*r
def sumVector (d r F : ℕ) : ℕ := basisPlain d r F+2*(d*r)
def residual (d r F : ℕ) : ℕ := sumVector d r F+2*d
def normalized (d r F : ℕ) : ℕ := residual d r F+2*d
def normalizedStar (d r F : ℕ) : ℕ := normalized d r F+2*d
def coefficientTempStar (d r F : ℕ) : ℕ := normalizedStar d r F+2*d
def squareAdjBuffer (d r F : ℕ) : ℕ := coefficientTempStar d r F+2*r
def coefficientPlain (d r F : ℕ) : ℕ := squareAdjBuffer d r F+2*r
def compactBasisStar (d r F : ℕ) : ℕ := coefficientPlain d r F+2*(r*r)
def compactCoefficients (d r F : ℕ) : ℕ := compactBasisStar d r F+2*(d*r)
def compactNorms (d r F : ℕ) : ℕ := compactCoefficients d r F+2*(r*r)
def finalAdjBuffer (d r F : ℕ) : ℕ := compactNorms d r F+r+2*d
def finalBasis (d r F : ℕ) : ℕ := finalAdjBuffer d r F+2*r
def workspaceEnd (d r F : ℕ) : ℕ := finalBasis d r F+2*(d*r)
def outputEnd (d r F q : ℕ) : ℕ := F+2*(d*q)+2*(q*r)+q

end NLALocalIterationLowNumeratorLayout
end
