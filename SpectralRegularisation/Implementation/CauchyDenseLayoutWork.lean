module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

namespace NLACauchyDenseLayout

def gap (n w r : ℕ) : ℕ := 2*(n+w+r+1)
def uTranspose (n w r base : ℕ) : ℕ := base+gap n w r
def bTranspose (n w r base : ℕ) : ℕ := uTranspose n w r base+2*n*w
def leftPolynomial (n w r base : ℕ) : ℕ := bTranspose n w r base+2*n*r
def rightPolynomial (n w r base : ℕ) : ℕ := leftPolynomial n w r base+2*w*n
def rhsPolynomial (n w r base : ℕ) : ℕ := rightPolynomial n w r base+2*w*n
def nodePolynomial (n w r base : ℕ) : ℕ := rhsPolynomial n w r base+2*r*n
def remainderCoefficients (n w r base : ℕ) : ℕ := nodePolynomial n w r base+2*(n+1)
def remainderValues (n w r base : ℕ) : ℕ := remainderCoefficients n w r base+4*r*n
def denominatorValues (n w r base : ℕ) : ℕ := remainderValues n w r base+2*r*n
def quotientValues (n w r base : ℕ) : ℕ := denominatorValues n w r base+2*n
def stageArena (n w r base : ℕ) : ℕ := quotientValues n w r base+2*r*n

theorem ordered (n w r base : ℕ) :
 base≤uTranspose n w r base ∧ uTranspose n w r base≤bTranspose n w r base ∧
 bTranspose n w r base≤leftPolynomial n w r base ∧
 leftPolynomial n w r base≤rightPolynomial n w r base ∧
 rightPolynomial n w r base≤rhsPolynomial n w r base ∧
 rhsPolynomial n w r base≤nodePolynomial n w r base ∧
 nodePolynomial n w r base≤remainderCoefficients n w r base ∧
 remainderCoefficients n w r base≤remainderValues n w r base ∧
 remainderValues n w r base≤denominatorValues n w r base ∧
 denominatorValues n w r base≤quotientValues n w r base ∧
 quotientValues n w r base≤stageArena n w r base := by
 simp only [uTranspose,bTranspose,leftPolynomial,rightPolynomial,rhsPolynomial,
   nodePolynomial,remainderCoefficients,remainderValues,denominatorValues,
   quotientValues,stageArena]
 omega

theorem u_transpose_separated (n w r base source : ℕ)
 (h : source+2*n*w≤base) : source+2*w*(n+1)≤uTranspose n w r base := by
 dsimp [uTranspose,gap]
 nlinarith

theorem b_transpose_separated (n w r base source : ℕ)
 (h : source+2*n*r≤base) : source+2*r*(n+1)≤bTranspose n w r base := by
 dsimp [bTranspose,uTranspose,gap]
 nlinarith

theorem persistent_end (n w r base : ℕ) :
 uTranspose n w r base+2*n*w≤stageArena n w r base ∧
 bTranspose n w r base+2*n*r≤stageArena n w r base ∧
 leftPolynomial n w r base+2*w*n≤stageArena n w r base ∧
 rightPolynomial n w r base+2*w*n≤stageArena n w r base ∧
 rhsPolynomial n w r base+2*r*n≤stageArena n w r base ∧
 nodePolynomial n w r base+2*(n+1)≤stageArena n w r base ∧
 remainderCoefficients n w r base+4*r*n≤stageArena n w r base ∧
 remainderValues n w r base+2*r*n≤stageArena n w r base ∧
 denominatorValues n w r base+2*n≤stageArena n w r base ∧
 quotientValues n w r base+2*r*n≤stageArena n w r base := by
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,
   remainderCoefficients,nodePolynomial,rhsPolynomial,rightPolynomial,
   leftPolynomial,bTranspose,uTranspose]
 omega

theorem remainder_capacity (n r S : ℕ) (h : S≤2*n) : 2*r*S≤4*r*n := by
 nlinarith

theorem output_before_quotients (n w r base output : ℕ)
 (h : output+2*n*r≤base) : output+2*n*r≤quotientValues n w r base := by
 dsimp [quotientValues,denominatorValues,remainderValues,remainderCoefficients,
   nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose]
 omega

end NLACauchyDenseLayout
