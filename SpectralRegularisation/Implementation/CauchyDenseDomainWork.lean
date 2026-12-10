module

public import SpectralRegularisation.Implementation.CauchyDenseLayoutWork

@[expose] public section

namespace NLACauchyDenseDomain
open NLACauchyDenseLayout

structure SourcesBefore (n w r a b U V B output base : ℕ) : Prop where
 a_end : a+2*n  ≤  base
 b_end : b+2*n  ≤  base
 U_end : U+2*n*w  ≤  base
 V_end : V+2*w*n  ≤  base
 B_end : B+2*n*r  ≤  base
 output_end : output+2*n*r  ≤  base

theorem left_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 a+2*n ≤ leftPolynomial n w r base ∧ uTranspose n w r base+w*(2*n) ≤ leftPolynomial n w r base ∧ leftPolynomial n w r base+w*(2*n) ≤ stageArena n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem right_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 b+2*n ≤ rightPolynomial n w r base ∧ V+w*(2*n) ≤ rightPolynomial n w r base ∧ rightPolynomial n w r base+w*(2*n) ≤ stageArena n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem rhs_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 b+2*n ≤ rhsPolynomial n w r base ∧ bTranspose n w r base+r*(2*n) ≤ rhsPolynomial n w r base ∧ rhsPolynomial n w r base+r*(2*n) ≤ stageArena n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem Q_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 b+2*n ≤ nodePolynomial n w r base ∧ nodePolynomial n w r base+2*(n+1) ≤ stageArena n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 constructor <;> nlinarith

theorem remainder_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 nodePolynomial n w r base+2*(n+1) ≤ stageArena n w r base ∧ leftPolynomial n w r base+2*(w*n) ≤ stageArena n w r base ∧ rightPolynomial n w r base+2*(w*n) ≤ stageArena n w r base ∧ rhsPolynomial n w r base+2*(r*n) ≤ stageArena n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem denominator_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 nodePolynomial n w r base+2*(n+1) ≤ denominatorValues n w r base ∧ a+2*n ≤ denominatorValues n w r base ∧ denominatorValues n w r base+2*n ≤ stageArena n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem quotient_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 remainderValues n w r base+r*(2*n) ≤ quotientValues n w r base ∧ denominatorValues n w r base+2*n ≤ quotientValues n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 constructor <;> nlinarith

theorem final_transpose_domain (n w r a b U V B output base : ℕ)
 (h : SourcesBefore n w r a b U V B output base) :
 output+2*r*n ≤ quotientValues n w r base := by
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 nlinarith

theorem evaluation_domain (n w r a b U V B output base S : ℕ)
 (h : SourcesBefore n w r a b U V B output base) (hS : S ≤ 2*n) :
 remainderCoefficients n w r base+r*(2*S) ≤ remainderValues n w r base ∧
 a+2*n ≤ remainderValues n w r base ∧ remainderValues n w r base+r*(2*n) ≤ stageArena n w r base := by
 have hc:=remainder_capacity n r S hS
 rcases h with ⟨ha,hb,hU,hV,hB,hout⟩
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues,remainderCoefficients,
  nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose,gap]
 refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem copy_down_separated (n w r base S source : ℕ) (hS : S ≤ 2*n)
 (hSource : stageArena n w r base ≤ source) :
 remainderCoefficients n w r base+2*r*S ≤ source := by
 have hc:=remainder_capacity n r S hS
 dsimp [stageArena,quotientValues,denominatorValues,remainderValues] at hSource
 omega

end NLACauchyDenseDomain
