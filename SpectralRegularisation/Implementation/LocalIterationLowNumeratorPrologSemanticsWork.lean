module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologDataWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologMeaningWork

@[expose] public section

/-! Exact Hermitian projection and residual meanings for the constructed
actual seven-stage result. Stored flags are required to be the actual
initial column squares; the complete factor loop must produce that fact.
No orthogonality, independence or nonzero-column premise is needed here. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologSemantics
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorPrologData NLALocalIterationLowNumeratorPrologMeaning
open NLALocalIterationLowNumeratorPrologGeometry NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction

theorem result_meaning {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final)
    (hNorm : ∀ k : Fin (original.indices 1),initial.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val)=
        columnSquare (basisArray (original.indices 0) (original.indices 1)
          (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory) k) :
    let U:=basisArray (original.indices 0) (original.indices 1)
      (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory
    let x:=sourceColumn (original.indices 0) (original.indices 1) (original.indices 15) j initial.memory
    (∀ k : Fin (original.indices 1),readComplex final.memory
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
        projectionCoefficients U x k) ∧
    (∀ i : Fin (original.indices 0),readComplex final.memory
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) i.val=
        orthogonalResidual U x i) ∧ final.registers 64=vectorSquare (orthogonalResidual U x) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=basisStar d r F
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let T:=transposeBuffer d r F
  let UB:=basisPlain d r F
  let S:=sumVector d r F
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let U:=basisArray d r B initial.memory
  let x:=sourceColumn d r (original.indices 15) j initial.memory
  change (∀ k : Fin r,readComplex final.memory P k.val=projectionCoefficients U x k) ∧
    (∀ i : Fin d,readComplex final.memory R i.val=orthogonalResidual U x i) ∧
      final.registers 64=vectorSquare (orthogonalResidual U x)
  change ∀ k : Fin r,initial.memory (N+k.val)=columnSquare U k at hNorm
  rcases h.stages with ⟨g,vD,vS,vA,vU,vV,hG,hD,hS,hA,hU,hV,hZ⟩
  have hBlocks:=prolog_blocks d r F
  change X+2*d <= P ∧ P+2*r <= T ∧ T+2*r <= UB ∧ UB+2*(r*d) <= S ∧ S+2*d <= R at hBlocks
  rcases hBlocks with ⟨hXP,hPT,hTU,hUS,hSR⟩
  have hBX : B+2*r*d <= X:=basis_before_input d r F
  have hGX : ∀ a,a < X → g.memory a=initial.memory a := fun a ha=>hG.memory a (Or.inl ha)
  have hDP : ∀ a,a < P → vD.memory a=g.memory a := fun a ha=>hD.memory a (Or.inl ha)
  have hSP : ∀ a,a < P → vS.memory a=vD.memory a := fun a ha=>hS.memory a (Or.inl ha)
  have hAT : ∀ a,a < T → vA.memory a=vS.memory a := by
    intro a ha
    exact hA.memory a (Or.inl ha) (by change a < UB ∨ UB+2*(r*d) <= a;omega)
  have hUSMem : ∀ a,a < S → vU.memory a=vA.memory a := fun a ha=>hU.memory a (Or.inl ha)
  have hVR : ∀ a,a < R → vV.memory a=vU.memory a := fun a ha=>hV.memory a (Or.inl ha)
  have hSUx : ∀ a,a < X → vS.memory a=initial.memory a := by
    intro a ha
    exact (hSP a (by omega)).trans ((hDP a (by omega)).trans (hGX a ha))
  have hUGp : ∀ a,a < P → vU.memory a=g.memory a := by
    intro a ha
    exact (hUSMem a (by omega)).trans ((hAT a (by omega)).trans ((hSP a ha).trans (hDP a ha)))
  have hFinalScaledT : ∀ a,a < T → final.memory a=vS.memory a := by
    intro a ha
    exact (congrFun hZ.memory a).trans ((hVR a (by omega)).trans ((hUSMem a (by omega)).trans (hAT a ha)))
  have hXEnd (i : Fin d) : X+2*i.val+2 <= P := by omega
  have hPEnd (k : Fin r) : P+2*k.val+2 <= T := by omega
  have hUBefore (k : Fin r) (i : Fin d) : B+2*(k.val*d+i.val)+2 <= X :=
    le_trans (NLAGeneralRectangularProductWords.left_end B r d k.val i.val k.isLt i.isLt) hBX
  have hGatherU : ∀ k : Fin r,∀ i : Fin d,readComplex g.memory B (k.val*d+i.val)=star (U i k) := by
    intro k i
    have w:=NLAGeneralRectangularProductWords.read_prefix g.memory initial.memory X B (k.val*d+i.val) hGX (hUBefore k i)
    simpa only [U,basisArray,star_star] using w
  have hGatherX : ∀ i : Fin d,readComplex g.memory X i.val=x i := hG.words
  have hDot : ∀ k : Fin r,readComplex vD.memory P k.val=vectorPairing (fun i=>U i k) x := by
    intro k
    exact (hD.words k).trans (dot_value U x B X g.memory hGatherU hGatherX k)
  have hNormD : ∀ k : Fin r,vD.memory (N+k.val)=columnSquare U k := by
    intro k
    have hNX : N+k.val < X := by dsimp [N,X,NLALocalIterationLowNumeratorLayout.input];omega
    exact (hDP _ (by omega)).trans ((hGX _ hNX).trans (hNorm k))
  have hScaled : ∀ k : Fin r,readComplex vS.memory P k.val=projectionCoefficients U x k :=
    scale_projection U x vD.memory vS.memory N P hDot hNormD hS.words
  have hPlain : ∀ i : Fin d,∀ k : Fin r,readComplex vA.memory UB (i.val*r+k.val)=U i k := by
    intro i k
    have w:=NLAGeneralRectangularProductWords.read_prefix vS.memory initial.memory X B (k.val*d+i.val) hSUx (hUBefore k i)
    have wa:=hA.words i k
    rw [w] at wa
    exact wa
  have hPAdjoint : ∀ k : Fin r,readComplex vA.memory P k.val=projectionCoefficients U x k := by
    intro k
    exact (NLAGeneralRectangularProductWords.read_prefix vA.memory vS.memory T P k.val hAT (hPEnd k)).trans (hScaled k)
  have hSummed : ∀ i : Fin d,readComplex vU.memory S i.val=matApply U (projectionCoefficients U x) i := by
    intro i
    exact (hU.words i).trans (sum_value U (projectionCoefficients U x) UB P vA.memory hPlain hPAdjoint i)
  have hXSum : ∀ i : Fin d,readComplex vU.memory X i.val=x i := by
    intro i
    exact (NLAGeneralRectangularProductWords.read_prefix vU.memory g.memory P X i.val hUGp (hXEnd i)).trans (hGatherX i)
  have hResidual : ∀ i : Fin d,readComplex vV.memory R i.val=orthogonalResidual U x i :=
    subtract_residual U x vU.memory vV.memory X S R hXSum hSummed hV.words
  refine ⟨?_,?_,?_⟩
  · intro k
    exact (NLAGeneralRectangularProductWords.read_prefix final.memory vS.memory T P k.val hFinalScaledT (hPEnd k)).trans (hScaled k)
  · intro i
    rw [hZ.memory]
    exact hResidual i
  · have hValue:=value_complex d R vV.memory
    have hVec : (fun i : Fin d=>readComplex vV.memory R i.val)=orthogonalResidual U x := funext hResidual
    rw [hVec] at hValue
    exact hZ.value.trans hValue

end NLALocalIterationLowNumeratorPrologSemantics
end
