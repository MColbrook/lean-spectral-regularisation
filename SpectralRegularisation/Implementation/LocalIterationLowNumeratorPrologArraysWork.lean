module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorArenaWordsWork

@[expose] public section

/-! The projection pass preserves U/H/flags and computes the exact
Hermitian coefficients/residual for the original source column. All
input meanings are produced by the reviewed GS invariant and source span. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologArrays
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorPrologGeometry NLALocalIterationLowNumeratorArenaWords
open NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction
open NLALocalIterationLowNumeratorPrologMeaning

theorem arrays {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorPrologData.Result original j q initial final)
    (hj : j < original.indices 1)
    (hNorm : ∀ k : Fin (original.indices 1),flags original initial k=columnSquare (basis original initial) k)
    (hPrefix : ∀ a,a < original.indices 31 → initial.memory a=original.memory a)
    (hSource : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    basis original final=basis original initial ∧ coefficients original final=coefficients original initial ∧
    flags original final=flags original initial ∧
    (∀ k : Fin (original.indices 1),readComplex final.memory
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
        projectionCoefficients (basis original initial) (fun i=>sourceMatrix original i ⟨j,hj⟩) k) ∧
    (∀ i : Fin (original.indices 0),readComplex final.memory
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) i.val=
        orthogonalResidual (basis original initial) (fun i=>sourceMatrix original i ⟨j,hj⟩) i) ∧
    final.registers 64=vectorSquare (orthogonalResidual (basis original initial) (fun i=>sourceMatrix original i ⟨j,hj⟩)) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=basisStar d r F
  let H:=coefficientStar d r F
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let J : Fin r:=⟨j,hj⟩
  have hX : ∀ a,a < X → final.memory a=initial.memory a:=fun a ha=>h.memory a (Or.inl ha)
  have hBX : B+2*r*d <= X:=basis_before_input d r F
  have hHX : H+2*r*r <= X:=by
    dsimp [X,NLALocalIterationLowNumeratorLayout.input,NLALocalIterationLowNumeratorLayout.norms,H]
    ring_nf
    omega
  have hXMeaning : sourceColumn d r (original.indices 15) j initial.memory=(fun i=>sourceMatrix original i J) := by
    funext i
    exact source_words_of_prefix original initial hPrefix hSource i J
  have hMeaning:=NLALocalIterationLowNumeratorPrologSemantics.result_meaning h hNorm
  change (∀ k : Fin r,readComplex final.memory (NLALocalIterationLowNumeratorLayout.projection d r F) k.val=
    projectionCoefficients (basis original initial) (sourceColumn d r (original.indices 15) j initial.memory) k) ∧
    (∀ i : Fin d,readComplex final.memory (NLALocalIterationLowNumeratorLayout.residual d r F) i.val=
      orthogonalResidual (basis original initial) (sourceColumn d r (original.indices 15) j initial.memory) i) ∧
    final.registers 64=vectorSquare (orthogonalResidual (basis original initial) (sourceColumn d r (original.indices 15) j initial.memory)) at hMeaning
  rw [hXMeaning] at hMeaning
  refine ⟨?_,?_,?_,hMeaning⟩
  · funext i k
    have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end B r d k.val i.val k.isLt i.isLt) hBX
    exact congrArg star (NLAGeneralRectangularProductWords.read_prefix final.memory initial.memory X B (k.val*d+i.val) hX hEnd)
  · funext k l
    have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end H r r l.val k.val l.isLt k.isLt) hHX
    exact congrArg star (NLAGeneralRectangularProductWords.read_prefix final.memory initial.memory X H (l.val*r+k.val) hX hEnd)
  · funext k
    have hk : k.val < r:=k.isLt
    exact hX (N+k.val) (by dsimp [N,X,NLALocalIterationLowNumeratorLayout.input];omega)

end NLALocalIterationLowNumeratorPrologArrays
end
