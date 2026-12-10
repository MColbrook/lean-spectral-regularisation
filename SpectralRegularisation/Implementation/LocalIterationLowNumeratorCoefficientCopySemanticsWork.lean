module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorRowWordsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSDataWork

@[expose] public section

/-! Actual coefficient copyback changes exactly one column of the logical
H matrix. It preserves the current basis, real norm flags and coefficient
vector, using genuine rectangular addresses and the late temporary. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCoefficientCopySemantics
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorPrologMeaning NLALocalIterationLowNumeratorUpdateGeometry

theorem arrays {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorCopyBackCalls.Result original j q (original.indices 1)
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientTempStar (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1)) initial final)
    (hj : j < original.indices 1) :
    coefficients original final=Matrix.updateCol (coefficients original initial) ⟨j,hj⟩
      (fun k=>readComplex initial.memory
        (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val) ∧
    basis original final=basis original initial ∧ flags original final=flags original initial ∧
    (∀ k : Fin (original.indices 1),readComplex final.memory
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
        readComplex initial.memory
          (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=basisStar d r F
  let H:=coefficientStar d r F
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let T:=coefficientTempStar d r F
  let E:=H+2*(j*r)
  let J : Fin r:=⟨j,hj⟩
  have hBH : B+2*r*d <= H := by dsimp [H,coefficientStar,B];ring_nf <;> omega
  have hHN : H+2*r*r <= N := by dsimp [N,NLALocalIterationLowNumeratorLayout.norms,H];ring_nf <;> omega
  have hNP : N+r <= P:=projection_norm_gap d r F
  have hPT : P+2*r <= T:=(coefficient_copy_gaps d r F j hj).1
  have hRowN : E+2*r <= N:=by
    have hr:=NLALocalIterationLowAdjointGeometry.row_end r r H j hj
    change E+2*r <= H+2*(r*r) at hr
    nlinarith only [hr,hHN]
  have hHUpdate : coefficients original final=Matrix.updateCol (coefficients original initial) J (fun k=>readComplex initial.memory P k.val) := by
    exact NLALocalIterationLowNumeratorRowWords.array_update H P T J initial.memory final.memory h.words h.memory
      (by change H+2*r*r <= T;omega)
  refine ⟨hHUpdate,?_,?_,?_⟩
  · funext i k
    have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end B r d k.val i.val k.isLt i.isLt) hBH
    have hWord : readComplex final.memory B (k.val*d+i.val)=readComplex initial.memory B (k.val*d+i.val) := by
      apply Complex.ext
      · exact h.memory _ (by change B+2*(k.val*d+i.val) < T ∨ T+2*r <= B+2*(k.val*d+i.val);left;omega)
          (by change B+2*(k.val*d+i.val) < E ∨ E+2*r <= B+2*(k.val*d+i.val);left;omega)
      · exact h.memory _ (by change B+2*(k.val*d+i.val)+1 < T ∨ T+2*r <= B+2*(k.val*d+i.val)+1;left;omega)
          (by change B+2*(k.val*d+i.val)+1 < E ∨ E+2*r <= B+2*(k.val*d+i.val)+1;left;omega)
    exact congrArg star hWord
  · funext k
    have hk : k.val < r:=k.isLt
    exact h.memory (N+k.val) (by change N+k.val < T ∨ T+2*r <= N+k.val;left;omega)
      (by change N+k.val < E ∨ E+2*r <= N+k.val;right;omega)
  · intro k
    have hk : k.val < r:=k.isLt
    apply Complex.ext
    · exact h.memory _ (by change P+2*k.val < T ∨ T+2*r <= P+2*k.val;left;omega)
        (by change P+2*k.val < E ∨ E+2*r <= P+2*k.val;right;omega)
    · exact h.memory _ (by change P+2*k.val+1 < T ∨ T+2*r <= P+2*k.val+1;left;omega)
        (by change P+2*k.val+1 < E ∨ E+2*r <= P+2*k.val+1;right;omega)

end NLALocalIterationLowNumeratorCoefficientCopySemantics
end
