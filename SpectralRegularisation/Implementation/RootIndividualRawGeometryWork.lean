module

public import SpectralRegularisation.Implementation.RootIndividualRawReferenceWork
public import SpectralRegularisation.Implementation.RootIndividualRootLayoutWork
public import SpectralRegularisation.Implementation.RootAdoptionGeometryBridgeWork

@[expose] public section

/-! Translate the actual raw-column complex words to the implicit root
kernel's geometry. The sources are not required to be normalized or real. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootOldPoleOneColumn
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAIndividualMatrixVector NLAMatrixMemoryRefinement
  NLARootIndividualCoordinateCall NLALocalIterationImplicitReference NLANaturalIndexCode
open scoped BigOperators Matrix.Norms.L2Operator

theorem geometry_of_raw {n : ℕ} (s : MachineState) (hn : s.indices 0=n) (hw : s.indices 1=1)
    (ord : 2≤n) (lambdaBase kb yb xb Xb Wb : ℕ)
    (ii : s.indices 15=lambdaBase ∧ s.indices 16=kb ∧ s.indices 17=yb ∧ s.indices 18=xb ∧
      s.indices 19=Xb ∧ s.indices 20=Wb)
    (sp : lambdaBase+2*n≤s.indices 31 ∧ kb+2≤s.indices 31 ∧ yb+2*n≤s.indices 31 ∧ xb+2*n≤s.indices 31 ∧
      Xb+2*(n*n)≤s.indices 31 ∧ Wb+2*(n*n)≤s.indices 31)
    (B X W : CMatrix n) (l u v : Fin n→ℂ) (t : ℂ)
    (rx : readMatrix s.memory Xb n=X) (rw0 : readMatrix s.memory Wb n=W)
    (rl : readVector n s.memory lambdaBase=l)
    (cy : readVector n s.memory yb=vecMul v X) (cx : readVector n s.memory xb=W.mulVec u)
    (co : NLAPolynomialDegree.readComplex s.memory kb 0=t)
    (xw : X*W=1) (wx : W*X=1) (old : B=X*diagonal l*W)
    (norm : ‖B+t • rowOuter u v‖≤2) (nodes : ∀ i,‖l i‖≤2) :
    Geometry s ∧ HEq (currentMatrix s) (B+t • rowOuter u v) := by
  subst n
  rcases ii with ⟨el,ek,ey,ex,eX,eW⟩
  rcases sp with ⟨sl,sk,sy,sx,sX,sW⟩
  have eqX : rightBasis s=X:=by
    change NLALocalIterationStoredReference.squareWords _ (s.indices 19) _=_
    rw [eX,NLARootOldPoleRootGeometry.square_words ]
    exact rx
  have eqW : leftBasis s=W:=by
    change NLALocalIterationStoredReference.squareWords _ (s.indices 20) _=_
    rw [eW,NLARootOldPoleRootGeometry.square_words ]
    exact rw0
  have eqB : currentMatrix s=B+t • rowOuter u v:=by
    unfold currentMatrix
    rw [eqX,eqW]
    change X*representedMatrix (s.indices 0) (s.indices 1) (s.indices 15) (s.indices 16) (s.indices 17) (s.indices 18) s.memory*W=_
    rw [hw,el,ek,ey,ex,raw_represented _ _ _ _ _ _ t co,rl,cx,cy]
    exact raw_similarity _ _ _ _ _ _ xw old t
  refine ⟨⟨ord,?_,?_,?_,?_,?_,?_,by rw [eqW,eqX];exact wx,by rw [eqB];exact norm,?_⟩,heq_of_eq eqB⟩
  · change s.indices 15+2*s.indices 0 ≤ s.indices 31;rwa [el]
  · change s.indices 16+2*s.indices 1*s.indices 1 ≤ s.indices 31;simpa only [ek,hw,mul_one] using sk
  · change s.indices 17+2*s.indices 1*s.indices 0 ≤ s.indices 31;simpa only [ey,hw,mul_one] using sy
  · change s.indices 18+2*s.indices 0*s.indices 1 ≤ s.indices 31;simpa only [ex,hw,mul_one] using sx
  · change s.indices 19+2*s.indices 0*s.indices 0 ≤ s.indices 31;simpa only [eX,Nat.mul_assoc] using sX
  · change s.indices 20+2*s.indices 0*s.indices 0 ≤ s.indices 31;simpa only [eW,Nat.mul_assoc] using sW
  · intro i
    change ‖readVector (s.indices 0) s.memory (s.indices 15) i‖≤2
    rw [el,rl];exact nodes i

end NLARootIndividualReference
end
