module

public import SpectralRegularisation.Implementation.RootBatchLogRootRouteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues
open scoped Matrix.Norms.L2Operator
theorem growing_root_geometry {n h lam K L R xp wp top:ℕ} (b:MachineState) (abi:RootInputs n h lam K L R xp wp top b)
    (hn:2≤n) (X W B:CMatrix n) (mu:Fin n→ℂ) (M:CMatrix n)
    (live:lam+2*n≤top ∧ K+2*h*h≤top ∧ L+2*h*n≤top ∧ R+2*n*h≤top ∧ xp+2*n*n≤top ∧ wp+2*n*n≤top)
    (xw:NLALocalIterationStoredReference.squareWords n xp b.memory=X)
    (ww:NLALocalIterationStoredReference.squareWords n wp b.memory=W)
    (mx:representedMatrix n h lam K L R b.memory=M) (mat:B=X*M*W) (inv:W*X=1) (bn:‖B‖≤2)
    (nodes:lambdaVector n lam b.memory=mu) (mn:∀ i,‖mu i‖≤2):
    NLALocalIterationImplicitReference.Geometry b:=by
  have ne:=abi.size;subst n
  have x:NLALocalIterationImplicitReference.rightBasis b=X:=by
    change NLALocalIterationStoredReference.squareWords (b.indices 0) (b.indices 19) b.memory=X;rw [abi.x,xw]
  have w:NLALocalIterationImplicitReference.leftBasis b=W:=by
    change NLALocalIterationStoredReference.squareWords (b.indices 0) (b.indices 20) b.memory=W;rw [abi.w,ww]
  have m:NLALocalIterationImplicitReference.coordinateMatrix b=M:=by
    change representedMatrix (b.indices 0) (b.indices 1) (b.indices 15) (b.indices 16) (b.indices 17) (b.indices 18) b.memory=M
    rw [abi.width,abi.nodes,abi.core,abi.left,abi.right,mx]
  refine ⟨hn,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change b.indices 15+2*b.indices 0≤b.indices 31;rw [abi.nodes,abi.front];exact live.1
  · change b.indices 16+2*b.indices 1*b.indices 1≤b.indices 31;rw [abi.core,abi.width,abi.front];exact live.2.1
  · change b.indices 17+2*b.indices 1*b.indices 0≤b.indices 31;rw [abi.left,abi.width,abi.front];exact live.2.2.1
  · change b.indices 18+2*b.indices 0*b.indices 1≤b.indices 31;rw [abi.right,abi.width,abi.front];exact live.2.2.2.1
  · change b.indices 19+2*b.indices 0*b.indices 0≤b.indices 31;rw [abi.x,abi.front];exact live.2.2.2.2.1
  · change b.indices 20+2*b.indices 0*b.indices 0≤b.indices 31;rw [abi.w,abi.front];exact live.2.2.2.2.2
  · rw [w,x];exact inv
  · unfold NLALocalIterationImplicitReference.currentMatrix;rw [x,m,w];exact mat ▸ bn
  · intro i;rw [abi.nodes];exact (congrArg norm (congrFun nodes i)).trans_le (mn i)
end NLARootBatch.Log.Pack
end
