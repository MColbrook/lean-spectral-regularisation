module

public import SpectralRegularisation.Implementation.RootRepeatedDirectionProxyWork
public import SpectralRegularisation.Implementation.RootOutputLiteralInputCopy

@[expose] public section

/-! The retained (X,W,lambda) and actual adjusted coordinates remain mutually
consistent at the later direction return. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentDirection
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootReferenceContinuation
  NLARootRecurrentSelector NLAIndividualAllocatedDirections NLAIndividualAllocatedDirectionsExecution
  NLAIndividualMatrixVector NLARootLiteralFirstSelection

theorem retained_views {n k : ℕ} {f g : MachineState} (nd : f.indices 0=n)
    (live : StoredSpans n f.indices) (res : Result (input f) g k) :
    g.indices 0=n ∧ g.indices 120004+2*n≤g.indices 31 ∧
    g.indices 110012+2*n≤g.indices 31 ∧ g.indices 110013+2*n≤g.indices 31 ∧
    nodes n g=physicalValues n f ∧
    (readVector n g.memory (g.indices 110012)=(physicalW n f).mulVec (readVector n g.memory (g.indices 110014))) ∧
    (readVector n g.memory (g.indices 110013)=Matrix.vecMul (readVector n g.memory (g.indices 110015)) (physicalX n f)) := by
  obtain ⟨px,pw,_,dim,fr,mem⟩:=ports f
  have n0:=dim.trans nd
  have left:=res.output_spans 110012 (by decide)
  have right:=res.output_spans 110013 (by decide)
  rw [n0,fr] at left right
  have ptr: g.indices 120004=f.indices 120004:=res.persistent.high _ (by decide) (Or.inr (by decide))
  have grow:f.indices 31≤g.indices 31:=by omega
  have nodeSpan:=live.nodes
  refine ⟨res.dimension.trans n0,by rw [ptr];exact nodeSpan.trans grow,left.2,right.2,?_,?_⟩
  · funext i
    change NLAPolynomialDegree.readComplex g.memory (g.indices 120004) i.val=NLAPolynomialDegree.readComplex f.memory (f.indices 120004) i.val
    rw [ptr]
    apply NLAFFTClientStoredCandidatePrefix.complex_prefix (f.indices 31) _ n f g ?_ nodeSpan i.val i.isLt
    intro j hj
    exact (res.persistent.memory j (Or.inl (fr ▸ hj))).trans (congrFun mem j)
  · rw [←n0]
    have X : inputX (input f)=physicalX ((input f).indices 0) f :=by
      unfold inputX physicalX
      rw [mem,px,NLARootInstalledArrayViews.matrix_words]
    have W : inputY (input f)=physicalW ((input f).indices 0) f :=by
      unfold inputY physicalW
      rw [mem,pw,NLARootInstalledArrayViews.matrix_words]
    simpa only [X,W] using res.physical_coordinates
end NLARootRecurrentDirection
end
