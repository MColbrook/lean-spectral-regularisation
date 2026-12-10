module

public import SpectralRegularisation.Implementation.RootRepeatedIndividualMassWork
public import SpectralRegularisation.Implementation.RootRepeatedDirectionProxyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentDirection
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLAIndividualAllocatedDirectionsExecution
  NLAIndividualAllocatedDirections NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLARootRecurrentSelector

/-- This is the fitted-direction certificate for the *actual* integer weights
of the second physical scan and the basis on which those scores were read. -/
theorem fitted_certificate {n k : ℕ} {r b f g : MachineState}
    (nd : f.indices 0=n) (frame : Frame b f) (spans : NLARootReferenceContinuation.StoredSpans n b.indices)
    (res : Result (input f) g k)
    (weights : ∀ i : Fin ((input f).indices 0),inputWeights (input f) i=(NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    NLAIndividualAllocatedDirectionsMath.Certificate n (physicalX n b) (physicalW n b)
      (fun i : Fin n=>(NLAIndividualReferenceSelector.weight r i.val:ℝ))
      (readVector n g.memory (g.indices 110010)) (readVector n g.memory (g.indices 110011))
      (readVector n g.memory (g.indices 110014)) (readVector n g.memory (g.indices 110015)) k := by
  obtain ⟨px,pw,_,dim,_,mem⟩:=ports f
  have n0:=dim.trans nd
  have vals:=read_after_selector frame spans
  rw [←vals.2.2.1,←vals.2.2.2.1,←n0]
  have X : inputX (input f)=physicalX ((input f).indices 0) f :=by
    unfold inputX physicalX
    rw [mem,px,NLARootInstalledArrayViews.matrix_words]
  have W : inputY (input f)=physicalW ((input f).indices 0) f :=by
    unfold inputY physicalW
    rw [mem,pw,NLARootInstalledArrayViews.matrix_words]
  have wt : inputWeights (input f)=(fun i=>(NLAIndividualReferenceSelector.weight r i.val:ℝ)):=funext weights
  simpa only [X,W,wt] using res.physical_certificate
end NLARootRecurrentDirection
end
