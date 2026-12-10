module

public import SpectralRegularisation.Implementation.RootWeightedPencilFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootRecurrentPhase
open Matrix DeterministicSpectralRegularisation NLARootFirstIndividualPencil NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

theorem pencil_conjugate_vector {n ticks : ℕ} (a f : MachineState) (nd : a.indices 0=n)
    (live : a.indices 120004+2*n≤a.indices 31) (xspan : a.indices 110012+2*n≤a.indices 31)
    (yspan : a.indices 110013+2*n≤a.indices 31) (nn : ∀ i : Fin n,‖nodes n a i‖≤2)
    (ex : execute NLARootFirstIndividualPencil.program ticks {a with pc:=0}=some f)
    (hh : Halted NLARootFirstIndividualPencil.program f) :
    f.indices 126020+2*n≤f.indices 31 ∧
      NLAIndividualMatrixVector.readVector n f.memory (f.indices 126020)=(fun i=>star (NLAIndividualMatrixVector.readVector n a.memory (a.indices 110013) i)) :=by
  let a0:={a with pc:=0}
  obtain ⟨t,j,c,k,run,halt,_,hc,hp⟩:=actual_execution n a0 rfl nd live xspan yspan (fun i hi=>nn ⟨i,hi⟩)
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex run hh halt).2
  rw [eq]
  obtain ⟨_,_,_,_,hy,_,_,_,_,hFront⟩:=returned_values (initial:=a0) nd hc hp
  constructor
  · change (returned k).indices 126020+2*n≤(returned k).indices 31
    rw [hy,hFront]
    exact (NLAFFTClientReferenceCauchyPencilPairLayout.base_ge n 0 (arena n (a.indices 31))).trans
      (NLAFFTClientReferenceCauchyPencilPairLayout.scratch_ge_base n (coefficientBase n (a.indices 31)))
  · funext i
    exact returned_conjugate_words (initial:=a0) nd hc hp i
end NLARootRecurrentPhase
end
