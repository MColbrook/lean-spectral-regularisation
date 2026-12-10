module

public import SpectralRegularisation.Implementation.RootWeightedPencilFrameWork
public import SpectralRegularisation.Implementation.RootRecurrentWeightedPhaseWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilGeometryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootRecurrentPhase
open Matrix DeterministicSpectralRegularisation NLARootFirstIndividualPencil NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

theorem pencil_conjugate {n ticks : ℕ} (a f : MachineState) (nd : a.indices 0=n)
    (live : a.indices 120004+2*n≤a.indices 31) (xspan : a.indices 110012+2*n≤a.indices 31)
    (yspan : a.indices 110013+2*n≤a.indices 31) (nn : ∀ i : Fin n,‖nodes n a i‖≤2)
    (ex : execute NLARootFirstIndividualPencil.program ticks {a with pc:=0}=some f)
    (hh : Halted NLARootFirstIndividualPencil.program f) :
    f.indices 126020+2*n≤f.indices 31 ∧ ∀ j : Fin n,
      NLAPolynomialDegree.readComplex f.memory (f.indices 126020) j.val=star (NLAPolynomialDegree.readComplex a.memory (a.indices 110013) j.val) := by
  let a0:={a with pc:=0}
  obtain ⟨t,j,c,k,run,halt,_,hc,hp⟩:=actual_execution n a0 rfl nd live xspan yspan (fun i hi=>nn ⟨i,hi⟩)
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex run hh halt).2
  rw [eq]
  have hy : (returned k).indices 126020=a.indices 31:=(returned_values (initial:=a0) nd hc hp).2.2.2.2.1
  have stop : (returned k).indices 31=liveEnd n (a.indices 31):=(returned_values (initial:=a0) nd hc hp).2.2.2.2.2.2.2.2.2
  constructor
  · change (returned k).indices 126020+2*n≤(returned k).indices 31
    rw [hy,stop]
    exact (NLAFFTClientReferenceCauchyPencilPairLayout.base_ge n 0 (arena n (a.indices 31))).trans
      (NLAFFTClientReferenceCauchyPencilPairLayout.scratch_ge_base n (coefficientBase n (a.indices 31)))
  · intro j
    exact returned_conjugate_words (initial:=a0) nd hc hp j
end NLARootRecurrentPhase
end
