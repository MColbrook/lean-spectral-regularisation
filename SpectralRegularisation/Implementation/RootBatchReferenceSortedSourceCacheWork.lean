module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualRowSquareWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecisionMachine NLARootRecurrentSelector NLARootReferenceContinuation
  NLARootBatch.ReferencePrecision

/-- Transport the real squared W norms through the exact table writer and
sorter. Their pointer remains the published index 114003. -/
theorem sorted_actual_squares {p : Parameters} {A base : CMatrix p.n} {k u t : ℕ}
    {b ready selected f : MachineState} (obs : RoundObservation p A base k b ready selected)
    (scan : execute secondSelector u {b with pc:=0}=some selected) (done : Halted secondSelector selected)
    (ex : execute tableAndSort t {selected with pc:=0}=some f)
    (front : f.indices 31=selected.indices 31+6*p.n)
    (memory : ∀ x, x<selected.indices 31 → f.memory x=selected.memory x) :
    f.indices 114003+2*p.n≤selected.indices 31 ∧
    ∀ i : Fin p.n, f.memory (f.indices 114003+2*i.val)=(rowLength (physicalW p.n b) i)^2 := by
  have sq:=selected_row_squares obs.dimension p.order obs.live obs.left_inverse scan done
  have keep : programKeepsIndex tableAndSort 114003 := by unfold programKeepsIndex;decide
  have ptr := execute_keeps_index tableAndSort 114003 t {selected with pc:=0} f keep ex
  change f.indices 114003=selected.indices 114003 at ptr
  rw [ptr]
  refine ⟨sq.1,?_⟩
  intro i
  exact (memory _ (by have := sq.1;have := i.isLt;omega)).trans (sq.2 i)

theorem sorted_column_space {p : Parameters} {A base : CMatrix p.n} {k t : ℕ}
    {b ready selected f : MachineState} (obs : RoundObservation p A base k b ready selected)
    (ex : execute tableAndSort t {selected with pc:=0}=some f)
    (front : f.indices 31=selected.indices 31+6*p.n)
    (memory : ∀ x, x<selected.indices 31 → f.memory x=selected.memory x) :
    f.indices 120002+2*p.n*p.n+2*p.n≤f.indices 31 ∧ f.indices 120003+2*p.n*p.n≤f.indices 31 := by
  have h:=sorted_source_frame ex front memory
  have px : f.indices 120002=b.indices 120002:=(h.ports _ (by decide)).trans (obs.frame.ports _ (by decide))
  have pw : f.indices 120003=b.indices 120003:=(h.ports _ (by decide)).trans (obs.frame.ports _ (by decide))
  have x:=obs.live.right
  have w:=obs.live.inverse
  have g:=obs.frame.grows
  rw [px,pw,front]
  omega

end NLARootBatch.ReferenceTransport
end
