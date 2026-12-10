module

public import SpectralRegularisation.Implementation.RootRepeatedPriorWordsWork
public import SpectralRegularisation.Implementation.RootIndividualPackedGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLARootRecurrentPhase NLAMatrixMemoryRefinement
  NLADegreeOneStationaryCount NLARootIndividualCoordinateCall
open scoped Matrix.Norms.L2Operator

theorem packed_prior_words {n : ℕ} {ref : SimpleMatrixPencil n} {row : Fin n→ℂ} {g phase tr final : MachineState}
    (prior : PriorWords ref row g) (fr : UpdateFrame n g phase)
    (cl : Columns n {tr with pc:=0} final) (grow : phase.indices 31≤tr.indices 31)
    (mem : ∀ i, i < phase.indices 31 → tr.memory i=phase.memory i)
    (ix : ∀ (i : ℕ), 90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → (i < 127201 ∨ 127205 < i) → tr.indices i=phase.indices i) :
    PriorWords ref row (packed final) :=by
  obtain ⟨wp,_,_⟩:=preserved final n {tr with pc:=0} cl
  have en : (packed final).indices 31=tr.indices 31+2*n+2*n+4:=(packed_words final).2.2.2.2.2.2.2.2.2.2.1.trans cl.ending
  have expand : g.indices 31≤phase.indices 31:=fr.grows
  apply transport_prior_words prior (by rw [en];omega)
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      exact (packed_high _ _ (by decide) (by decide)).trans ((cl.high _ (by decide) (Or.inl (by decide))).trans
        ((ix _ (by decide) (by decide) (by decide)).trans (fr.ports _ (by decide))))
  · intro i hi
    have low:=hi.trans_le expand
    have trLow:=low.trans_le grow
    exact (wp i (by change i < tr.indices 31+2*n+2*n;omega)).trans
      ((cl.memory i (Or.inl trLow)).trans ((mem i low).trans (fr.memory i hi)))
end NLARootIndividualReference
end
