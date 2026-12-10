module

public import SpectralRegularisation.Implementation.RootBatchCachedConjugationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def leftRecordArgs : List Assignment := [.literal 132604 0,.literal 132600 2,.mul 132601 143010 143000,
  .mul 132602 132600 132601,.add 133031 130858 132602,.add 133032 133031 132604,.add 133030 143000 132604]
def conjugateLeftRecord :=sequenceProgram (program leftRecordArgs) conjugateCached

/-- The input is the original selected left adjugate row. In place, replace
its selected compact copy by the adjoint column used by left reconstruction.
The original cofactor array and the right compact copy are protected whenever
they lie outside this selected row. -/
theorem conjugate_selected_left_row (a : MachineState) (pc : a.pc=0)
    (span : compactRowBase a true+2*a.indices 143000≤a.indices 31) :
    ∃ t f,execute conjugateLeftRecord t a=some f ∧ Halted conjugateLeftRecord f ∧ t≤49*a.indices 143000+47 ∧
      (∀ k<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (compactRowBase a true) k=
        star (NLAPolynomialDegree.readComplex a.memory (compactRowBase a true) k)) ∧
      (∀ x,x<a.indices 31 → (x<compactRowBase a true ∨ compactRowBase a true+2*a.indices 143000≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31 ∧ f.indices 143010=a.indices 143010 ∧ f.indices 143000=a.indices 143000 ∧
      f.indices 130858=a.indices 130858 := by
  obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct leftRecordArgs a pc
  let c:={run leftRecordArgs a with pc:=0}
  have ports : c.indices 133031=compactRowBase a true ∧ c.indices 133032=compactRowBase a true ∧ c.indices 133030=a.indices 143000 ∧
      c.indices 31=a.indices 31 ∧ c.indices 143010=a.indices 143010 ∧ c.indices 143000=a.indices 143000 ∧ c.indices 130858=a.indices 130858:=by
    simp [c,leftRecordArgs,run,applyAssignment,destination,value,compactRowBase,selectedPanel]
  obtain ⟨S,D,L,F,ord,r,panel⟩:=ports
  obtain ⟨t,g,ex,hg,clk,values,old,top,high,_⟩:=conjugate_cached_block c rfl (by rw [S,L,F];exact span) (by rw [D,L,F];exact span)
  have mem : c.memory=a.memory:=run_memory _ _
  have leftPort : g.indices 130858=c.indices 130858:=by
    apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ hg,?_,?_,?_,top.trans F,(high _ (by decide)).trans ord,(high _ (by decide)).trans r,leftPort.trans panel⟩
  · change 7+1+t≤_;omega
  · intro k hk;simpa only [D,S,mem,relocateState] using values k (L ▸ hk)
  · intro x hx outside;exact (old x (F ▸ hx) (by simpa only [D,L] using outside)).trans (congrFun mem x)
end NLARootBatch.Packed
end
