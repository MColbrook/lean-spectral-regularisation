module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorTraversalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence NLANaturalIndexCode

def gatherNumeratorBlock (left : Bool) := sequenceProgram (program (numeratorBlockLayout left))
  (collectNumeratorRows left)

theorem gather_numerator_block {n r l F G start count : ℕ} {D : SourceData n r l}
    {levels : Fin n→ℕ} (left : Bool) (s : MachineState) (pc : s.pc=0)
    (dim : s.indices 178100=n) (first : s.indices 133024=start) (size : s.indices 133022=count)
    (stop : s.indices 133021=start+count) (view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s)
    (inputs : NumeratorInputs D G s) (fresh : G≤s.indices 31) (range : start+count≤n) :
    let matrix:=s.indices 31
    let poles:=matrix+2*(count*numeratorWidth left r l)
    ∃ t f, execute (gatherNumeratorBlock left) t s=some f ∧ Halted (gatherNumeratorBlock left) f ∧
      NumeratorRows left D levels start count matrix poles f.memory ∧
      (∀ x, x<matrix → f.memory x=s.memory x) ∧
      f.indices 181230=matrix ∧ f.indices 181231=poles ∧ f.indices 31=poles+2*count ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      t≤14+∑ j∈Finset.range count,rowPriceAt D left levels (start+j) := by
  intro matrix poles
  obtain ⟨h,eh,hh,initial⟩:=initialize_numerator_cursor left s pc dim first size stop view inputs
  obtain ⟨t,f,ex,hf,rows,orig,mat,node,top,v,raw,cost⟩:=
    collect_numerator_rows initial view.live fresh le_rfl range
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eh hh ex,halted_sequence _ _ _ hf,
    rows,orig,mat,node,top,?_,?_,by omega⟩
  · exact v.transport v.live (fun _ _=>rfl) (fun _ _=>rfl)
  · exact raw.transport (fun _ _=>rfl) (fun _ _=>rfl)
end NLARootBatch.ReferenceTransport
end
