module

public import SpectralRegularisation.Implementation.RootBatchContinuingLogHeaderWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.PrecisionGroups NLAFastL1RecordMemory NLAFastL1Record

/- The sorted list, norm cache, source matrices and poles reside strictly below
a fixed frontier. Later QR allocations may grow beyond this frontier. -/
open NLARootBatch.Log NLARootBatch.Log.Pack
structure SourceRangesOutside (n slot:ℕ)(s:MachineState):Prop where
  right:s.indices 120002+2*n*n≤slot
  left:s.indices 120003+2*n*n≤slot
  pole:s.indices 120004+2*n≤slot
  table:s.indices 114352+3*n≤slot ∨ slot+6*n+2≤s.indices 114352
  norms:s.indices 114003+2*n≤slot ∨ slot+6*n+2≤s.indices 114003
theorem source_across_update {n F slot:ℕ}{s g:MachineState}{levels:Fin n→ℕ}{X W:CMatrix n}{poles:Fin n→ℂ}
    (view:SourceView n levels X W poles F s)(outside:SourceRangesOutside n slot s)
    (room:slot≤s.indices 31)(front:g.indices 31=s.indices 31)
    (mem:LogOutside n slot (s.indices 31) s g)(ext:List ℕ)(ctrl:PreservedContinuation ext s g):
    SourceView n levels X W poles F g ∧ SourceRangesOutside n slot g:=by
  have I(i:ℕ)(hi:i∈continuingPorts):g.indices i=s.indices i:=ctrl.indices _ (List.mem_append.mpr (Or.inl hi))
  have tbl:=I 114352 (by decide)
  have nr:=I 114003 (by decide)
  have xp:=I 120002 (by decide)
  have wp:=I 120003 (by decide)
  have vp:=I 120004 (by decide)
  have pre:∀i,i<slot → g.memory i=s.memory i:=fun i hi=>mem i (hi.trans_le room) (Or.inl hi)
  have tab (i:ℕ)(start:s.indices 114352≤ i)(end0:i<s.indices 114352+3*n):g.memory i=s.memory i:=by
    apply mem _ (end0.trans_le (view.table.trans view.live))
    rcases outside.table with h|h
    · exact Or.inl (end0.trans_le h)
    · exact Or.inr (h.trans start)
  refine ⟨⟨front.symm ▸ view.live,by rw [tbl];exact view.table,by rw [nr];exact view.norms,
    by rw [xp];exact view.right,by rw [wp];exact view.left,by rw [vp];exact view.nodes,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [tbl];apply pointwise_records;intro i hi
    have bound:i<n:=by simpa only [sorted_length] using hi
    have old:=read_stored_row s.memory (s.indices 114352) _ i hi view.rows
    rw [←old];unfold readRecord
    rw [tab (s.indices 114352+3*i) (by omega) (by omega),tab (s.indices 114352+3*i+1) (by omega) (by omega),
      tab (s.indices 114352+3*i+2) (by omega) (by omega)]
  · rw [←view.physical_right];unfold physicalX;rw [xp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ pre outside.right
  · rw [←view.physical_left];unfold physicalW;rw [wp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ pre outside.left
  · rw [←view.physical_poles];unfold physicalValues;rw [vp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.nodeVector_prefix _ _ _ _ _ pre outside.pole
  · intro i;rw [nr,←view.squares i]
    have lower:s.indices 114003≤s.indices 114003+2*i.val:=by omega
    have upper:s.indices 114003+2*i.val<s.indices 114003+2*n:=by have:=i.isLt;omega
    apply mem _ (upper.trans_le (view.norms.trans view.live))
    rcases outside.norms with h|h
    · exact Or.inl (upper.trans_le h)
    · exact Or.inr (h.trans lower)
  · exact ⟨xp.symm ▸ outside.right,wp.symm ▸ outside.left,vp.symm ▸ outside.pole,tbl.symm ▸ outside.table,nr.symm ▸ outside.norms⟩
end NLARootBatch.ReferenceTransport
end
