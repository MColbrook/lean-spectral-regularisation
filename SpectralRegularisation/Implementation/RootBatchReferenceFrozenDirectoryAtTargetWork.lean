module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedFrozenTargetWork
public import SpectralRegularisation.Implementation.RootAssemblyQRecordTransportWork
public import SpectralRegularisation.Implementation.RootBatchAllocatedTargetLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.TriangularPreparation NLARootBatch.FinalQ
/-- Transfer the actual completed source directory through later target setup.
The preserved old prefix includes the packed factors and the final Q tail.
The target's newly zeroed accumulator starts after every frozen input. -/
theorem frozen_source_directory_at_target {n r l b floor B arena : ℕ} (left:Bool) (D:SourceData n r l)
    (lv:Fin n→ℕ) (triangle:ℕ→ℕ→ℂ) (old:ℕ→ℝ) (q:ℕ→ℕ) (basis:Bool→ℕ→ℕ→ℝ)
    (a:MachineState) (fits:B≤a.indices 31) (lf:floor≤B) (same:∀ z,z<B → a.memory z=old z) :
    let lev:=orderedLevel lv
    let G:=groupCount lev
    (allocatedTarget a).indices 133001=arena → arena+21*G+21≤B →
    (∀ g:Fin G,OriginalReadableThin left D lv (arena+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g)
      floor B old ∧ cachedR lev triangle g floor B arena old) →
    FinalQRecord n b (arena+21*G) floor old q basis →
    (∀ g:Fin G,OriginalReadableThin left D lv ((allocatedTarget a).indices 133001+21*g.val) (runStart lev g)
        (groupSize lev g) (2^groupLevel lev g) floor (a.indices 31) (allocatedTarget a).memory ∧
      cachedR lev triangle g floor (a.indices 31) ((allocatedTarget a).indices 133001) (allocatedTarget a).memory) ∧
    FinalQRecord n b ((allocatedTarget a).indices 133001+21*G) floor (allocatedTarget a).memory q basis ∧
    (allocatedTarget a).indices 133001+21*G+21≤a.indices 31 :=by
  intro lev G pointer ends rows finalQ
  rw [pointer]
  have mem(z:ℕ) (h:z<B):(allocatedTarget a).memory z=old z:=(allocated_target_prefix a z (h.trans_le fits)).trans (same z h)
  refine ⟨?_,?_,ends.trans fits⟩
  · intro g;obtain ⟨raw,cols,bias,rt⟩:=rows g
    have hg:=g.isLt
    have recordWords (o:ℕ)(ho:o<21): (allocatedTarget a).memory (arena+21*g.val+o)=old (arena+21*g.val+o):=mem _ (by omega)
    have wr (o:ℕ) (ho:isThinOffset o):(allocatedTarget a).memory (arena+21*g.val+o)=old (arena+21*g.val+o):=recordWords o (by unfold isThinOffset at ho;omega)
    exact ⟨raw.transport fits wr (fun z _ hz=>mem z hz),cols,bias,rt.transport fits recordWords (fun z _ hz=>mem z hz)⟩
  · apply finalQ.transport le_rfl
    · intro o h;exact mem _ (by omega)
    · intro p j hj;have c:=finalQ.columns p;exact mem _ (by omega)
    · intro p j hj;have c:=finalQ.biases p;exact mem _ (by omega)
end NLARootBatch.ReferenceTransport
end
