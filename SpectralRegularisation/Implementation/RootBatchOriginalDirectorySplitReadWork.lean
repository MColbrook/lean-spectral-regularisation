module

public import SpectralRegularisation.Implementation.RootBatchStaticDirectoryAcrossLowerWritesWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedGroupStaticDescriptorFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
 NLAIndividualReferenceSelector NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
 NLARootBatch.GroupDriver NLARootBatch.FinalQ NLAResolventTrueVectors NLARootBatch.MomentConstruction
theorem cached_factors_on_rank {n : ℕ}{levels : Fin n→ℕ}{X W Q R U V : CMatrix n}{s f : MachineState}
    {q : Bool→ℕ→ℕ}{raw : Bool→ℕ→ℕ→ℂ}(h : CachedReferenceFactors levels X W s Q R U V q raw)
    (ports : ∀i∈factorCachePorts,f.indices i=s.indices i)(up : s.indices 31≤f.indices 31)
    (frame : ∀x,s.indices 183040≤x → x<s.indices 31 → (∀(side : Bool)(g : Fin (groupCount (orderedLevel levels))) i,isThinOffset i →
      x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → f.memory x=s.memory x) :
    CachedReferenceFactors levels X W f Q R U V q raw:=by
  apply h.above_lower_writes
  · intro i hi
    by_cases e:i=178100
    · subst i;simp [atFactorDimension]
    · simp only [atFactorDimension,Function.update_of_ne e];apply ports
      simp only [factorAddressPorts,factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  · simpa [atFactorDimension] using up
  · simpa [atFactorDimension] using frame
theorem directory_from_row_span {n : ℕ}{levels : Fin n→ℕ}{s f : MachineState}
    (directory : SignGroupDirectory levels s)(top : s.indices 31≤f.indices 31)
    (pcnt : f.indices 180012=s.indices 180012)(ptr : f.indices 180013=s.indices 180013)
    (stable : ∀u,s.indices 180013≤u → u<s.indices 180013+5*groupCount levels → f.memory u=s.memory u) :
    SignGroupDirectory levels f:=by
  refine ⟨pcnt.trans directory.count,by rw [ptr];exact directory.span.trans top,?_⟩
  intro g;rw [ptr];have rank:=g.isLt
  obtain ⟨h0,h1,h2,h3,h4⟩:=directory.rows g
  exact ⟨(stable _ (by omega) (by omega)).trans h0,(stable _ (by omega) (by omega)).trans h1,
    (stable _ (by omega) (by omega)).trans h2,(stable _ (by omega) (by omega)).trans h3,
    (stable _ (by omega) (by omega)).trans h4⟩
end NLARootBatch.ReferenceStarter
end
