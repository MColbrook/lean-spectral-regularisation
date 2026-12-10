module

public import SpectralRegularisation.Implementation.RootAssemblyObservedRoundCollectionWork
public import SpectralRegularisation.Implementation.RootAssemblyCutoffIndicesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootAssemblyRetainedLabels NLARootAssemblyRetainedCollection NLARootAssemblyCutoffIndices
open scoped Classical
/-- The physically collected dimension is the exact complement of the
actual returned bad counter. This reuses the original-order finite-set
calculation of NLARootAssemblySelectorCount.count. -/
theorem current_retained_dimension {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {b r f:MachineState}
    (h:RoundObservation p A base j b r f):
    (labels (values p.n (f.indices 114011) f) ((f.registers 114001)^2) p.n).length+f.indices 114013=p.n:=by
  let n:=p.n
  let V:=values n (f.indices 114011) f
  let q:=f.registers 114001
  let l:=labels V (q^2) n
  obtain ⟨_,qt,hv,bad⟩:=round_collector_words h
  let emb : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have eq : l.toFinset.map emb=retained n (NLAIndividualReferenceSelector.score r) q := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp hi
      change j.val=i at ej
      subst i
      have keep:=(kept V (q^2) n j).mp (List.mem_toFinset.mp hj)
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr j.isLt,hv j ▸ keep.2⟩
    · intro hi
      obtain ⟨hi,hv'⟩:=Finset.mem_filter.mp hi
      let j : Fin n:=⟨i,Finset.mem_range.mp hi⟩
      apply Finset.mem_map.mpr
      refine ⟨j,List.mem_toFinset.mpr ((kept V (q^2) n j).mpr ⟨j.isLt,by change values p.n (f.indices 114011) f j≤q^2;rw [hv j];exact hv'⟩),rfl⟩
  have nd : l.Nodup := (ordered V (q^2) n).imp (fun h=>ne_of_lt h)
  have cs : (retained n (NLAIndividualReferenceSelector.score r) q).card=l.length := by
    rw [←eq,Finset.card_map,List.toFinset_card_of_nodup nd]
  have parts:=retained_card n (score r) (r.registers 114001)
  have nr:r.indices 0=n:=h.scan_dimension
  rw [←qt] at parts
  change l.length+f.indices 114013=n
  rw [←cs,bad]
  simpa only [badCount,nr,←qt] using parts
end NLARootIndividualReference
end
