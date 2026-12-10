module

public import SpectralRegularisation.Implementation.RootAssemblyFirstStopWork
public import SpectralRegularisation.Implementation.RootAssemblyRetainedLabelsWork
public import SpectralRegularisation.Implementation.RootAssemblyRetainedCollectionWork

@[expose] public section
noncomputable section
namespace NLARootAssemblySelectorCount
open DeterministicSpectralRegularisation NLARootAssemblyRetainedLabels NLARootAssemblyRetainedCollection
  NLARootLiteralFirstSelection NLARootLocalStagePotential NLARootAssemblyCutoffIndices NLARootAssemblyFirstStop
open scoped Classical

theorem count {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (h : Result n A δ seed p s) :
    (labels (values n (s.indices 114011) s) ((s.registers 114001)^2) n).length+s.indices 114013=n := by
  let V:=values n (s.indices 114011) s
  let q:=s.registers 114001
  let l:=labels V (q^2) n
  have hv (i : Fin n) : V i=NLAIndividualReferenceSelector.score s i := by
    change scoreWord s i=_
    unfold scoreWord
    rw [(h.selector_words i).2.1,Complex.ofReal_re]
  let emb : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have eq : l.toFinset.map emb=retained n (NLAIndividualReferenceSelector.score s) q := by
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
      refine ⟨j,List.mem_toFinset.mpr ((kept V (q^2) n j).mpr ⟨j.isLt,(hv j).symm ▸ hv'⟩),rfl⟩
  have nd : l.Nodup := (ordered V (q^2) n).imp (fun h=>ne_of_lt h)
  have cs : (retained n (NLAIndividualReferenceSelector.score s) q).card=l.length := by
    rw [←eq,Finset.card_map,List.toFinset_card_of_nodup nd]
  have c:= (selected_basis h).1
  change (retained n (NLAIndividualReferenceSelector.score s) q).card+s.indices 114013=n at c
  simpa [cs] using c
end NLARootAssemblySelectorCount
end
