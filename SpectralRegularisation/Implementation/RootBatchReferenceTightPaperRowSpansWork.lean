module

public import SpectralRegularisation.Implementation.RootBatchReferenceTightGroupReadSpansWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalPaperRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLANodewiseQuotient

theorem tighten_paper_row {n r l b floor limit B:ℕ} (levels:Fin n→ℕ) (D:SourceData n r l) (left:Bool)
    (row:PaperRow n) (a:MachineState) (triangle:ℕ→ℕ→ℂ) (data:row.Inputs a left)
    (cap:B≤a.indices 31) (low:limit≤B) :
    let lev:=orderedLevel levels
    let G:=groupCount lev
    let c:=allocatedTarget a
    row.count=G →
    row.bits=b →
    (∀ g:Fin G,(row.groups g.val).size=groupSize lev g ∧ (row.groups g.val).height=height lev g) →
    (∀ g:Fin G,OriginalReadableThin left D levels (c.indices 133001+21*g.val) (runStart lev g) (groupSize lev g)
        (2^groupLevel lev g) floor B c.memory ∧ cachedR lev triangle g floor B (c.indices 133001) c.memory) →
    c.indices 133001+21*G+21≤B →
    FinalQRecord n b (c.indices 133001+21*G) limit c.memory row.finalFields row.basis →
    c.indices 143000=numeratorWidth left r l → c.indices 132750+2≤B →
    compactRowBase c left+2*c.indices 143000≤B → row.ReadSpans a left B :=by
  intro lev G c count bits shape records last tail width node compact
  have top:a.indices 31≤c.indices 133011:=by have h: c.indices 133011=a.indices 31+2*a.indices 0:=(allocated_target_layout a).2.2.2.2.1;omega
  have fit:limit≤c.indices 133011:=low.trans (cap.trans top)
  obtain ⟨_,cols,bias⟩:=pending_of_record c G n b limit row.finalFields row.basis tail fit
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj; rw [count] at hj;change c.indices 133001+21*j+21≤B;omega
  · intro j hj;have bound:j<G:=hj.trans_eq count
    let g:Fin G:=⟨j,bound⟩
    obtain ⟨thin,rc,rb,rt⟩:=records g
    have inside:runStart lev g+groupSize lev g≤n:=by rw [←height_run_start_size];exact height_le_dimension _ _
    exact tighten_selected_group_reads c j (row.fields j) (row.groups j) (shape g).1 (shape g).2 inside thin rt
      (data.groups.natural j hj) (data.groups.data j hj) width node compact
  · intro p;rw [count];exact (cols p).trans low
  · intro p;rw [count];exact (bias p).trans low
end NLARootBatch.ReferenceTransport
end
