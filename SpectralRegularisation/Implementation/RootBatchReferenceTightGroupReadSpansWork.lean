module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalReadBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFrozenDirectoryAtTargetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedPaperRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.ReferencePrecision NLAResolventTrueVectors
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLANodewiseQuotient

/-- The same group's numerical input can be replayed after another target
row overwrites its own output. All of the reader's permanent pointers
must fit below the end of this target's node slot. -/
theorem tighten_selected_group_reads {n r l B floor b d start rows :ℕ} {side:Bool}
    {D:SourceData n r l} {lv:Fin n→ℕ} (a:MachineState) (j:ℕ) (fs:ℕ→ℕ) (G:SelectedGroup)
    (hs:G.size=rows) (hd:G.height=d) (inside:start+rows≤n)
    (orig:OriginalReadableThin side D lv (a.indices 133001+21*j) start rows b floor B a.memory)
    {rc rb : Bool→ℕ} {tri:Bool→ℕ→ℕ→ℝ}
    (rt:StoredRDescriptor floor B (a.indices 133001+21*j) n b d rows rc rb tri a.memory)
    (words:∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*j+x.1)=(fs x.1:ℝ))
    (inputs:G.Inputs (storedScene (groupAt a j) fs) n side)
    (width:a.indices 143000=numeratorWidth side r l) (node:a.indices 132750+2≤B)
    (compact:compactRowBase a side+2*a.indices 143000≤B) :
    GroupReadBounds G (storedScene (groupAt a j) fs) side B :=by
  let scene:=storedScene (groupAt a j) fs
  obtain ⟨_,_,_,fm,_,fw,fn,_,fc,_⟩:=target_scene_frame a side j fs
  obtain ⟨mat,pol,q,U,src,image,mem,cap,_,_,_,fac,thin⟩:=orig.field_image
  have ri:StoredRDescriptor floor B (a.indices 133001+21*j) n b d rows rc rb tri image.memory:=mem ▸ rt
  have echo:=natural_fields_for_fetch thin ri
  have pass(o port:ℕ)(h:(o,port)∈groupNaturalFields):scene.indices port=referenceFields rows b d q image rc rb o:=by
    apply (stored_scene_natural a j fs (o,port) h).trans
    have h1:=words (o,port) h;have h2:=echo (o,port) h;rw [mem] at h2
    exact_mod_cast h1.symm.trans h2
  have rank:G.rank=q:=inputs.pending.parameters.count.symm.trans (pass 0 132700 (by decide))
  have po:scene.indices 132751=pol:=(show scene.indices 132751=image.indices 132751 from pass 7 _ (by decide)).trans fac.pole_ptr
  have ma:scene.indices 132754=mat:=(show scene.indices 132754=image.indices 132754 from pass 8 _ (by decide)).trans fac.source_ptr
  have fact:scene.indices 132780=image.indices 132780:=pass 9 _ (by decide)
  have sw:scene.indices 143000=numeratorWidth side r l:=fw.trans width
  refine ⟨?_,?_,?_,?_,fn ▸ node,?_,?_,?_,?_⟩
  · intro p;rw [rank];have eq:scene.indices (columnPort p)=image.indices (planeColumn p):=by cases p <;> first | exact pass 3 _ (by decide) | exact pass 4 _ (by decide)
    exact (eq ▸ (fac.tables_live p).1).trans cap
  · intro p;rw [hs];have eq:scene.indices (biasPort p)=image.indices (planeBias p):=by cases p <;> first | exact pass 5 _ (by decide) | exact pass 6 _ (by decide)
    exact (eq ▸ (fac.tables_live p).2).trans cap
  · intro p;rw [hs];have eq:scene.indices (nextColumn p)=rc p:=by cases p <;> first | exact pass 11 _ (by decide) | exact pass 12 _ (by decide)
    exact eq ▸ rt.columnLive p
  · intro p;rw [hd];have eq:scene.indices (nextBias p)=rb p:=by cases p <;> first | exact pass 13 _ (by decide) | exact pass 14 _ (by decide)
    exact eq ▸ rt.biasLive p
  · intro i hi;rw [hs] at hi;change scene.indices 132751+2*i+2≤_;rw [po];have:=fac.pole_span;omega
  · intro i hi t ht;rw [hs] at hi
    change t<scene.indices 143000 at ht;rw [sw] at ht
    change scene.indices 132754+2*i*scene.indices 143000+2*t+2≤_;rw [ma,sw]
    have bound : (i+1)*numeratorWidth side r l≤rows*numeratorWidth side r l:=Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,one_mul] at bound;have sp:=fac.exceptional_span;rw [Nat.mul_assoc];omega
  · change scene.indices 132780+2*scene.indices 143000*scene.indices 143000≤_
    rw [fact,sw];exact fac.thin_span.trans cap
  · change compactRowBase (storedScene (groupAt a j) fs) side+2*(storedScene (groupAt a j) fs).indices 143000≤_
    rw [fc,fw];exact compact
end NLARootBatch.ReferenceTransport
end
