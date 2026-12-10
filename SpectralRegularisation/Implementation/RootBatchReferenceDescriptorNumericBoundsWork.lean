module

public import SpectralRegularisation.Implementation.RootBatchReferenceFieldsBelowAnchorWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalReadBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRGroupInvariantWork
public import SpectralRegularisation.Implementation.RootAssemblyQStoredTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootBatch.TriangularPreparation NLARootBatch.FinalQ

/-- The natural fields actually fetched from the permanent record are
small addresses and dimensions. Large packed real payloads do not enter
the natural decoder clock. -/
theorem descriptor_natural_bounds {n r l start rows b d addr floor B : ℕ}
    {side:Bool} {D:SourceData n r l} {levels:Fin n→ℕ} {a:MachineState} {fields:ℕ→ℕ}
    (orig:OriginalReadableThin side D levels addr start rows b floor B a.memory)
    {rc rb:Bool→ℕ} {tri:Bool→ℕ→ℕ→ℝ}
    (rt:StoredRDescriptor floor B addr n b d rows rc rb tri a.memory)
    (words:∀ x∈groupNaturalFields,a.memory (addr+x.1)=(fields x.1:ℝ)) :
    fields 0≤rows ∧ fields 2=26*b ∧
    ∀ x∈groupNaturalFields,fields x.1≤max (max B rows) (max d (26*b)) :=by
  obtain ⟨mat,poles,q,U,src,f,mem,cap,_,_,_,cf,thin⟩:=orig.field_image
  have real:=natural_fields_for_fetch thin (mem.symm ▸ rt)
  have same (k j:ℕ) (h:(k,j)∈groupNaturalFields):fields k=referenceFields rows b d q f rc rb k:=by
    have x:=words (k,j) h
    have y:=real (k,j) h
    rw [mem] at y
    exact_mod_cast x.symm.trans y
  have rank:q≤rows:=cf.small.trans (min_le_left ..)
  have pp:f.indices 132751≤B:=by rw [cf.pole_ptr];have:=cf.pole_span;omega
  have raw:f.indices 132754≤B:=by rw [cf.source_ptr];have:=cf.exceptional_span;omega
  have H:f.indices 132780≤B:=by have:=cf.thin_span;omega
  have cols(p:Bool):f.indices (planeColumn p)≤B:=by have:=(cf.tables_live p).1;omega
  have bias(p:Bool):f.indices (planeBias p)≤B:=by have:=(cf.tables_live p).2;omega
  have cc(p:Bool):rc p≤B:=by have:=rt.columnLive p;omega
  have bb(p:Bool):rb p≤B:=by have:=rt.biasLive p;omega
  refine ⟨(same 0 132700 (by decide)).le.trans rank,same 2 132702 (by decide),?_⟩
  intro x hx
  rw [same x.1 x.2 (by simpa using hx)]
  simp only [groupNaturalFields,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [referenceFields]
  all_goals have c0:=cols false;have c1:=cols true;have b0:=bias false;have b1:=bias true
  all_goals have r0:=cc false;have r1:=cc true;have s0:=bb false;have s1:=bb true;omega
end NLARootBatch.ReferenceTransport
end
