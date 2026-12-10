module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalNumeratorActionWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFieldsBelowAnchorWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalReadBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedGroupPoleBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
    NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
    NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLANodewiseQuotient

/-- The permanently stored descriptor for this actual occupied group yields
both target predicates in the directory view. Its old poles derive their
spacing and size from the observed selector. -/
theorem observed_group_source_rows {p : Parameters} {A base : CMatrix p.n} {k r l address floor B d : ℕ}
    {first ready selected : MachineState} (obs : RoundObservation p A base k first ready selected)
    (flag : selected.indices 114016=2) (D : SourceData p.n r l) (values : D.eigenvals=physicalValues p.n first)
    (left : Bool) (tri : Bool→ℕ→ℕ→ℝ) (rc rb : Bool→ℕ) (s : MachineState) (pc:s.pc=0) (slot:s.indices 133005=address)
    (anchor : B≤s.indices 31) :
    let lv:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel lv
    ∀ g : Fin (groupCount lev),
      let start:=runStart lev g
      let rows:=groupSize lev g
      let b:=2^groupLevel lev g
      let poles:=groupPole left D lv start
      OriginalReadableThin left D lv address start rows b floor B s.memory →
      StoredRDescriptor floor B address p.n b d rows rc rb tri s.memory →
      ∃ (fields : ℕ→ℕ) (rank : ℕ) (U : ℕ→ℕ→ℂ),
        let scene:=directoryView s fields
        (∀ x∈groupNaturalFields,s.memory (address+x.1)=(fields x.1:ℝ)) ∧
        (scene.indices 143000=numeratorWidth left r l → ∀ j : Fin rows,
          originalTerm scene left j.val=∑ t∈Finset.range (numeratorWidth left r l),
            scaledNumeratorEntry left D (sortedPermutation lv (column lev g j)) t*compactValue scene left t) ∧
        ∀ z : ℂ, scene.indices 143000=numeratorWidth left r l →
          complexWord scene.memory (scene.indices 132750)=z → scene.indices 132750+2≤B →
          compactRowBase scene left+2*scene.indices 143000≤B →
          scene.indices 132797+2*d≤scene.indices 31 → ‖z‖≤2 →
          (∀ i,i<rows → z≠poles i) →
          (∀ i,i<rows → ‖originalTerm scene left i/(z-poles i)‖≤2*groupScale b) →
          let G:=genuineSelectedGroup b rows rank d U tri z poles
          G.Inputs scene p.n left ∧ GroupReadBounds G scene left B :=by
  intro lv lev g start rows b poles orig rt
  obtain ⟨mat,pol,q,U,src,image,words,mem,top,same,front,rs,ws,origin,fac,data⟩:=original_fields_below_anchor s pc slot orig rt
  let fields:=referenceFields rows b d q image rc rb
  let scene:=directoryView s fields
  have ri : StoredRDescriptor floor B address p.n b d rows rc rb tri image.memory:=mem ▸ rt
  have inside:start+rows≤p.n:=by
    change runStart lev g+groupSize lev g≤p.n
    rw [←height_run_start_size];exact height_le_dimension _ _
  have a : B≤scene.indices 31:=front.symm ▸ anchor
  obtain ⟨spacing,size⟩:=observed_group_poles obs flag D values left g
  refine ⟨fields,q,U,words,?_,?_⟩
  · intro width j
    exact stored_original_numerator fac data (same.trans mem.symm) width j.val j.isLt (column lev g j) rfl
  intro z width node nodeLive compact sum nzradius nz ratio
  have near : ∀ i,i<rows → ‖z-poles i‖≤4:=by
    intro i hi;exact (norm_sub_le _ _).trans (by linarith only [nzradius,size i hi])
  have eq : scene.memory=image.memory:=same.trans mem.symm
  exact ⟨fetched_selected_group_inputs origin fac rs ws ri data inside eq (top.trans a) a width z node (nodeLive.trans a) (compact.trans a) sum nz near spacing ratio,
    data.read_bounds fac ri inside eq top le_rfl width z node nodeLive compact⟩
end NLARootBatch.ReferenceTransport
end
