module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedSourceRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTargetSceneFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRGroupInvariantWork
public import SpectralRegularisation.Implementation.RootBatchTriangularPartitionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLANodewiseQuotient

structure TargetRun {n : ℕ} (lev : Fin n→ℕ) (g : Fin (groupCount lev)) (a : MachineState) (left : Bool)
    (R : CMatrix n) (y : Fin n→ℂ) where
  group : SelectedGroup
  fields : ℕ→ℕ
  size : group.size=groupSize lev g
  high : group.height=height lev g
  natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*g.val+x.1)=(fields x.1:ℝ)
  inputs : group.Inputs (storedScene (groupAt a g.val) fields) n left
  bounds : GroupReadBounds group (storedScene (groupAt a g.val) fields) left (a.indices 132797)
  table : ∀ i : Fin n,i.val<height lev g → ∀ j : Fin (groupSize lev g),
    4*groupEntry group.triangle i.val j.val=R i (column lev g j)
  coord : ∀ j : Fin (groupSize lev g),
    originalTerm (storedScene (groupAt a g.val) fields) left j.val/(group.target-group.poles j.val)=y (column lev g j)

theorem observed_target_run {p : Parameters} {A base : CMatrix p.n} {k r l floor : ℕ} {first ready selected : MachineState}
    (obs : RoundObservation p A base k first ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n first)
    (left:Bool) (R:CMatrix p.n) (triangle:ℕ→ℕ→ℂ) (readR:∀ i j:Fin p.n,triangle i.val j.val=R i j)
    (a:MachineState) (z:ℂ) (y:Fin p.n→ℂ)
    (width:a.indices 143000=numeratorWidth left r l) (node:complexWord a.memory (a.indices 132750)=z)
    (nodeLive:a.indices 132750+2≤a.indices 132797) (compact:compactRowBase a left+2*a.indices 143000≤a.indices 132797)
    (sum:a.indices 132797+2*p.n≤a.indices 133011) (rad:‖z‖≤2) (nz:∀ idx:Fin p.n,z≠sourcePole left D idx) :
    let lv:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel lv
    (∀ i:Fin p.n,(∑ t∈Finset.range (numeratorWidth left r l),scaledNumeratorEntry left D (sortedPermutation lv i) t*compactValue a left t)/
      (z-sourcePole left D (sortedPermutation lv i))=y i) →
    (∀ i:Fin p.n,‖y i‖≤2*groupScale (2^lev i)) →
    ∀ g : Fin (groupCount lev),
      OriginalReadableThin left D lv (a.indices 133001+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor (a.indices 132797) a.memory →
      cachedR lev triangle g floor (a.indices 132797) (a.indices 133001) a.memory →
      Nonempty (TargetRun lev g a left R y) :=by
  intro lv lev act bound g orig cached
  let b:=2^groupLevel lev g
  let rows:=groupSize lev g
  let start:=runStart lev g
  let d:=height lev g
  let poles:=groupPole left D lv start
  let tri:=fun p i j=>complexPlane p (triangle i (start+j)/4)
  let input:=selectedGroupState (groupAt a g.val)
  obtain ⟨rc,rb,rt⟩:=cached
  obtain ⟨slot,front,mem,_⟩:=target_scene_frame a left g.val (fun _=>0)
  have anch:a.indices 132797≤ input.indices 31:=by rw [front];omega
  have oc : OriginalReadableThin left D lv (a.indices 133001+21*g.val) start rows b floor (a.indices 132797) input.memory:=mem.symm ▸ orig
  have rc0 : StoredRDescriptor floor (a.indices 132797) (a.indices 133001+21*g.val) p.n b d rows rc rb tri input.memory:=mem.symm ▸ rt
  obtain ⟨fs,rank,U,words,source,applyG⟩:=observed_group_source_rows obs flag D values left tri rc rb input rfl slot anch g oc rc0
  let scene:=storedScene (groupAt a g.val) fs
  let G:=genuineSelectedGroup b rows rank d U tri z poles
  obtain ⟨_,_,_,fm,fsTop,fw,fn,fsum,fcompact,fc⟩:=target_scene_frame a left g.val fs
  have w:scene.indices 143000=numeratorWidth left r l:=fw.trans width
  have poleId (i:Fin rows):poles i=sourcePole left D (sortedPermutation lv (column lev g i)):=by
    have h:start+i.val<p.n:=(column lev g i).isLt
    simp only [poles,groupPole,dif_pos h];rfl
  have coord (i:Fin rows):originalTerm scene left i.val/(z-poles i.val)=y (column lev g i):=by
    have raw : originalTerm scene left i.val=∑ t∈Finset.range (numeratorWidth left r l),scaledNumeratorEntry left D (sortedPermutation lv (column lev g i)) t*compactValue scene left t:=source w i
    rw [raw,poleId i]
    have physical (t : ℕ):compactValue scene left t=compactValue a left t:=fc t
    simpa only [physical] using act (column lev g i)
  have dsmall:d≤p.n:=height_le_dimension _ _
  have noz : ∀ i,i<rows → z≠poles i:=by
    intro i hi;rw [show poles i=sourcePole left D (sortedPermutation lv (column lev g ⟨i,hi⟩)) from poleId ⟨i,hi⟩];apply nz
  have ratio: ∀ i,i<rows → ‖originalTerm scene left i/(z-poles i)‖≤2*groupScale b:=by
    intro i hi
    rw [show originalTerm scene left i/(z-poles i)=y (column lev g ⟨i,hi⟩) from coord ⟨i,hi⟩]
    simpa only [column_level lev (ordered_level_antitone lv) g ⟨i,hi⟩] using bound (column lev g ⟨i,hi⟩)
  have nw : complexWord scene.memory (scene.indices 132750)=z:=by
    change complexWord (storedScene (groupAt a g.val) fs).memory ((storedScene (groupAt a g.val) fs).indices 132750)=z
    rw [fm,fn];exact node
  have tw : compactRowBase scene left+2*scene.indices 143000≤a.indices 132797:=by
    change compactRowBase (storedScene (groupAt a g.val) fs) left+2*(storedScene (groupAt a g.val) fs).indices 143000≤_
    rw [fcompact,fw];exact compact
  have sw : scene.indices 132797+2*d≤scene.indices 31:=by
    change (storedScene (groupAt a g.val) fs).indices 132797+2*d≤(storedScene (groupAt a g.val) fs).indices 31
    rw [fsum,fsTop];omega
  obtain ⟨data,spans⟩:=applyG z w nw (fn ▸ nodeLive) tw sw rad noz ratio
  refine ⟨⟨G,fs,rfl,rfl,mem ▸ words,data,spans,?_,coord⟩⟩
  intro i hi j
  change 4*groupEntry tri i.val j.val=R i (column lev g j)
  have eq:=readR i (column lev g j)
  change triangle i.val (start+j.val)=R i (column lev g j) at eq
  unfold groupEntry tri
  change 4*(triangle i.val (start+j.val)/4)=_
  rw [←eq];ring
end NLARootBatch.ReferenceTransport
end
