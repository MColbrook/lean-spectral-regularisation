module

public import SpectralRegularisation.Implementation.RootBatchBothThinSweepWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllOriginalSourcesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothOccupiedRSweepArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllGroupSourcesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothOriginalGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRPreservesOriginalInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRSurvivesThinWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.TriangularPreparation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence

theorem build_all_original_group_sources_with_arena {p : Parameters} {r l F G j : ℕ} {A base : CMatrix p.n}
    {checkpoint ready selected : MachineState} (obs : RoundObservation p A base j checkpoint ready selected)
    (flag : selected.indices 114016=2) (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n checkpoint)
    (rs:r≤p.n) (ls:l≤p.n) (triangle : Bool→ℕ→ℕ→ℂ) (a : MachineState) (pc : a.pc=0) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    let R:=a.indices 183040
    let L:=a.indices 183041
    let floor:=a.indices 183049
    let rCost:=(∑ g∈Finset.range N,actualRPrice lev g)+2*N+4
    a.indices 178100=p.n → a.indices 180012=N →
    F≤R → G≤R → R+21*N≤L →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F a → NumeratorInputs D G a →
    (∀ side,RDirectoryReady lev side (triangle side) a) →
    ∃ (time : ℕ) (f : MachineState),execute allReferenceGroupSources time a=some f ∧ Halted allReferenceGroupSources f ∧
      time≤2*rCost+sideCost p.n p.L r+sideCost p.n p.L l+3 ∧ f.indices 31≤a.indices 31+420*(N*(p.n+1)^2) ∧ a.indices 31≤f.indices 31 ∧
      (∀ side (g : Fin N),cachedR lev (triangle side) g floor (f.indices 31) (if side then L else R) f.memory ∧
        OriginalReadableThin side D levels ((if side then L else R)+21*g.val) (runStart lev g) (groupSize lev g)
          (2^groupLevel lev g) floor (f.indices 31) f.memory) ∧
      (∀ x,x<a.indices 31 → (∀ side : Bool,x<(if side then L else R) ∨ (if side then L else R)+21*N≤x) →
        f.memory x=a.memory x) := by
  intro levels lev N R L floor rCost dim count FV GV order view num info
  obtain ⟨ur,vr,_,parent,_,runR,haltR,cr,cl,rArea,growR,cacheR,_,_,frameR⟩:=
    install_both_occupied_r_with_arena lev triangle a pc count info order
  let entry:MachineState:={parent with pc:=0}
  have toLeft : R≤L:=by omega
  have leftEnd : L+21*N≤floor:=by
    have h: L+21*(N+1)≤floor:=(info true).recordLow;omega
  have room : floor≤a.indices 31:=(info true).floorLive
  have start : a.indices 180013+5*N≤R:=(info false).metadataLow
  obtain ⟨viewE,numE,rowsE,ix⟩:=paired_r_keeps_thin_inputs runR growR view num FV GV toLeft start
    (show R≤a.indices 31 by omega) (info false).rowsStored frameR entry rfl rfl
  have rp:entry.indices 183040=R:=ix _ (by decide)
  have lp:entry.indices 183041=L:=ix _ (by decide)
  have hp:entry.indices 183049=floor:=ix _ (by decide)
  have metadataPtr:=ix 180013 (by decide)
  obtain ⟨ut,vt,_,out,_,_,runT,haltT,cu,cv,growT,dataT,frameT⟩:=
    both_original_thin_groups obs flag D matchW entry rfl ((ix _ (by decide)).trans dim) ((ix _ (by decide)).trans count)
      (rp ▸ FV) (rp ▸ GV) (by rw [metadataPtr,rp];exact start) (by rw [rp,lp];exact order) (by rw [lp,hp];exact leftEnd)
      (hp ▸ room.trans growR) viewE numE rowsE
  have thinArea:=both_updated_thin_workspace obs flag D matchW entry rfl rs ls ((ix _ (by decide)).trans dim) ((ix _ (by decide)).trans count)
      (rp ▸ FV) (rp ▸ GV) (by rw [metadataPtr,rp];exact start) (by rw [rp,lp];exact order) (by rw [lp,hp];exact leftEnd)
      (hp ▸ room.trans growR) viewE numE rowsE runT haltT
  have roomFinal:out.indices 31≤a.indices 31+420*(N*(p.n+1)^2):=by
    change out.indices 31≤parent.indices 31+2*(N*(200*(p.n+1)^2)) at thinArea
    nlinarith only [rArea,thinArea]
  rw [rp,lp] at frameT
  rw [rp,lp,hp] at dataT
  have full:=execute_sequence _ _ _ _ _ _ _ runR haltR runT
  refine ⟨_,_,full,halted_sequence _ _ _ haltT,?_,roomFinal,growR.trans growT,?_,?_⟩
  · change ur+1+vr+1+(ut+1+vt)≤2*rCost+sideCost p.n p.L r+sideCost p.n p.L l+3
    change ur≤rCost at cr;change vr≤rCost at cl;omega
  · intro side g
    have old:=cacheR side g
    have original : cachedR lev (triangle side) g floor (entry.indices 31) (if side then L else R) entry.memory:=by
      cases side <;> exact old
    have preserved:=cached_r_after_both_thin lev order leftEnd (room.trans growR) growT frameT side _ g original
    exact ⟨preserved,dataT side g⟩
  · intro x hx outside
    apply (frameT x (hx.trans_le growR) ?_).trans (frameR x hx ?_)
    · intro side k i hi;have off:=thin_offset_lt hi;have lim:k.val<N:=k.isLt;have avoid:=outside side
      change x≠(if side then L else R)+21*k.val+i;omega
    · intro side;cases side <;> first | exact outside true | exact outside false
end NLARootBatch.ReferenceTransport
end
