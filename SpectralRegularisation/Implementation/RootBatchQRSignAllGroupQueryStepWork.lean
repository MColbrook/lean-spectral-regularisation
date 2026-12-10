module

public import SpectralRegularisation.Implementation.RootBatchQRSignQueryControlFramesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignQueryIndicesWork
public import SpectralRegularisation.Implementation.RootBatchSelectedScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signQueryAll (side : Bool):=code 181220 180012 181239 (signQueryDirectoryGroup side)
structure SignQueryInputs {n : ℕ} (a : MachineState) (level : Fin n→ℕ) (side : Bool) (X W : CMatrix n) (poles : Fin n→ℂ)
    (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) : Prop where
  dim : a.indices 180000=n
  view : SourceView n level X W poles frozen a
  view_live : frozen≤a.indices 179013
  directory_live : a.indices 180013+5*groupCount (orderedLevel level)≤a.indices 179013
  directory : ∀ g,StoredRun (orderedLevel level) (a.indices 180013) g a.memory
  caches : ∀ g : Fin (groupCount (orderedLevel level)),let base:=signGroupArena (a.indices 179050) n g.val (runStart (orderedLevel level) g)
    OriginalCacheAt a.memory base level side X W g ∧ signCacheTop base n (groupSize (orderedLevel level) g)≤a.indices 179013
  rawSign : ∀ j<n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)
  nominal : a.memory (a.indices 179008)=sig.memory (nom side)
  raw_live : a.indices 179007+n≤a.indices 179013
  nom_live : a.indices 179008<a.indices 179013
  dest_live : a.indices 179013+2*n≤a.indices 31
structure SignQueryProgress {n : ℕ} (a s : MachineState) (level : Fin n→ℕ) (side : Bool) (X W : CMatrix n)
    (sig : MachineState) (nom : Bool→ℕ) (j : ℕ) : Prop where
  ctrl : ∀ k,k∈signQueryPorts → k≠181220 → s.indices k=a.indices k
  previous : ∀ x,x<a.indices 179013 → s.memory x=a.memory x
  frontier : s.indices 31=a.indices 31
  output : ∀ g : Fin (groupCount (orderedLevel level)),g.val<j → ∀ i:Fin (groupSize (orderedLevel level) g),∀ part : Bool,
    s.memory (signPairAt (a.indices 179013) (signLabelInGroup level g i)+(if part then 1 else 0))=
      signReferenceSum sig nom side part X W level (signLabelInGroup level g i)

theorem advance_signed_query_round {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a s : MachineState) (frozen i : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    SignQueryInputs a level side (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen sig raw nom →
    (inside : i<groupCount lev) → s.indices 181220=i → s.indices 180012=groupCount lev → s.indices 181239=1 →
    SignQueryProgress a s level side (physicalX p.n ref) (physicalW p.n ref) sig nom i →
    ∃ t f,execute (signQueryAll side) t {s with pc:=1}=some f ∧ signQueryPrefix lev i+t+2≤signQueryPrefix lev (i+1) ∧
      (signQueryAll side)[f.pc]?=some (.indexAdd 181220 181220 181239 0) ∧ f.indices 181220=i ∧ f.indices 180012=groupCount lev ∧ f.indices 181239=1 ∧
      SignQueryProgress a (countedLoopBump f 181220 181239 0) level side (physicalX p.n ref) (physicalW p.n ref) sig nom (i+1):=by
  intro level lev inp inside rank count unit cur
  let g : Fin (groupCount lev):=⟨i,inside⟩
  let c:={s with pc:=0}
  have idx (k : ℕ) (h : k∈signQueryPorts) (ne : k≠181220) : c.indices k=a.indices k:=cur.ctrl k h ne
  have dst:=idx 179013 (by decide) (by decide)
  have dp:=idx 180013 (by decide) (by decide)
  have db:=idx 179050 (by decide) (by decide)
  have rw0:=idx 179007 (by decide) (by decide)
  have nm:=idx 179008 (by decide) (by decide)
  have front : c.indices 31=a.indices 31:=cur.frontier
  have destCap:=inp.dest_live
  have destFloor : a.indices 179013≤a.indices 31:=by omega
  have view : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen c:=
    inp.view.transport (by rw [front];exact inp.view.live) (fun x hx=>cur.previous _ (hx.trans_le inp.view_live)) (by
      intro k hk;apply idx <;> simp [signQueryPorts] at hk ⊢ <;> omega)
  have row : StoredRun lev (c.indices 180013) g c.memory:=by
    rw [dp];exact sign_stored_run_frame lev _ _ g inp.directory_live cur.previous (inp.directory g)
  obtain ⟨st,live⟩:=inp.caches g
  obtain ⟨v,h,go,hh,ct,words,out,ft⟩:=query_recorded_group obs flag side c rfl frozen sig raw nom sg g view rank
    ((idx _ (by decide) (by decide)).trans inp.dim) row
    (by rw [db];exact st.retain (fun x _ hx=>cur.previous _ (hx.trans_le live)))
    (by rw [db,front];exact live.trans destFloor)
    (by intro j hj;rw [rw0];exact (cur.previous _ (by have:=inp.raw_live;omega)).trans (inp.rawSign j hj))
    (by rw [nm];exact (cur.previous _ inp.nom_live).trans inp.nominal)
    (by rw [rw0,front];exact inp.raw_live.trans destFloor) (by rw [nm,front];exact inp.nom_live.trans_le destFloor)
    (by rw [dst];exact inp.view_live) (by rw [dst,front];exact inp.dest_live)
  have coords : ∀ j:Fin (groupSize lev g),∀ q:Bool,h.memory (signPairAt (a.indices 179013) (signLabelInGroup level g j)+(if q then 1 else 0))=
    signReferenceSum sig nom side q (physicalX p.n ref) (physicalW p.n ref) level (signLabelInGroup level g j):=by rw [←dst];exact words
  obtain ⟨ex,stop⟩:=kernel_execute 181220 180012 181239 (signQueryDirectoryGroup side) {s with pc:=1} h rfl v go hh
  have ix:=query_group_stable_ports side go
  refine ⟨_,_,ex,?_,stop,(ix _ (by decide)).trans rank,(ix _ (by decide)).trans count,(ix _ (by decide)).trans unit,⟨?_,?_,ft.trans front,?_⟩⟩
  · rw [query_prefix_step lev i inside];have clock : v≤signRunUsePrice lev ⟨i,inside⟩:=ct;omega
  · intro k hk ne;simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (ix k hk).trans (cur.ctrl k hk ne)
  · intro x hx;apply Eq.trans (out x _ _) (cur.previous x hx)
    · rw [dst];intro j;unfold signPairAt;omega
    · left;rw [front];omega
  · intro g' hg j part
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hg) with yes|earlier
    · have eq : g'=g:=Fin.ext yes
      subst g';exact coords j part
    · have diff : g'≠g:=by intro h;have eq:=congrArg Fin.val h;change g'.val=i at eq;omega
      apply Eq.trans (out _ _ _) (cur.output g' earlier j part)
      · rw [dst];exact fun k=>distinct_query_word level _ g' g diff j k part
      · left;rw [front];have lt:=(signLabelInGroup level g' j).isLt;unfold signPairAt;cases part <;> simp <;> omega
end NLARootBatch.Packed
end
