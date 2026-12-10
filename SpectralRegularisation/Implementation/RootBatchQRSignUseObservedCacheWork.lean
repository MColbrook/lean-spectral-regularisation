module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalLabelSumWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedTableFloorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

def signUsePrice (n m b : ℕ):=12*b+3*m+2*(11*n+m*(7*(26*b)+27)+29)+m*(30+11*Nat.clog 2 (n+1))+102
def signPairAt (base : ℕ) {n : ℕ} (label : Fin n):=base+2*label.val

theorem observed_group_dimension (p : Parameters) (ready : MachineState):
    let level:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev),(2*p.n)^4≤2^(2^groupLevel lev g):=by
  intro level lev g;let i:Fin (groupSize lev g):=⟨0,group_size_positive lev g⟩
  let j:=NLARootBatch.OccupiedGroups.column lev g i
  have cap:= (observed_table_dimension_budget p ready j).2
  change (2*p.n)^4≤2^(2^(lev j)) at cap
  rw [show lev j=groupLevel lev g from column_level lev (ordered_level_antitone level) g i] at cap;exact cap

theorem sign_labels_distinct {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount (orderedLevel level)))
    (i k : Fin (groupSize (orderedLevel level) g)) (h : i.val≠k.val) :
    (signLabelInGroup level g i).val≠(signLabelInGroup level g k).val:=by
  intro eq
  have he : signLabelInGroup level g i=signLabelInGroup level g k:=Fin.ext eq
  have inj:=sign_label_pair_injective level (a₁:=⟨g,i⟩) (a₂:=⟨g,k⟩) he
  exact h (congrArg (fun p : Σ g : Fin (groupCount (orderedLevel level)),Fin (groupSize (orderedLevel level) g)=>p.2.val) inj)

theorem use_observed_cache {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev),
    let m:=groupSize lev g
    let b:=2^groupLevel lev g
    SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 179000=p.n → a.indices 179001=m → a.indices 178103=b → a.indices 179010=runStart lev g →
    a.indices 179012=a.indices 114352 → frozen≤a.indices 179013 →
    OriginalCacheAt a.memory (cacheRunBase a) level side (physicalX p.n ref) (physicalW p.n ref) g → signCacheTop (cacheRunBase a) p.n m≤a.indices 31 →
    (∀ j<p.n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)) → a.memory (a.indices 179008)=sig.memory (nom side) →
    a.indices 179007+p.n≤a.indices 31 → a.indices 179008<a.indices 31 → a.indices 179013+2*p.n≤a.indices 31 →
    ∃ t f,execute (signUseCacheGroup side) t a=some f ∧ Halted (signUseCacheGroup side) f ∧ t≤signUsePrice p.n m b ∧
      (∀ i:Fin m,∀ part:Bool,f.memory (signPairAt (a.indices 179013) (signLabelInGroup level g i)+(if part then 1 else 0))=
        signReferenceSum sig nom side part (physicalX p.n ref) (physicalW p.n ref) level (signLabelInGroup level g i)) ∧
      (∀ x,(∀ i:Fin m,x≠signPairAt (a.indices 179013) (signLabelInGroup level g i) ∧ x≠signPairAt (a.indices 179013) (signLabelInGroup level g i)+1) →
        (x<a.indices 31 ∨ a.indices 31+2*m≤x) → f.memory x=a.memory x) ∧ f.indices 31=a.indices 31:=by
  intro level lev g m b src nword mword bword start tbl frozenDest stored live signs scaled rawLive nomLive destLive
  obtain ⟨z,cache,entries⟩:=stored
  let lab:=signOriginalLabel level (runStart lev g)
  have budget : (2*p.n)^4≤2^b:=observed_group_dimension p ready g
  have bound : ∀ i<m,∀ j<p.n,‖z i j‖≤signMatrixScale b side:=cached_entry_bounds obs flag side g z entries
  have adr (i : ℕ) : signLabelAddr a i=a.indices 114352+3*(runStart lev g+i)+1:=by unfold signLabelAddr;rw [start,tbl];ring
  have ij (i : ℕ) (hi : i<m) : runStart lev g+i<p.n:=(NLARootBatch.OccupiedGroups.column lev g ⟨i,hi⟩).isLt
  have lab' (i : Fin m) : lab i.val=(signLabelInGroup level g i).val:=original_label_in_group level g i
  have pair (i : Fin m) : signPairAddr a lab i.val=signPairAt (a.indices 179013) (signLabelInGroup level g i):=by unfold signPairAddr signPairAt;rw [lab']
  obtain ⟨t,f,go,hh,ct,words,frame,top⟩:=use_cached_signed_group a pc side sig raw nom sg z nword mword bword budget bound live cache signs scaled rawLive nomLive lab
    (by intro i hi;rw [adr,lab' ⟨i,hi⟩];exact (sorted_precision_fields level a.memory (a.indices 114352) src.rows ⟨_,ij i hi⟩).2.1)
    (by intro i hi;rw [adr];have tab:=src.table;have small:=ij i hi;omega)
    (by intro i hi;rw [lab' ⟨i,hi⟩];exact (signLabelInGroup level g ⟨i,hi⟩).isLt)
    (by intro i hi k hk ne;rw [lab' ⟨i,hi⟩,lab' ⟨k,hk⟩];exact sign_labels_distinct level g _ _ ne) destLive
  refine ⟨t,f,go,hh,ct,?_,?_,top⟩
  · intro i part;rw [←pair i,words _ i.isLt part]
    exact cached_sum_in_original_order level g side _ _ sig nom z entries i part
  · intro x none outside;apply frame x _ outside
    intro i hi;have h:=none ⟨i,hi⟩;simpa only [←pair] using h
end NLARootBatch.Packed
end
