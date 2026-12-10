module

public import SpectralRegularisation.Implementation.RootBatchRankSourceAndDirectoryGuardWork
public import SpectralRegularisation.Implementation.RootBatchQRSignRetainOriginalCachesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignFramePhaseCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter
 NLARootBatch.Proxy
def libraryPorts (ports:List ℕ):List ℕ:=((ports.erase 130802).erase 194050).erase 194025
theorem OriginalReferenceCaches.after_real_commit {n F:ℕ}{lv:Fin n→ℕ}{X W:CMatrix n}{v:Fin n→ℂ}{s f:MachineState}
    (c:OriginalReferenceCaches s lv X W v F)(view:SourceView n lv X W v F f)(dim:f.indices 180000=n)
    (addr:s.indices 180013+5*groupCount (orderedLevel lv)≤s.indices 183040)
    (fresh:∀side,s.indices 183049≤s.indices (referenceSignCachePort side))
    (ports:∀i∈libraryPorts sourceToAtlasPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i)(up:s.indices 31≤f.indices 31)
    (dir:∀x,s.indices 180013≤x → x<s.indices 183040 → f.memory x=s.memory x)
    (tail:∀x,s.indices 183049≤x → x<s.indices 31 → f.memory x=s.memory x):
    OriginalReferenceCaches f lv X W v F:=by
  have count:= (ports 180012 (by decide)).1
  have p:= (ports 180013 (by decide)).1
  refine ⟨dim,count.trans c.count,view,?_,?_,?_⟩
  · rw [p];exact c.dir_live.trans up
  · intro g;rw [p];obtain ⟨a,b,c0,d,e⟩:=c.directory g
    have hg:=g.isLt
    exact ⟨(dir _ (by omega) (by omega)).trans a,(dir _ (by omega) (by omega)).trans b,
      (dir _ (by omega) (by omega)).trans c0,(dir _ (by omega) (by omega)).trans d,(dir _ (by omega) (by omega)).trans e⟩
  · intro side g b
    have cp: f.indices (referenceSignCachePort side)=s.indices (referenceSignCachePort side):=(ports _ (by cases side <;> decide)).1
    have e:b=signGroupArena (s.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel lv) g):=by dsimp [b];rw [cp]
    rw [e];obtain ⟨cache,lim⟩:=c.bank side g
    refine ⟨cache.retain ?_,lim.trans up⟩
    intro x lo hi
    have start:=fresh side
    unfold signGroupArena at lo
    exact tail x (by omega) (hi.trans_le lim)
theorem StoredPenaltyPlanes.after_real_commit {n bits:ℕ}{H:ℤ}{M:Bool→ℕ→ℕ→ℤ}{s f:MachineState}
    (c:StoredPenaltyPlanes n bits H M s)(up:s.indices 31≤f.indices 31)
    (fresh:∀side,s.indices 183049≤s.indices (colSlot side) ∧ s.indices 183049≤s.indices (biasSlot side))
    (ports:∀i∈libraryPorts sourceToAtlasPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i)
    (tail:∀x,s.indices 183049≤x → x<s.indices 31 → f.memory x=s.memory x):StoredPenaltyPlanes n bits H M f:=by
  have cp(side):f.indices (colSlot side)=s.indices (colSlot side):=(ports _ (by cases side <;> decide)).1
  have bp(side):f.indices (biasSlot side)=s.indices (biasSlot side):=(ports _ (by cases side <;> decide)).1
  refine ⟨(ports _ (by decide)).1.trans c.dim,(ports _ (by decide)).1.trans c.kb,(ports _ (by decide)).2.trans c.bias,
    (ports _ (by decide)).2.trans c.radix,(ports _ (by decide)).2.trans c.width,?_,?_,?_⟩
  · intro side;rw [cp,bp]
    have R:=c.tables side
    obtain ⟨lo,lo'⟩:=fresh side
    have c0:=c.cols side
    have b0:=c.biases side
    exact ⟨fun j hj=>(tail _ (by omega) (by omega)).trans (R.columns j hj),fun i hi=>(tail _ (by omega) (by omega)).trans (R.biases i hi)⟩
  · intro side;rw [cp];exact (c.cols side).trans up
  · intro side;rw [bp];exact (c.biases side).trans up
end NLARootBatch.Packed
end
