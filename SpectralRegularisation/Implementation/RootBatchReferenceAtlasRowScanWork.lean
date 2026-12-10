module

public import SpectralRegularisation.Implementation.RootBatchReferenceVisitStoredTaylorTicketWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
def scanAtlasRows (side:Bool):=Scan.code 192461 192462 (visitAtlasTicket side)
structure AtlasRowScene (N:ℕ) where
  ptr:ℕ
  arena:ℕ
  fee:ℕ→ℕ
  touched:ℕ→ℕ→Prop
  hit:ℕ→(ℕ→ℝ)→Prop
  stable:∀ j,∀ {u v:ℕ→ℝ},(∀ z,touched j z → v z=u z) → hit j u → hit j v
  disjoint:∀ i,i<N → ∀ j,j<N → i≠j → ∀ z,touched i z → ¬touched j z
  bounded:∀ j,j<N → ∀ z,touched j z → z<arena
structure AtlasRowPrefix {N:ℕ}(c:AtlasRowScene N)(a:MachineState)(o:ℕ)(g:MachineState):Prop where
  cursor:g.indices 192460=c.ptr+2*o
  grows:a.indices 31≤g.indices 31
  ix:∀ j,visitTicketKept j → g.indices j=a.indices j
  freeze:∀ z,z<a.indices 192100 → g.memory z=a.memory z
  outside:∀ z,z<a.indices 31 → (∀ i,i<o → ¬c.touched i z) → g.memory z=a.memory z
  earlier:∀ i,i<o → c.hit i g.memory
theorem run_atlas_rows {N:ℕ}(side:Bool)(c:AtlasRowScene N)(a:MachineState)
    (start:a.indices 192461=0)(height:a.indices 192462=N)(cursor:a.indices 192460=c.ptr)
    (old:a.indices 192100≤a.indices 31)(fits:c.arena≤a.indices 31)
    (one:∀ j,j<N → ∀ g:MachineState,g.indices 192461=j → g.indices 192462=N → AtlasRowPrefix c a j g →
      ∃ t f,execute (visitAtlasTicket side) t {g with pc:=0}=some f ∧ Halted (visitAtlasTicket side) f ∧
        t≤c.fee j ∧ f.indices 192460=g.indices 192460+2 ∧ f.indices 192461=j+1 ∧ g.indices 31≤f.indices 31 ∧
        (∀ z,visitTicketKept z → f.indices z=g.indices z) ∧
        (∀ z,z<g.indices 31 → z<a.indices 192100 → f.memory z=g.memory z) ∧
        (∀ z,z<g.indices 31 → ¬c.touched j z → f.memory z=g.memory z) ∧ c.hit j f.memory):
    ∃ t f,execute (scanAtlasRows side) t {a with pc:=0}=some f ∧ Halted (scanAtlasRows side) f ∧
      t≤(∑j∈Finset.range N,(c.fee j+2))+1 ∧ AtlasRowPrefix c a N f ∧ f.indices 192461=N ∧ f.indices 192462=N:=by
  let inv:=AtlasRowPrefix c a
  have initial:inv 0 a:=⟨by simpa using cursor,le_rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,by intro j lt;omega⟩
  have next(j:ℕ)(g:MachineState)(lt:j<N)(v:inv j g)(cur:g.indices 192461=j)(num:g.indices 192462=N):
      ∃ t f,execute (visitAtlasTicket side) t {g with pc:=0}=some f ∧ Halted (visitAtlasTicket side) f ∧ t≤c.fee j ∧
        inv (j+1) f ∧ f.indices 192461=j+1 ∧ f.indices 192462=N:=by
    obtain ⟨t,f,go,hf,fee,ptr,bump,grow,ix,mem,rest,hit⟩:=one j lt g cur num v
    exact ⟨t,f,go,hf,fee,⟨by rw [ptr,v.cursor];omega,v.grows.trans grow,
      fun z keep=>(ix z keep).trans (v.ix z keep),
      fun z low=>(mem z ((low.trans_le old).trans_le v.grows) low).trans (v.freeze z low),
      fun z low protect=>(rest z (low.trans_le v.grows) (protect j (by omega))).trans
        (v.outside z low (fun i before=>protect i (by omega))),
      fun i il=>by
        by_cases now:i=j
        · simpa only [now] using hit
        · have prev:i<j:=by omega
          apply c.stable i _ (v.earlier i prev)
          intro z touched
          exact rest z (((c.bounded i (by omega) z touched).trans_le fits).trans_le v.grows)
            (c.disjoint i (by omega) j lt now z touched)⟩,bump,(ix _ (by decide +kernel)).trans num⟩
  obtain ⟨t,f,go,hf,fee,v,idx,sz⟩:=scan_by_local_price 192461 192462 N (visitAtlasTicket side) inv c.fee next a initial start height
  exact ⟨t,_,go,hf,fee,⟨v.cursor,v.grows,v.ix,v.freeze,v.outside,v.earlier⟩,idx,sz⟩
end NLARootBatch.MomentGeometry
end
