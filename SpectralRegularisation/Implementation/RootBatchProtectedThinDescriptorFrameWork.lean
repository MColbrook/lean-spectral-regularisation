module

public import SpectralRegularisation.Implementation.RootBatchStagedThinDescriptorFrameWork
public import SpectralRegularisation.Implementation.RootBatchPreservedPhysicalGroupRefreshWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.FinalQ
theorem protected_thin_descriptor_frame {p:Parameters}{A base:CMatrix p.n}{j r l k G K F:ℕ}{ref ready sel s:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)(matchW:D.W₀=physicalW p.n ref)
    (rwide:r≤k+1)(lwide:l≤k+1)(rsmall:r≤p.n)(lsmall:l≤p.n)(pc:s.pc=0)
    (order:s.indices 130800=p.n)(logAdr:s.indices 131202=G)(storedK:s.indices 107710=K)(num:NumeratorInputs D F s)
    (Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let levels:=orderedLevel lv
    let start:=recordBase p.n G (K+1)
    let finish:=start+4*(p.n*p.n)
    CachedReferenceFactors lv D.X₀ D.W₀ s Q R U V q raw →
    SourceView p.n lv D.X₀ D.W₀ D.eigenvals (s.indices 180013) s → SignGroupDirectory levels s →
    s.indices 120002+2*p.n*p.n≤start → s.indices 120003+2*p.n*p.n≤start → s.indices 120004+2*p.n≤start →
    finish≤s.indices 114003 → finish≤s.indices 114352 → finish≤s.indices 180013 → finish≤s.indices 183040 →
    finish≤s.indices 181212 → finish≤s.indices 181213 →
    ∀{t b},execute retainedGroupRefresh t s=some b → Halted retainedGroupRefresh b →
    ∀ x,s.indices 183040≤x → x<s.indices 31 →
      (∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → b.memory x=s.memory x:=by
  intro lv levels start finish cert view dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL total target trace hh x lo hx outside
  obtain ⟨t,b,run,done,_,_,_,_,_,stable,_⟩:=refresh_preserves_other_arrays obs flag D matchW rwide lwide rsmall lsmall pc order logAdr storedK num Q R U V q raw
    cert view dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL
  obtain ⟨f,go,hf,mem,_,_,_⟩:=protect_recurrent_group_inputs pc run done stable
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ trace go hh hf).2
  rw [eq,mem]
  exact staged_thin_descriptor_frame obs flag D matchW rwide lwide rsmall lsmall pc order logAdr storedK num Q R U V q raw
    cert view dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL run done x lo hx outside
end NLARootBatch.ReferenceStarter
end
