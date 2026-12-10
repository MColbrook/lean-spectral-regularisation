module

public import SpectralRegularisation.Implementation.RootBatchRecurrentThinPricedPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFactorsThroughRefreshWork
public import SpectralRegularisation.Implementation.RootBatchPersistentSignGroupDirectoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision
 NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAIndividualReferenceSelector
 NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLARootBatch.FinalQ
 NLARootBatch.MomentConstruction NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator InnerProduct
theorem priced_current_group_sources {p:Parameters}{A base:CMatrix p.n}{j r l G k:ℕ}{c ready sel a:MachineState}
    (obs:RoundObservation p A base j c ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)(mw:D.W₀=physicalW p.n c)
    (rbound:numeratorWidth false r l≤k+1)(lbound:numeratorWidth true r l≤k+1)(pc:a.pc=0)(Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    ReferenceFactorDirectory levels D.X₀ D.W₀ a Q R U V q raw →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals (a.indices 180013) a →
    SignGroupDirectory lev a → NumeratorInputs D G a → G≤a.indices 183040 →
    ∃u v f,execute bothThinSweeps (u+1+v) a=some f ∧ Halted bothThinSweeps f ∧
      u+1+v≤8000013*p.n*(p.L+1)*(k+2)^2 ∧
      ReachedGroupSources (p:=p) D G ready f ∧ ReferenceFactorDirectory levels D.X₀ D.W₀ f Q R U V q raw ∧
      (∀side,tailAddress side f+21≤f.indices 183049) ∧ a.indices 31≤f.indices 31 ∧ (∀i∈staticSweepPorts,f.indices i=a.indices i) ∧
      (∀x,x<a.indices 31 → (∀(side:Bool)(g:Fin N) i,isThinOffset i → x≠(if side then a.indices 183041 else a.indices 183040)+21*g.val+i) → f.memory x=a.memory x):=by
  intro levels lev N keep view dir num gl
  have count:a.indices 180012=N:=keep.count
  have order:a.indices 183040+21*N≤a.indices 183041:=by have h:=keep.separated;omega
  have ll:=keep.tailLives true
  change a.indices 183041+21*a.indices 180012+21≤a.indices 183049 at ll
  have left:a.indices 183041+21*N≤a.indices 183049:=by omega
  have ng:N≤p.n:=count_le_dimension lev
  have baseOrder:a.indices 180013+5*N≤a.indices 183040:=by have h:=keep.metadata;omega
  have small:a.indices 180013≤a.indices 183040:=by omega
  obtain ⟨u,v,_,f,_,_,go,hf,ct,up,ports,thin,old⟩:=
    priced_recurrent_thin_both_ports obs flag D mw rbound lbound a pc keep.dimension count small gl baseOrder order left keep.frontier view num dir.rows
  have stored:=keep.thin_frame ports up old
  have pre(x:ℕ)(hx:x<a.indices 183040):f.memory x=a.memory x:=by
    apply old x (hx.trans_le (by have fin:=keep.frontier;omega))
    intro side g i hi;cases side <;> simp <;> omega
  have dirNew:=ports 180013 (by decide)
  have ptr(side:Bool):f.indices (descriptorArenaPort side)=a.indices (descriptorArenaPort side):=ports _ (by cases side <;> decide)
  have moved:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (f.indices 180013) f:=by
    rw [dirNew];apply view.transport (view.live.trans up) (fun i hi=>pre _ (hi.trans_le small))
    intro i hi;apply ports;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have data:NumeratorInputs D G f:=num.transport (fun i hi=>pre _ (hi.trans_le gl)) (fun i hi=>ports _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide))
  refine ⟨u,v,f,go,hf,ct,?_,stored,stored.tailLives,up,ports,old⟩
  refine ⟨Q,R,U,V,q,raw,stored.right,stored.left,?_,stored.tails,stored.basis,stored.unused,stored.count,stored.dimension,
    moved,data,stored.separated,stored.metadata,stored.frontier⟩
  intro side g;refine ⟨stored.panels side g,?_⟩
  rw [ptr,ports 183049 (by decide)];cases side <;> exact thin _ g
end NLARootBatch.ReferenceStarter
end
