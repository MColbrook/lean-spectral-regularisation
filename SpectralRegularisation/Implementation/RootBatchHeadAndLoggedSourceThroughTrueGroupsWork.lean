module

public import SpectralRegularisation.Implementation.RootBatchPreservedPhysicalGroupRefreshWork
public import SpectralRegularisation.Implementation.RootBatchRetainedDenseHeadAfterGroupWritesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.FinalQ
open NLARootBatch.TriangularPreparation NLARootBatch.Packed
open NLARootBatch.ExactHead NLARootBatch.Log.Pack NLARootBatch.FactoredPerturbation
theorem live_source_and_heads_after_refresh {p:Parameters}{A base:CMatrix p.n}{j r l k G K d:ℕ}{ref ready sel s:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)(matchW:D.W₀=physicalW p.n ref)
    (rwide:r≤k+1)(lwide:l≤k+1)(rsmall:r≤p.n)(lsmall:l≤p.n)(pc:s.pc=0)
    (order:s.indices 130800=p.n)(logAdr:s.indices 131202=G)(storedK:s.indices 107710=K)(scene:OrdinaryGrowingSource D k G s)(before:BasesBeforeLog p.n G s)(fuel:k≤K)
    (Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let levels:=orderedLevel lv
    let start:=recordBase p.n G (K+1)
    let finish:=start+4*(p.n*p.n)
    CachedReferenceFactors lv D.X₀ D.W₀ s Q R U V q raw →
    ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (s.indices 180013) s → SignGroupDirectory levels s →
    s.indices 120002+2*p.n*p.n≤start → s.indices 120003+2*p.n*p.n≤start → s.indices 120004+2*p.n≤start →
    finish≤s.indices 114003 → finish≤s.indices 114352 → finish≤s.indices 180013 → finish≤s.indices 183040 →
    finish≤s.indices 181212 → finish≤s.indices 181213 →
    s.indices 183049≤s.indices 187610 → (∀side,finish≤s.indices (trianglePort side) ∧ s.indices (trianglePort side)+2*(p.n*p.n)≤s.indices 183040) →
    ∃t f,execute retainedGroupRefresh t s=some f ∧ Halted retainedGroupRefresh f ∧
      t≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      ReachedGroupSources (p:=p) D finish ready f ∧ ReferenceFactorDirectory lv D.X₀ D.W₀ f Q R U V q raw ∧
      (∀side,tailAddress side f+21≤f.indices 183049) ∧ s.indices 31≤f.indices 31 ∧
      OrdinaryGrowingSource D k G f ∧ ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      (∀i∈retainedGroupKeys,f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      (∀i∈staticSweepPorts,i∉[178100,181212,181213] → f.indices i=s.indices i) ∧
      ∀x,x<s.indices 31 → (x<start ∨ finish≤x) → (x<s.indices 183040 ∨ s.indices 183049≤x) → f.memory x=s.memory x:=by
  intro lv levels start finish cert head dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL coreLo dense
  have num:NumeratorInputs D (s.indices 31) s:=⟨scene.ranks.1,scene.ranks.2,scene.live.q,scene.live.leftFactor,scene.stored.q,scene.stored.leftFactor⟩
  obtain ⟨t,f,run,done,clock,groups,factor,tail,up,hold,stable,words⟩:=
    protected_stage_and_both_groups obs flag D matchW rwide lwide rsmall lsmall pc order logAdr storedK num Q R U V q raw
      cert head.source dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL
  obtain ⟨Q0,R0,U0,V0,c0,v0,right,left,packed,ts,basis,unused,count,ord,src,nums,split,metaTable,high⟩:=groups
  have sz:recordBase p.n G (k+1)≤start:=Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have total:finish≤s.indices 31:=by have room:=scene.live.q;omega
  have bot(x:ℕ)(hx:x<start):f.memory x=s.memory x:=by
    have ss:start≤finish:=by dsimp [finish];omega
    exact words x ((hx.trans_le ss).trans_le total) (Or.inl hx) (Or.inl ((hx.trans_le ss).trans_le rightLow))
  have above:s.indices 183040≤s.indices 183049:=by
    have sep:=cert.separated
    have last:=cert.tailLives true
    change s.indices 183041=s.indices 183040+21*(s.indices 180012+1) at sep
    change s.indices 183041+21*s.indices 180012+21≤s.indices 183049 at last
    omega
  have saved(i:ℕ)(hi:i∈growingReferencePorts):f.indices i=s.indices i:=
    (hold i (by simp only [retainedGroupKeys,List.mem_append];tauto)).1
  have next:=scene.after_group_refresh before sz up bot saved nums (total.trans up) (hold 187610 (by decide)).1
    (fun x lo hx=>words x (hx.trans_le (by simpa [Nat.mul_assoc] using scene.live.f)) (Or.inr ((rightLow.trans above).trans (coreLo.trans lo))) (Or.inr (coreLo.trans lo)))
  have dg:f.indices 180013=s.indices 180013:=stable _ (by decide) (by decide)
  have top:s.indices 183040≤s.indices 31:=by
    have a:=cert.tailLives false
    have b:=cert.frontier
    change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at a
    change s.indices 183049≤s.indices 31 at b
    omega
  have hv:ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (s.indices 180013) f:=by
    apply head.after_group_refresh up (dg ▸ src) (saved _ (by decide)) (hold _ (by decide)).1
    · intro side;cases side <;> apply stable <;> decide
    · intro side x lo hx
      have dd:=dense side
      exact words x ((hx.trans_le dd.2).trans_le top) (Or.inr (dd.1.trans lo)) (Or.inl (hx.trans_le dd.2))
  exact ⟨t,f,run,done,clock,⟨Q0,R0,U0,V0,c0,v0,right,left,packed,ts,basis,unused,count,ord,src,nums,split,metaTable,high⟩,
    factor,tail,up,next,dg.symm ▸ hv,hold,stable,words⟩
end NLARootBatch.ReferenceStarter
end
