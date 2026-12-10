module

public import SpectralRegularisation.Implementation.RootBatchKeepRecurrentSourceControlsWork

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
theorem protected_stage_and_both_groups {p:Parameters}{A base:CMatrix p.n}{j r l k G K F:ℕ}{ref ready sel s:MachineState}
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
    ∃t f,execute retainedGroupRefresh t s=some f ∧ Halted retainedGroupRefresh f ∧
      t≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      ReachedGroupSources (p:=p) D finish ready f ∧ ReferenceFactorDirectory lv D.X₀ D.W₀ f Q R U V q raw ∧
      (∀side,tailAddress side f+21≤f.indices 183049) ∧ s.indices 31≤f.indices 31 ∧
      (∀i∈retainedGroupKeys,f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      (∀i∈staticSweepPorts,i∉[178100,181212,181213] → f.indices i=s.indices i) ∧
      ∀x,x<s.indices 31 → (x<start ∨ finish≤x) → (x<s.indices 183040 ∨ s.indices 183049≤x) → f.memory x=s.memory x:=by
  intro lv levels start finish cert view dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL
  obtain ⟨t,b,run,done,bill,reached,factor,tail,up,stable,words⟩:=
    refresh_preserves_other_arrays obs flag D matchW rwide lwide rsmall lsmall pc order logAdr storedK num Q R U V q raw
      cert view dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL
  obtain ⟨f,go,hf,mem,ports,fact,cache⟩:=protect_recurrent_group_inputs pc run done stable
  have front:=ports 31 (by decide)
  have root:∀i∈factorAddressPorts,f.indices i=b.indices i:=fun i hi=>fact i (List.mem_append.mpr (Or.inl hi))
  have sw:∀i∈staticSweepPorts,f.indices i=b.indices i:=fun i hi=>fact i (List.mem_append.mpr (Or.inr hi))
  have addr(side:Bool):tailAddress side f=tailAddress side b:=by
    unfold tailAddress;cases side <;> simp [descriptorArenaPort,ports 183040 (by decide),ports 183041 (by decide),ports 180012 (by decide)]
  refine ⟨_,f,go,hf,by omega,reached.after_guard mem ports,
    factor.update_words root front.ge (fun _ _ _=>congrFun mem _),?_,up.trans_eq front.symm,cache,?_,?_⟩
  · intro side;rw [addr,ports 183049 (by decide)];exact tail side
  · intro i hi hs;exact (sw _ hi).trans (stable i hi hs)
  · intro x hx hs hr;exact (congrFun mem x).trans (words x hx hs hr)
end NLARootBatch.ReferenceStarter
end
