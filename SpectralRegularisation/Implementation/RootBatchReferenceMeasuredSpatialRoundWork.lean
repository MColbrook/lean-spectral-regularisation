module

public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialRoundControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def spatialRoundIndexKept (k:ℕ):Prop := spatialBuildKeeps k ∧
  k∉[190470,190471,190472,190473,190345,180012,181220,183048]
def spatialRoundRealKept (k:ℕ):Prop := 6≤k ∧ (k<190347 ∨ 190349<k) ∧ k∉[190371,190374,190375,190460,190368]
instance (k:ℕ):Decidable (spatialBuildKeeps k):=by unfold spatialBuildKeeps;infer_instance
instance (k:ℕ):Decidable (spatialRoundIndexKept k):=by unfold spatialRoundIndexKept;infer_instance
instance (k:ℕ):Decidable (spatialRoundRealKept k):=by unfold spatialRoundRealKept;infer_instance
theorem run_spatial_round (n d T j:ℕ) (x:Fin (n-d)→ℂ) (a:MachineState) (atJ:AtGroup (T+1) j a)
    (dim:a.indices 180000=n) (cut:a.indices 185150=d) (depth:a.indices 190302=T)
    (radix:a.registers 190368=(2:ℝ)^j) (fit:j≤T)
    (bound:a.indices 190340+(n-d)*pathSize T≤a.indices 31) (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    ∃ t f,execute spatialRound t a=some f ∧ Halted spatialRound f ∧
      f.indices 181220=j ∧ f.indices 180012=T+1 ∧ f.indices 183048=1 ∧
      t≤200*(n-d+1)*(Nat.clog 2 (n-d+1)+1)+12 ∧ f.indices 31=a.indices 31+levelStorageWords (n-d) ∧
      f.registers 190368=(2:ℝ)^(j+1) ∧ StoredSpatialLevel x j (a.indices 31) f.memory ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+levelStorageWords (n-d)≤z → f.memory z=a.memory z) ∧
      (∀ k,spatialRoundIndexKept k → f.indices k=a.indices k) ∧ ∀ k,spatialRoundRealKept k → f.registers k=a.registers k:=by
  obtain ⟨init,halt,_⟩:=program_correct saveOuterLevel a atJ.pc
  let b:={run saveOuterLevel a with pc:=0}
  obtain ⟨counter,ordinal,one,zero,original,bm,br,bi⟩:=save_outer_level a
  have radius:b.registers 190368=(2:ℝ)^j:=(congrFun br _).trans radix
  have bp:b.indices 190340=a.indices 190340:=bi 190340 (by decide)
  have front:b.indices 31=a.indices 31:=bi 31 (by decide)
  have bmem:b.memory=a.memory:=bm
  obtain ⟨u,g,step,hg,time,top,table,free,gi,gr⟩:=build_one_spatial_level n d T j x b rfl
    ((bi 180000 (by decide)).trans dim) ((bi 185150 (by decide)).trans cut) ((bi 190302 (by decide)).trans depth)
    (original.trans atJ.number) radius fit (by rw [bp,front];exact bound) (by rw [bp,bmem];exact paths)
  let c:={g with pc:=0}
  obtain ⟨f,finish,hf,lc,li,lu,twice,fm,fi,fr⟩:=finish_outer_level c rfl ((gi 190473 (by decide)).trans zero)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init halt (execute_sequence _ _ _ _ _ _ _ step hg finish),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    li.trans ((gi 190471 (by decide)).trans (ordinal.trans atJ.number)),
    lc.trans ((gi 190470 (by decide)).trans (counter.trans atJ.count)),
    lu.trans ((gi 190472 (by decide)).trans (one.trans atJ.one)),?_,?_,?_,?_,?_,?_,?_⟩
  · change 5+1+(u+1+5)≤_;omega
  · change f.indices 31=_;rw [fi 31 (by decide)];change g.indices 31=_;rw [top,front]
  · change f.registers 190368=_;rw [twice]
    change g.registers 190368*2=_;rw [gr 190368 (by decide) (by decide) (by decide),radius,pow_succ]
  · change StoredSpatialLevel x j _ f.memory;rw [fm]
    change StoredSpatialLevel x j _ g.memory;rw [←front];exact table
  · intro y out
    change f.memory y=_;rw [fm];change g.memory y=_
    exact (free y (by rw [front];exact out)).trans (congrFun bmem _)
  · intro k ok;obtain ⟨inner,others⟩:=ok;simp at others
    exact (fi k (by simp;tauto)).trans ((gi k inner).trans (bi k (by simp;tauto)))
  · intro k ok;obtain ⟨lo,hi,out⟩:=ok;simp at out
    exact (fr k (by tauto)).trans ((gr k lo hi (by simp;tauto)).trans (congrFun br k))
end NLARootBatch.MomentGeometry
end
