module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLevelsFromPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourceControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
/-- Strengthened path and register postconditions for the previously checked levels_from_poles program. -/
theorem levels_from_poles_with_paths {n d T:ℕ}(x:Fin (n-d)→ℂ)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(depth:a.indices 190302=T)(span:a.indices 181231+2*(n-d)≤a.indices 31)
    (poles:∀i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices 181231) i.val=x i)(norm:∀i,‖x i‖≤2):
    let B:=a.indices 31+(n-d)*pathSize T
    ∃t f,execute levelsFromPoles t a=some f ∧ Halted levelsFromPoles f ∧ t≤pathLevelClock (n-d) T ∧
      f.indices 31=B+(T+1)*levelStorageWords (n-d) ∧ f.indices 190490=n-d ∧ f.indices 190491=B ∧
      (∀h,h≤T → StoredSpatialLevel x h (B+h*levelStorageWords (n-d)) f.memory) ∧
      (∀z,z<a.indices 31 → f.memory z=a.memory z) ∧
      (∀i∈spatialSourcePorts,f.indices i=a.indices i) ∧ (∀i∈[187464,187465,187466],f.registers i=a.registers i) ∧ f.indices 190340=a.indices 31 ∧
      (∀i,PathWords x T (a.indices 31) f.memory i):=by
  intro B
  obtain ⟨u,g,paths,hg,time,ptr,top,words,old,_,_,_,_,reg⟩:=stored_suffix_paths x a pc dim cut depth span poles norm
  let g0:MachineState:={g with pc:=0}
  have ix:=path_source_controls paths
  have bound:g0.indices 190340+(n-d)*pathSize T≤g0.indices 31:=by
    change g.indices 190340+_≤g.indices 31;rw [ptr,top]
  obtain ⟨v,f,levels,hf,cost,front,k,begin,stored,keep,fi,re⟩:=materialize_spatial_levels n d T x g0 rfl
    ((ix _ (by decide)).trans dim) ((ix _ (by decide)).trans cut) ((ix _ (by decide)).trans depth) bound
    (by change ∀i,PathWords x T (g.indices 190340) g.memory i;rw [ptr];exact words)
  have start:g0.indices 31=B:=top
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ paths hg levels,halted_sequence _ _ _ hf,?_,?_,k,begin.trans start,?_,?_,?_,?_,?_,?_⟩
  · change u+1+v≤pathLevelClock (n-d) T;unfold pathLevelClock;omega
  · exact front.trans (congrArg (fun q=>q+(T+1)*levelStorageWords (n-d)) start)
  · intro h hl;rw [←start];exact stored h hl
  · intro z zh;have lo:z<g0.indices 31:=zh.trans_le (by change a.indices 31≤g.indices 31;rw [top];exact Nat.le_add_right _ _)
    exact (keep _ (Or.inl lo)).trans (old _ (Or.inl zh))
  · intro i hi;exact ((level_source_controls levels) i hi).trans (ix i hi)
  · intro i hi
    have facts:∀i∈[187464,187465,187466],spatialRoundRealKept i ∧ i<190300:=by decide +kernel
    obtain ⟨ok,lt⟩:=facts i hi;exact (re i ok).trans (reg i (Or.inl lt))
  · exact (fi _ (by decide) (by decide)).trans ptr
  · have v:=NLARootBatch.MomentGeometry.path_from_prefix x T (a.indices 31) (g.indices 31) g.memory f.memory top.ge (fun i h=>keep i (Or.inl h)) words
    exact v
end NLARootBatch.MomentConstruction
end
