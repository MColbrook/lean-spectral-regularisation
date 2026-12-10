module

public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

theorem build_spatial_levels (n d T:ℕ) (x:Fin (n-d)→ℂ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=n) (cut:a.indices 185150=d) (depth:a.indices 190302=T) (count:a.indices 180012=T+1)
    (one:a.registers 190368=1) (room:a.indices 190340+(n-d)*pathSize T≤a.indices 31)
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let B:=a.indices 31
    let W:=levelStorageWords (n-d)
    ∃ t f,execute (countedGroups spatialRound) t a=some f ∧ Halted (countedGroups spatialRound) f ∧
      t≤(T+1)*(200*(n-d+1)*(Nat.clog 2 (n-d+1)+1)+14)+4 ∧ f.indices 31=B+(T+1)*W ∧
      (∀ h,h≤T → StoredSpatialLevel x h (B+h*W) f.memory) ∧
      (∀ z,z<B ∨ B+(T+1)*W≤z → f.memory z=a.memory z) ∧
      (∀ k,spatialRoundIndexKept k → f.indices k=a.indices k) ∧ ∀ k,spatialRoundRealKept k → f.registers k=a.registers k:=by
  intro B W
  let P:=a.indices 190340
  let cost:=200*(n-d+1)*(Nat.clog 2 (n-d+1)+1)+12
  have idx(k:ℕ)(q:k≠181220)(r:k≠183048):(groupStart a).indices k=a.indices k:=by
    simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,q,r]
  have init:SpatialPrefix x T B P a 0 (groupStart a):=by
    refine ⟨?_,(idx _ (by decide) (by decide)).trans dim,(idx _ (by decide) (by decide)).trans cut,
      (idx _ (by decide) (by decide)).trans depth,idx _ (by decide) (by decide),?_,?_,?_,?_,?_⟩
    · simp [B,idx]
    · change a.registers 190368=(2:ℝ)^0;simp [one]
    · intro h lt;omega
    · intros;rfl
    · intro k h;have o:=h.2;simp at o;exact idx k (by tauto) (by tauto)
    · intros;rfl
  obtain ⟨times,last,_,_,_,fin,ex,stop,budget⟩:=execute_counted_groups spatialRound (T+1)
    (SpatialPrefix x T B P a) (fun _=>cost) (spatial_round_step x T B P a room paths) a pc count init
  have sum:times.sum≤(T+1)*cost:=by simpa using budget
  refine ⟨_,_,ex,stop,?_,fin.frontier,fun h le=>fin.previous h (by omega),fin.outside,fin.ix,fin.rx⟩
  change times.sum+2*(T+1)+4≤_
  change times.sum≤(T+1)*(200*(n-d+1)*(Nat.clog 2 (n-d+1)+1)+12) at sum
  nlinarith
end NLARootBatch.MomentGeometry
end
