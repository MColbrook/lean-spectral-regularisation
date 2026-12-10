module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothOccupiedRWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSingleOccupiedRSweepArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRDirectoryMetadataFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInstallOccupiedRWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.GroupDriver NLARootBatch.ReferenceTransport
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLABalancedRecoveryStageSequence

theorem install_both_occupied_r_with_arena {n : ℕ} (levels : Fin n→ℕ) (R : Bool→ℕ→ℕ→ℂ) (a : MachineState)
    (pc : a.pc=0) (count : a.indices 180012=groupCount levels)
    (ready : ∀ side,RDirectoryReady levels side (R side) a)
    (apart : a.indices (descriptorArenaPort false)+21*groupCount levels≤a.indices (descriptorArenaPort true)) :
    let N:=groupCount levels
    let bound:=∑ j∈Finset.range N,actualRPrice levels j
    ∃ (u v : ℕ) (mid f : MachineState),
      execute (countedGroups (constructOccupiedR false)) u a=some mid ∧
      execute bothOccupiedR (u+1+v) a=some f ∧ Halted bothOccupiedR f ∧
      u≤bound+2*N+4 ∧ v≤bound+2*N+4 ∧ f.indices 31≤a.indices 31+2*(N*(10*(n+1)^2)) ∧ a.indices 31≤f.indices 31 ∧
      (∀ side (g : Fin N),cachedR levels (R side) g (a.indices 183049) (f.indices 31)
        (a.indices (descriptorArenaPort side)) f.memory) ∧
      (∀ k,RKept k → f.indices k=a.indices k) ∧ (∀ k,178207≤k → f.registers k=a.registers k) ∧
      (∀ x,x<a.indices 31 →
        (∀ side:Bool,x<a.indices (descriptorArenaPort side) ∨ a.indices (descriptorArenaPort side)+21*N≤x) →
        f.memory x=a.memory x) := by
  intro N bound
  obtain ⟨ts,lastR,_,_,runR,haltR,_,countR,areaR,stateR,dataR,priceR⟩:=
    install_all_occupied_r_with_arena levels false (R false) a pc count (ready false)
  let mid:=countedExit (constructOccupiedR false) lastR
  let entry:MachineState:={mid with pc:=0}
  have ports (k : ℕ) (hk : k∈[180013,183040,183041,183030,183031,183049]) : entry.indices k=a.indices k:=by
    apply stateR.indices k;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold RKept <;> decide
  have base:=ports (descriptorArenaPort true) (by decide)
  have floor:=ports 183049 (by decide)
  have readyL : RDirectoryReady levels true (R true) entry:=by
    apply (ready true).transport_from_metadata (f:=entry) (stateR.ready.dimension.trans (ready true).dimension.symm) ports stateR.growth
    · intro x hx;apply stateR.frame x ?_ (Or.inl (hx.trans_le (ready false).metadataLow))
      have live:=(ready false).floorLive;have range:=(ready false).recordLow;have low:=(ready false).metadataLow;omega
    · intro x hi within;apply stateR.frame x within (Or.inr ?_);have low:=(ready false).recordLow;omega
  obtain ⟨xs,lastL,_,_,runL,haltL,_,_,areaL,stateL,dataL,priceL⟩:=install_all_occupied_r_with_arena levels true (R true) entry rfl countR readyL
  let out:=countedExit (constructOccupiedR true) lastL
  have both:=execute_sequence _ _ _ _ _ _ _ runR haltR runL
  have stop:=halted_sequence (countedGroups (constructOccupiedR false)) (countedGroups (constructOccupiedR true)) out haltL
  have limit:=(ready true).recordLow
  refine ⟨_,_,mid,_,runR,both,stop,Nat.add_le_add_right (Nat.add_le_add_right priceR _) _,
    Nat.add_le_add_right (Nat.add_le_add_right priceL _) _,show (countedExit (constructOccupiedR true) lastL).indices 31≤_ by change (countedExit (constructOccupiedR true) lastL).indices 31≤mid.indices 31+_ at areaL;change mid.indices 31≤_ at areaR;dsimp only [N];omega,stateR.growth.trans stateL.growth,?_,?_,?_,?_⟩
  · intro side k;cases side
    · obtain ⟨cols,bias,cert⟩:=dataR k
      refine ⟨cols,bias,cert.transport stateL.growth ?_ ?_⟩
      · intro i hi;have lim:=k.isLt
        apply stateL.frame _ ?_ (Or.inl ?_)
        · have high:=(ready false).floorLive;have cap:a.indices 31≤mid.indices 31:=stateR.growth
          have below:=cert.recordLow;change _<mid.indices 31;omega
        · rw [base];omega
      · intro x hi cap;apply stateL.frame x cap (Or.inr ?_);rw [base];omega
    · change cachedR levels _ k _ (out.indices 31) _ out.memory
      rw [←base,←floor];exact dataL k
  · intro k h;exact (stateL.indices k h).trans (stateR.indices k h)
  · intro k h;exact (stateL.reals k h).trans (stateR.reals k h)
  · intro x hx safe
    exact (stateL.frame x (hx.trans_le stateR.growth) (by rw [base];exact safe true)).trans (stateR.frame x hx (safe false))
end NLARootBatch.TriangularPreparation
end
