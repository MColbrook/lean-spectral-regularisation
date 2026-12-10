module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualRGroupStepWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStoredOccupiedRArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRGroupInvariantWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.GroupDriver NLARootBatch.ReferenceTransport
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem actual_r_step_with_arena {n : ℕ} (levels : Fin n→ℕ) (left : Bool) (R : ℕ→ℕ→ℂ) (anchor : MachineState) :
    StepContract (constructOccupiedR left) (groupCount levels) (fun j s=>RGroupState levels left R anchor j s ∧ s.indices 31≤anchor.indices 31+j*(10*(n+1)^2)) (actualRPrice levels) := by
  intro j hj s current budget
  obtain ⟨state,oldArea⟩:=budget
  let g : Fin (groupCount levels):=⟨j,hj⟩
  obtain ⟨t,f,cols,bias,run,halt,price,data,area,grow,old,high,real⟩:=construct_occupied_r_with_arena levels g left R s
    current.pc (state.ready.at_group g current.number)
  have ports (k : ℕ) (hk : k∈[180013,183040,183041,183030,183031,183049]) : f.indices k=s.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> apply high <;> decide
  have floor:=state.indices 183049 (by unfold RKept;decide)
  have arena:=state.indices (descriptorArenaPort left) (by cases left <;> unfold RKept <;> decide)
  have low:=state.ready.recordLow
  have live:=state.ready.floorLive
  have after (x : ℕ) (lo : s.indices 183049≤x) (within : x<s.indices 31) : f.memory x=s.memory x:=by
    apply old x within (Or.inr ?_)
    change s.indices (descriptorArenaPort left)+21*j+21≤x;omega
  have before (x : ℕ) (within : x<s.indices (descriptorArenaPort left)) : f.memory x=s.memory x:=by
    apply old x (by omega) (Or.inl ?_)
    change x<s.indices (descriptorArenaPort left)+21*j;omega
  have ready:=state.ready.transport (occupied_r_body_keeps_dimension left run) ports grow before after
  have safe (k : ℕ) (hk : RKept k) : f.indices k=s.indices k:=by
    apply high k hk.1
    have hn:=hk.2;simp [rMutableIndices] at hn ⊢;tauto
  have next : RGroupState levels left R anchor (j+1) f:=by
    refine ⟨ready,state.growth.trans grow,(fun k hk=>(safe k hk).trans (state.indices k hk)),
      (fun k hi=>(real k hi).trans (state.reals k hi)),?_,?_⟩
    · intro x hx outside
      apply (old x (hx.trans_le state.growth) ?_).trans (state.frame x hx outside)
      rw [arena];change x<anchor.indices (descriptorArenaPort left)+21*j ∨ anchor.indices (descriptorArenaPort left)+21*j+21≤x
      omega
    · intro k small
      by_cases same : k=g
      · subst k;exact ⟨cols,bias,by rw [←floor,←arena];exact data⟩
      · have ne : k.val≠j:=fun eq=>same (Fin.ext eq)
        have prior : k.val<j:=by omega
        obtain ⟨ck,bk,cert⟩:=state.prior k prior
        refine ⟨ck,bk,cert.transport grow ?_ ?_⟩
        · intro i bound
          apply old _ ?_ (Or.inl ?_)
          · rw [←arena];have cap:=k.isLt;omega
          · rw [arena];change _<anchor.indices (descriptorArenaPort left)+21*j;omega
        · intro x here cap;exact after x (floor ▸ here) cap
  have advanced:=next.same_data (f:=NLARootBatch.GroupDriver.afterGroup f) rfl rfl (fun k hk _=>after_group_index_frame f k hk)
  exact ⟨t,f,run,halt,(high _ (by decide) (by decide)).trans current.number,
    (high _ (by decide) (by decide)).trans current.count,(high _ (by decide) (by decide)).trans current.one,
    ⟨advanced,by rw [NLARootBatch.GroupDriver.after_group_index_frame f 31 (by decide),Nat.add_mul,one_mul];omega⟩,by simpa only [actualRPrice,dif_pos hj] using price⟩
end NLARootBatch.TriangularPreparation
end
