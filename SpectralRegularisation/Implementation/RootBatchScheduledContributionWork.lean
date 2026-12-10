module

public import SpectralRegularisation.Implementation.RootBatchDirectoryContributionWork
public import SpectralRegularisation.Implementation.RootBatchSelectOccupiedGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def scheduledContribution (left : Bool) := sequenceProgram (program selectGroupArgs) (fetchContribution left)

theorem SelectedGroup.execute_scheduled (G : SelectedGroup) (a : MachineState) (pc : a.pc=0) (left : Bool)
    (N : ℕ) (q : ℕ→ℕ)
    (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*a.indices 133000+x.1)=(q x.1:ℝ))
    (data : G.Inputs (directoryView (selectedGroupState a) q) N left) :
    ∃ t f,execute (scheduledContribution left) t a=some f ∧ Halted (scheduledContribution left) f ∧
      t≤(groupNaturalFields.map (fieldClock q)).sum+41+G.clock (a.indices 143000) ∧
      (∀ i<G.height,‖complexWord f.memory (a.indices 132797+2*i)-
        (complexWord a.memory (a.indices 132797+2*i)+G.value (directoryView (selectedGroupState a) q) left i)‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 133011 → (x<a.indices 132797 ∨ a.indices 132797+2*G.height≤x) → f.memory x=a.memory x) ∧
      (∀ k,133000≤k → k≠133005 → f.indices k=a.indices k) ∧ f.indices 132797=a.indices 132797 ∧
      f.indices 132750=a.indices 132750 ∧ ∀ side,f.indices (selectedPanel side)=a.indices (selectedPanel side) := by
  obtain ⟨prep,hp,_⟩:=NLANaturalIndexCode.program_correct selectGroupArgs a pc
  obtain ⟨addr,scratch,mem,_,high,panels⟩:=selected_group_addresses a
  have scores :=high 132797 (by decide) (by decide)
  have width :=high 143000 (by decide) (by decide)
  obtain ⟨t,f,step,hh,clk,val,old,keep,acc,node,pan⟩:=G.execute_from_directory (selectedGroupState a) rfl left N q
    (fun x hx=>by rw [addr,mem];exact natural x hx) data
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp step,halted_sequence _ _ _ hh,?_,?_,?_,?_,acc.trans scores,
    node.trans (high 132750 (by decide) (by decide)),fun side=>(pan side).trans (panels side)⟩
  · rw [width] at clk;change 5+1+t≤_;omega
  · intro i hi;simpa only [relocateState,scores,mem] using val i hi
  · intro x hx outside;exact (old x (scratch ▸ hx) (scores ▸ outside)).trans (congrFun mem x)
  · intro k hk ne;exact (keep k hk).trans (high k (by omega) ne)
end NLARootBatch.Packed
end
