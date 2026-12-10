module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleLabelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def decodeCellPair:=sequenceProgram (decodeCellLabel false) (decodeCellLabel true)
theorem decode_cell_pair (s:MachineState)(pc:s.pc=0)(row col k:ℕ)(ri:row<k)(ci:col<k)
    (rword:s.memory (s.indices 190480+s.indices 185205)=(row:ℝ))
    (cword:s.memory (s.indices 190482+s.indices 185206)=(col:ℝ)):
    ∃ t f,execute decodeCellPair t s=some f ∧ Halted decodeCellPair f ∧ t≤31+22*Nat.clog 2 k ∧
      f.indices 185207=row ∧ f.indices 185208=col ∧ f.memory=s.memory ∧
      (∀ i,5≤ i → i∉[185207,185208,187470,187471] → f.indices i=s.indices i) ∧
      (∀ i,4≤ i → f.registers i=s.registers i):=by
  obtain ⟨u,a,r,hr,cr,idx,mem,ix,rr⟩:=decode_cell_label false s pc row rword
  let a0:MachineState:={a with pc:=0}
  have c0:a0.memory (a0.indices (cellListPtr true)+a0.indices (cellOrdinal true))=(col:ℝ):=by
    change a.memory (a.indices 190482+a.indices 185206)=(col:ℝ)
    rw [mem,ix _ (by decide) (by decide) (by decide) (by decide),ix _ (by decide) (by decide) (by decide) (by decide)];exact cword
  obtain ⟨v,b,c,hc,cc,jdx,old,ki,kr⟩:=decode_cell_label true a0 rfl col c0
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ r hr c,halted_sequence _ _ _ hc,?_,
    (ki _ (by decide) (by decide) (by decide) (by decide)).trans idx,jdx,old.trans mem,?_,?_⟩
  · have rlog:=Nat.clog_mono_right 2 (Nat.succ_le_of_lt ri)
    have clog:=Nat.clog_mono_right 2 (Nat.succ_le_of_lt ci)
    change Nat.clog 2 (row+1)≤Nat.clog 2 k at rlog;change Nat.clog 2 (col+1)≤Nat.clog 2 k at clog
    change u+1+v≤_;omega
  · intro i lo no;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    obtain ⟨a,b,c,d⟩:=no;exact (ki _ lo c d b).trans (ix _ lo c d a)
  · intro i lo;exact (kr _ lo).trans (rr _ lo)
end NLARootBatch.MomentConstruction
end
