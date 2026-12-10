module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstCellGuardWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFirstRankMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFastL1RecordMemory
theorem rank_xy_distinct (u v:GridKey):((u.1:ℝ)≠(v.1:ℝ) ∨ (u.2:ℝ)≠(v.2:ℝ)) ↔ u≠v:=by
  constructor
  · rintro (x|y) same <;> subst v <;> simp_all
  · intro ne;by_contra no
    push_neg at no
    exact ne (Prod.ext (by exact_mod_cast no.1) (by exact_mod_cast no.2))
def inspectRankCell:=sequenceProgram (program rankCellAddresses) testRankCell
theorem inspect_rank_cell {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (i:Fin n) (a:MachineState) (pc:a.pc=0)
    (number:a.indices 190521=i.val) (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x h)):
    ∃ t f,execute inspectRankCell t a=some f ∧ Halted inspectRankCell f ∧ t≤19 ∧
      f.registers 190495=((sortedRankCell x h i).1:ℝ) ∧ f.registers 190496=((sortedRankCell x h i).2:ℝ) ∧
      (f.indices 190510=1 ↔ FirstCellRank x h i) ∧ (f.indices 190510=0 ∨ f.indices 190510=1) ∧
      f.memory=a.memory ∧ (∀ k,k∉[190501,190502,190503,190504,190505,190506,190507,190510] → f.indices k=a.indices k) ∧
      ∀ k,k∉[190495,190496,190508,190509] → f.registers k=a.registers k:=by
  obtain ⟨stage,hs,_⟩:=program_correct rankCellAddresses a pc
  let b:={run rankCellAddresses a with pc:=0}
  obtain ⟨zero,px,py,cx,cy,mem,register,keep⟩:=rank_cell_addresses a
  obtain ⟨u,f,guard,hf,time,ax,ay,flag,binary,mm,fi,fr⟩:=test_rank_cell b rfl zero
  have bmem:b.memory=a.memory:=mem
  have cur:=read_sorted_cell_xy x h (a.indices 114352) a.memory rows i
  have pre:=read_sorted_cell_xy x h (a.indices 114352) a.memory rows (rankEarlier i)
  have X:b.memory (b.indices 190506)=((sortedRankCell x h i).1:ℝ):=by change b.memory ((run rankCellAddresses a).indices 190506)=_;rw [cx,number,bmem];exact cur.1
  have Y:b.memory (b.indices 190507)=((sortedRankCell x h i).2:ℝ):=by change b.memory ((run rankCellAddresses a).indices 190507)=_;rw [cy,number,bmem];exact cur.2
  have U:b.memory (b.indices 190504)=((sortedRankCell x h (rankEarlier i)).1:ℝ):=by
    change b.memory ((run rankCellAddresses a).indices 190504)=_;rw [px,number,bmem];exact pre.1
  have V:b.memory (b.indices 190505)=((sortedRankCell x h (rankEarlier i)).2:ℝ):=by
    change b.memory ((run rankCellAddresses a).indices 190505)=_;rw [py,number,bmem];exact pre.2
  have J:b.indices 190521=i.val:=(keep 190521 (by decide)).trans number
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ stage hs guard,halted_sequence _ _ _ hf,?_,ax.trans X,ay.trans Y,?_,binary,
    mm.trans bmem,?_,fun k good=>(fr _ good).trans (congrFun register _)⟩
  · change 10+1+u≤19;omega
  · change f.indices 190510=1 ↔ _;rw [flag,J,U,V,X,Y]
    change (_ ∨ _) ↔ (_ ∨ _)
    rw [rank_xy_distinct]
  · intro k ok;simp at ok;exact (fi k (by tauto)).trans (keep k (by simp;tauto))
end NLARootBatch.MomentGeometry
end
