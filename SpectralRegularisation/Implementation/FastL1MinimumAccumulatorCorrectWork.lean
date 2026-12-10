module

public import SpectralRegularisation.Implementation.FastL1MinimumAccumulatorMachineWork

@[expose] public section

/-! Exact minimum semantics of the executed flagged accumulator, including
empty sets, overlapping sets and ties. No finite sentinel is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1MinimumAccumulatorCorrect
open DeterministicSpectralRegularisation NLARealRegisterFrames
  NLAFastL1MinimumAccumulatorMachine NLAFastL1TopTwoMinimumBridge

def MinimumAt (s : MachineState) (flag value : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  (s.registers flag=0 ∧ S=∅) ∨
  (s.registers flag=1 ∧ ∃ j∈S,s.registers value=f j ∧ ∀ k∈S,f j ≤ f k)

theorem query_minimum_at (s : MachineState) (f : ℕ → ℝ) (S : Finset ℕ)
    (h : MinimumValue s f S) : MinimumAt s 10 11 f S := h

theorem output_minimum (s : MachineState) (f : ℕ → ℝ) (S T : Finset ℕ)
    (hOld : MinimumAt s 12 13 f S) (hNew : MinimumAt s 10 11 f T) :
    MinimumAt (output s) 12 13 f (S∪T) := by
  rcases hOld with ⟨hOldFlag,hS⟩ | ⟨hOldFlag,i,hi,hOldValue,hOldMin⟩
  · rcases hNew with ⟨hNewFlag,hT⟩ | ⟨hNewFlag,j,hj,hNewValue,hNewMin⟩
    · exact Or.inl ⟨by simp [output,hNewFlag,hOldFlag],by simp [hS,hT]⟩
    · have hChoose : 0<s.registers 10 ∧ (¬0<s.registers 12 ∨ s.registers 11<s.registers 13):=by
        simp [hOldFlag,hNewFlag]
      refine Or.inr ⟨by dsimp only [output]; rw [if_pos hChoose]; simp [hNewFlag],j,?_,?_,?_⟩
      · exact Finset.mem_union_right S hj
      · dsimp only [output]; rw [if_pos hChoose]; simp [hNewValue]
      · intro k hk
        have hKT : k∈T:=by simpa only [hS,Finset.empty_union] using hk
        exact hNewMin k hKT
  · rcases hNew with ⟨hNewFlag,hT⟩ | ⟨hNewFlag,j,hj,hNewValue,hNewMin⟩
    · refine Or.inr ⟨by simp [output,hNewFlag,hOldFlag],i,Finset.mem_union_left T hi,?_,?_⟩
      · simp [output,hNewFlag,hOldValue]
      · intro k hk
        have hKS : k∈S:=by simpa only [hT,Finset.union_empty] using hk
        exact hOldMin k hKS
    · by_cases hLess : s.registers 11<s.registers 13
      · have hChoose : 0<s.registers 10 ∧ (¬0<s.registers 12 ∨ s.registers 11<s.registers 13):=by
          simp [hOldFlag,hNewFlag,hLess]
        refine Or.inr ⟨by dsimp only [output]; rw [if_pos hChoose]; simp [hNewFlag],j,Finset.mem_union_right S hj,?_,?_⟩
        · dsimp only [output]; rw [if_pos hChoose]; simp [hNewValue]
        · intro k hk
          rcases Finset.mem_union.mp hk with hk|hk
          · have hJI : f j ≤ f i:=le_of_lt (by simpa only [hNewValue,hOldValue] using hLess)
            exact hJI.trans (hOldMin k hk)
          · exact hNewMin k hk
      · have hChoose : ¬(0<s.registers 10 ∧ (¬0<s.registers 12 ∨ s.registers 11<s.registers 13)):=by
          simp [hOldFlag,hNewFlag,hLess]
        refine Or.inr ⟨by dsimp only [output]; rw [if_neg hChoose]; simp [hOldFlag],i,Finset.mem_union_left T hi,?_,?_⟩
        · dsimp only [output]; rw [if_neg hChoose]; simp [hOldValue]
        · intro k hk
          rcases Finset.mem_union.mp hk with hk|hk
          · exact hOldMin k hk
          · have hIJ : f i ≤ f j:=by
              rw [←hOldValue,←hNewValue]
              exact le_of_not_gt hLess
            exact hIJ.trans (hNewMin k hk)

theorem accumulateProgram_correct (s : MachineState) (hp : s.pc=0) (f : ℕ → ℝ) (S T : Finset ℕ)
    (hOld : MinimumAt s 12 13 f S) (hNew : MinimumAt s 10 11 f T) :
    ∃ ticks final,execute accumulateProgram ticks s=some final ∧ Halted accumulateProgram final ∧
      MinimumAt final 12 13 f (S∪T) ∧ final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠12 ∧ i≠13 ∧ i≠17 → final.registers i=s.registers i) ∧ ticks ≤ 6 := by
  obtain ⟨t,he,ht⟩:=output_correct s hp
  exact ⟨t,output s,he,output_halted s,output_minimum s f S T hOld hNew,
    output_memory s,output_indices s,fun i hi=>execute_keeps_real accumulateProgram i t s (output s)
      (keeps_real i hi) he,ht⟩

theorem accumulator_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) (f : ℕ → ℝ) (S T : Finset ℕ)
    (hOld : MinimumAt s 12 13 f S) (hNew : MinimumAt s 10 11 f T) :
    ∃ ticks final,execute (embedProgram before accumulateProgram after stop) ticks s=some final ∧
      (embedProgram before accumulateProgram after stop)[final.pc]?=some stop ∧
      MinimumAt final 12 13 f (S∪T) ∧ final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠12 ∧ i≠13 ∧ i≠17 → final.registers i=s.registers i) ∧ ticks ≤ 6 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hMin,hMem,hI,hR,ht⟩:=accumulateProgram_correct initial rfl f S T hOld hNew
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before accumulateProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before accumulateProgram after stop result hh,hMin,hMem,hI,hR,ht⟩

end NLAFastL1MinimumAccumulatorCorrect
end
