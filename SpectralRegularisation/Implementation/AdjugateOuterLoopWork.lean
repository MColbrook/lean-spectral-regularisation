module

public import SpectralRegularisation.Implementation.AdjugateOuterProgressWork

@[expose] public section

noncomputable section
namespace NLAAdjugateOuterLoop
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateStateInvariant NLAAdjugateOuterProgress

theorem guard_instruction : adjugateProgram[address 2]?=
 some (.indexBranchLT 54004 54000 (address 3) (address 11)) := by
 rw [program_split 2 (by decide),←beforeBlocks_length 2 (by decide)]
 simp [block]

theorem outer_loop (k source output row : ℕ) (initial s : MachineState)
 (hp : s.pc=address 2) (h : OuterInvariant k source output initial row s)
 (hRow : row ≤ k) (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 11 ∧
 ticks ≤ rowBudget k*(k-row)+1 ∧ OuterInvariant k source output initial k final := by
 have H : ∀ remaining : ℕ,∀ row : ℕ,∀ s : MachineState,
  k-row=remaining → row ≤ k → s.pc=address 2 → OuterInvariant k source output initial row s →
  ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 11 ∧
   ticks ≤ rowBudget k*(k-row)+1 ∧ OuterInvariant k source output initial k final := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
   intro row s hrem hle hpc hinv
   by_cases hr : row<k
   · let a : MachineState:={s with pc:=address 3}
     have hGuard : execute adjugateProgram 1 s=some a := by
      simp [execute,step,hpc,guard_instruction,hinv.rowCounter,hinv.static.order,hr,a]
     have hA:=outer_pc k source output row (address 3) initial s hinv
     obtain ⟨t1,u,he1,hpc1,ht1,hu⟩:=row_execute k source output row initial a rfl hA hr hSep
     have hSmall : k-(row+1)<remaining := by omega
     obtain ⟨t2,v,he2,hpc2,ht2,hv⟩:=ih (k-(row+1)) hSmall (row+1) u rfl (by omega) hpc1 hu
     have hex : execute adjugateProgram (1+(t1+t2)) s=some v := by
      rw [execute_add,hGuard,Option.bind_some,execute_add,he1,Option.bind_some]
      exact he2
     refine ⟨1+(t1+t2),v,hex,hpc2,?_,hv⟩
     have hRem : k-row=(k-(row+1))+1 := by omega
     have hMul : rowBudget k*(k-row)=rowBudget k*(k-(row+1))+rowBudget k := by
      rw [hRem,Nat.mul_add,Nat.mul_one]
     have ht1' : t1+1 ≤ rowBudget k := by unfold rowBudget;omega
     omega
   · have heq : row=k := by omega
     have hGuard : execute adjugateProgram 1 s=some {s with pc:=address 11} := by
      simp [execute,step,hpc,guard_instruction,hinv.rowCounter,hinv.static.order,hr]
     refine ⟨1,{s with pc:=address 11},hGuard,rfl,by omega,?_⟩
     simpa only [heq] using outer_pc k source output row (address 11) initial s hinv
 exact H (k-row) row s rfl hRow hp h

end NLAAdjugateOuterLoop
end
