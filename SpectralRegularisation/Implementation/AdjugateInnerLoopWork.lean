module

public import SpectralRegularisation.Implementation.AdjugateInnerProgressWork

@[expose] public section

noncomputable section
namespace NLAAdjugateInnerLoop
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateStateInvariant NLAAdjugateInnerProgress

def roundBudget (k : ℕ) : ℕ := 100*(k+1)^2+200*k^3+22

theorem guard_instruction : adjugateProgram[address 4]?=
 some (.indexBranchLT 54005 54000 (address 5) (address 10)) := by
 rw [program_split 4 (by decide),←beforeBlocks_length 4 (by decide)]
 simp [block]

theorem inner_loop (k source output row col : ℕ) (initial s : MachineState)
 (hp : s.pc=address 4) (h : InnerInvariant k source output initial row col s)
 (hk : 0<k) (hr : row<k) (hCol : col ≤ k) (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 10 ∧
 ticks ≤ roundBudget k*(k-col)+1 ∧ InnerInvariant k source output initial row k final := by
 have H : ∀ remaining : ℕ,∀ col : ℕ,∀ s : MachineState,
  k-col=remaining → col ≤ k → s.pc=address 4 → InnerInvariant k source output initial row col s →
  ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 10 ∧
   ticks ≤ roundBudget k*(k-col)+1 ∧ InnerInvariant k source output initial row k final := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
   intro col s hrem hle hpc hinv
   by_cases hc : col<k
   · let a : MachineState:={s with pc:=address 5}
     have hGuard : execute adjugateProgram 1 s=some a := by
      simp [execute,step,hpc,guard_instruction,hinv.colCounter,hinv.static.order,hc,a]
     have hA:=inner_pc k source output row col (address 5) initial s hinv
     obtain ⟨t1,u,he1,hpc1,ht1,hu⟩:=inner_step k source output row col initial a rfl hA hk hr hc hSep
     have hSmall : k-(col+1)<remaining := by omega
     obtain ⟨t2,v,he2,hpc2,ht2,hv⟩:=ih (k-(col+1)) hSmall (col+1) u rfl (by omega) hpc1 hu
     have hex : execute adjugateProgram (1+(t1+t2)) s=some v := by
      rw [execute_add,hGuard,Option.bind_some,execute_add,he1,Option.bind_some]
      exact he2
     refine ⟨1+(t1+t2),v,hex,hpc2,?_,hv⟩
     have hRem : k-col=(k-(col+1))+1 := by omega
     have hMul : roundBudget k*(k-col)=roundBudget k*(k-(col+1))+roundBudget k := by
      rw [hRem,Nat.mul_add,Nat.mul_one]
     have ht1' : t1+1 ≤ roundBudget k := by unfold roundBudget;omega
     omega
   · have heq : col=k := by omega
     have hGuard : execute adjugateProgram 1 s=some {s with pc:=address 10} := by
      simp [execute,step,hpc,guard_instruction,hinv.colCounter,hinv.static.order,hc]
     refine ⟨1,{s with pc:=address 10},hGuard,rfl,by omega,?_⟩
     simpa only [heq] using inner_pc k source output row col (address 10) initial s hinv
 exact H (k-col) col s rfl hCol hp h

end NLAAdjugateInnerLoop
end
