module

public import SpectralRegularisation.Implementation.AdjugateMinorProgressWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorInvariant NLAAdjugateMinorProgress

theorem loop_execute (k source output deletedRow deletedCol row : ℕ)
 (initial s : MachineState) (hp : s.pc=address 1)
 (h : Invariant k source output deletedRow deletedCol initial row s)
 (hk : 0<k) (hdR : deletedRow<k) (hdC : deletedCol<k) (hRow : row ≤ k-1)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute batchProgram ticks s=some final ∧ final.pc=address 10 ∧
 ticks ≤ (12*(k-1)+42)*(k-1-row)+1 ∧
 Invariant k source output deletedRow deletedCol initial (k-1) final := by
 have H : ∀ remaining : ℕ,∀ row : ℕ,∀ s : MachineState,
  k-1-row=remaining → row ≤ k-1 → s.pc=address 1 →
  Invariant k source output deletedRow deletedCol initial row s →
  ∃ ticks final,execute batchProgram ticks s=some final ∧ final.pc=address 10 ∧
   ticks ≤ (12*(k-1)+42)*(k-1-row)+1 ∧
   Invariant k source output deletedRow deletedCol initial (k-1) final := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
   intro row s hrem hle hpc hinv
   by_cases hr : row<k-1
   · let a : MachineState:={s with pc:=address 2}
     have hGuard : execute batchProgram 1 s=some a := by
      simp [execute,step,hpc,guard_instruction,hinv.cached.counter,hinv.cached.minorOrder,hr,a]
     have hA:=invariant_pc k source output deletedRow deletedCol row (address 2) initial s hinv
     obtain ⟨t1,u,he1,hpc1,ht1,hu⟩:=row_step k source output deletedRow deletedCol row
      initial a rfl hA hk hdR hdC hr hSep
     have hSmall : k-1-(row+1)<remaining := by omega
     obtain ⟨t2,v,he2,hpc2,ht2,hv⟩:=ih (k-1-(row+1)) hSmall (row+1) u rfl (by omega) hpc1 hu
     have hex : execute batchProgram (1+(t1+t2)) s=some v := by
      rw [execute_add,hGuard,Option.bind_some,execute_add,he1,Option.bind_some]
      exact he2
     refine ⟨1+(t1+t2),v,hex,hpc2,?_,hv⟩
     have hRem : k-1-row=(k-1-(row+1))+1 := by omega
     have hMul : (12*(k-1)+42)*(k-1-row)=
      (12*(k-1)+42)*(k-1-(row+1))+(12*(k-1)+42) := by
      rw [hRem,Nat.mul_add,Nat.mul_one]
     omega
   · have heq : row=k-1 := by omega
     have hGuard : execute batchProgram 1 s=some {s with pc:=address 10} := by
      simp [execute,step,hpc,guard_instruction,hinv.cached.counter,hinv.cached.minorOrder,hr]
     refine ⟨1,{s with pc:=address 10},hGuard,rfl,by omega,?_⟩
     simpa only [heq] using invariant_pc k source output deletedRow deletedCol row (address 10) initial s hinv
 exact H (k-1-row) row s rfl hRow hp h

end NLAAdjugateMinorLoop
end
