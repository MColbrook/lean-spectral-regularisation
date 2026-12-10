module

public import SpectralRegularisation.Implementation.AdjugateOuterLoopWork
public import SpectralRegularisation.Implementation.AdjugateSetupExecutionWork

@[expose] public section

noncomputable section
namespace NLAAdjugateTableExecution
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateLayout
open NLAAdjugateMinorAlgebra NLAAdjugateStateInvariant NLAAdjugateOuterProgress
open NLAAdjugateOuterLoop NLAAdjugateSetupExecution

theorem table_execute (k source output : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 11 ∧
 ticks ≤ rowBudget k*k+23 ∧ OuterInvariant k source output s k final ∧
 matrixWords final.memory output k=(matrixWords s.memory source k).adjugate := by
 obtain ⟨a,hea,hpa,ha⟩:=setup_execute k source output s hp h0 h15 h16
 obtain ⟨ticks,final,heb,hpc,ht,hf⟩:=outer_loop k source output 0 s a hpa ha (by omega) hSep
 have hex : execute adjugateProgram (22+ticks) s=some final := by
  rw [execute_add,hea,Option.bind_some]
  exact heb
 refine ⟨22+ticks,final,hex,hpc,?_,hf,?_⟩
 · simp only [Nat.sub_zero] at ht
   omega
 · ext i j
   exact hf.completed i j i.isLt

end NLAAdjugateTableExecution
end
