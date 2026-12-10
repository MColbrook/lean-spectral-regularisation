module

public import SpectralRegularisation.Implementation.AdjugateInnerLoopWork
public import SpectralRegularisation.Implementation.AdjugateRowTransitionsWork

@[expose] public section

noncomputable section
namespace NLAAdjugateOuterProgress
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateStateInvariant
open NLAAdjugateInnerLoop NLAAdjugateRowTransitions

def rowBudget (k : ℕ) : ℕ := roundBudget k*k+8

theorem row_execute (k source output row : ℕ) (initial s : MachineState)
 (hp : s.pc=address 3) (h : OuterInvariant k source output initial row s)
 (hr : row<k) (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 2 ∧
 ticks ≤ roundBudget k*k+7 ∧ OuterInvariant k source output initial (row+1) final := by
 obtain ⟨a,hea,hpa,ha⟩:=rowStart_stage k source output row initial s hp h
 obtain ⟨ticks,b,heb,hpb,ht,hb⟩:=inner_loop k source output row 0 initial a hpa ha (by omega) hr (by omega) hSep
 obtain ⟨final,hec,hpc,hc⟩:=rowAdvance_stage k source output row initial b hpb hb
 have hex : execute adjugateProgram (3+(ticks+3)) s=some final := by
  rw [execute_add,hea,Option.bind_some,execute_add,heb,Option.bind_some]
  exact hec
 refine ⟨3+(ticks+3),final,hex,hpc,?_,hc⟩
 simp only [Nat.sub_zero] at ht
 omega

end NLAAdjugateOuterProgress
end
