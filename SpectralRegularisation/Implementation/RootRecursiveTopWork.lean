module

public import SpectralRegularisation.Implementation.RootRecursiveContractWork
public import SpectralRegularisation.Implementation.RootRecursiveBasePathWork

@[expose] public section

/-! One fixed public root-call wrapper initializes return phase0 by an ordinary instruction
and then enters the SAME recursive core. The conditional composition theorem below requires
the degree-induction property; the final solver theorem must discharge it, rather than
expose it as a runtime input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveTop
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveContract NLARootRecursiveCoreProgram NLARootRecursiveReturnRouter
  NLARootStableResult NLARootRecursiveOutput NLAUniformMatrixScheduler

def wrapperPrefix : Program := [.indexLiteral 33000 0 1]

def rootProgram : Program := embedProgram wrapperPrefix fixedProgram [] .halt

def entered (s : MachineState) : MachineState :=
  {s with pc:=1,indices:=Function.update s.indices 33000 0}

theorem rootProgram_length : rootProgram.length=1+fixedProgram.length := by
  have h (p : Program) :
      (embedProgram wrapperPrefix p [] .halt).length=1+p.length := by
    simp [embedProgram,wrapperPrefix,Nat.add_comm]
  exact h fixedProgram

theorem entry_execute (s : MachineState) (hpc : s.pc=0) :
    execute rootProgram 1 s=some (entered s) := by
  have h (p : Program) :
      execute (embedProgram wrapperPrefix p [] .halt) 1 s=some (entered s) := by
    simp [execute,step,embedProgram,wrapperPrefix,entered,hpc]
  exact h fixedProgram

theorem execute_of_degree_solver (m bits source arena : ℕ) (solved : SolvesDegree m)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j<m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      RootPost m bits arena p initial final ∧
      final.indices 19=arena ∧ final.indices 20=arena+2*m := by
  let start : MachineState:={entered initial with pc:=0}
  have hStartM : start.indices 0=m := by simpa [start,entered] using hM
  have hStartB : start.indices 4500=bits := by simpa [start,entered] using hBits
  have hStartS : start.indices 15=source := by simpa [start,entered] using hSource
  have hStartA : start.indices 17=arena := by simpa [start,entered] using hArena
  obtain ⟨tc,child,hCore,hCorePc,post⟩:=solved bits source arena p hp hDegree hUnit hSeparate
    start (by exact (entry_label 4 2).symm) hStartM hStartB hStartS hStartA hWords
  have hPhase : start.indices 33000=0 := by simp [start,entered]
  obtain ⟨tr,out,hRouter,hRouterClock,hOutPc,postOut,hMemOut,hRealOut,hIndexOut⟩:=
    route_child post hCorePc 0 (by decide) hPhase
  have hRunCore : execute fixedProgram (tc+tr) start=some out := by
    rw [execute_add,hCore,Option.bind_some];exact hRouter
  have hHaltCore : Halted fixedProgram out := by
    apply core_halted 4 2 out
    simpa [returnStage] using hOutPc
  have hEmbedded:=embedProgram_execute wrapperPrefix fixedProgram [] .halt (tc+tr) start out hRunCore
  have hRelocateStart : relocateState wrapperPrefix.length start=entered initial := by
    simp [wrapperPrefix,relocateState,start,entered]
  rw [hRelocateStart] at hEmbedded
  let final:=relocateState wrapperPrefix.length out
  have hAll : execute rootProgram (1+(tc+tr)) initial=some final := by
    rw [execute_add,entry_execute initial hpc,Option.bind_some]
    exact hEmbedded
  have hHalt : Halted rootProgram final :=
    embedProgram_halt_target wrapperPrefix fixedProgram [] .halt out hHaltCore
  have weaker : RootPost m bits arena p start out := postOut.requested
  have hHigh (i : ℕ) (hi : 40000 ≤ i) : start.indices i=initial.indices i := by
    simp [start,entered,Function.update_of_ne (by omega : i≠33000)]
  refine ⟨1+(tc+tr),final,hAll,hHalt,?_,postOut.output_exact,postOut.frontier_exact⟩
  refine ⟨weaker.count,weaker.output_lower,weaker.fresh,weaker.root_words,?_,
    weaker.memory_prefix,?_,weaker.real_frame⟩
  · exact weaker.stack.trans (by simp [start,entered])
  · intro i hi;exact (weaker.index_frame i hi).trans (hHigh i hi)

end NLARootRecursiveTop
end
