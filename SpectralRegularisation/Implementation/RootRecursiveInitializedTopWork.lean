module

public import SpectralRegularisation.Implementation.RootRecursiveTopWork
public import SpectralRegularisation.Implementation.RootRecursionGlobalProfileWork

@[expose] public section

/-! One fixed wrapper really initializes stack top and return phase to zero.
Its two ordinary instructions are charged. The quantitative endpoint still
requires the certified degree solver: the global local-work proof must supply
that solver, rather than turn it into a runtime input. The old unrestricted
qualitative caller remains byte-identical. The stack post explicitly refers
to the initialized stack, while original memory and high frames are retained.
Attribution: previously checked Top placement and router proofs are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveInitializedTop
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveCoreProgram NLARootRecursiveReturnRouter NLARootRecursiveOutput
  NLARootStableResult NLARootRecursiveCertifiedContract NLAUniformMatrixScheduler
  NLARootRecursiveContract

def wrapperPrefix : Program := [.indexLiteral 5 0 1,.indexLiteral 33000 0 2]
def rootProgram : Program := embedProgram wrapperPrefix fixedProgram [] .halt
def cleared (s : MachineState) : MachineState := {s with indices:=Function.update s.indices 5 0}
def entered (s : MachineState) : MachineState :=
  {s with pc:=2,indices:=Function.update (Function.update s.indices 5 0) 33000 0}

theorem rootProgram_length : rootProgram.length=2+fixedProgram.length := by
  have h (p : Program) : (embedProgram wrapperPrefix p [] .halt).length=2+p.length := by
    simp [embedProgram,wrapperPrefix,Nat.add_comm]
    omega
  exact h fixedProgram

theorem entry_execute (s : MachineState) (hpc : s.pc=0) :
    execute rootProgram 2 s=some (entered s) := by
  have h (p : Program) : execute (embedProgram wrapperPrefix p [] .halt) 2 s=some (entered s) := by
    simp [execute,step,embedProgram,wrapperPrefix,entered,hpc]
  exact h fixedProgram

theorem execute_of_certified_solver
    (Profile : CallProfile) (D : ℝ) (hD : 0≤D)
    (m bits source arena : ℕ) (solved : CertifiedSolvesDegree Profile D m)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖≤1) (hSeparate : source+2*(m+1)≤arena)
    (hProfile : Profile m bits source arena 0 0)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j<m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      RootPost m bits arena p (cleared initial) final ∧
      final.indices 19=arena ∧ final.indices 20=arena+2*m ∧
      final.indices 5=0 ∧ final.indices 33000=0 ∧
      (ticks:ℝ)≤(3000*D)*NLARootRecursionPositiveMass.weight m+8 := by
  let start : MachineState:={entered initial with pc:=0}
  have hStartM : start.indices 0=m := by simpa [start,entered] using hM
  have hStartB : start.indices 4500=bits := by simpa [start,entered] using hBits
  have hStartS : start.indices 15=source := by simpa [start,entered] using hSource
  have hStartA : start.indices 17=arena := by simpa [start,entered] using hArena
  have hPhase : start.indices 33000=0 := by simp [start,entered]
  have hTop : start.indices 5=0 := by simp [start,entered]
  have hP : Profile m bits source arena (start.indices 5) (start.indices 33000) := by
    simpa only [hTop,hPhase] using hProfile
  obtain ⟨tc,child,hCore,hCorePc,post,hTree⟩:=solved bits source arena p hp hDegree hUnit hSeparate
    start (by exact (entry_label 4 2).symm) hStartM hStartB hStartS hStartA hWords hP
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
  have hAll : execute rootProgram (2+(tc+tr)) initial=some final := by
    rw [execute_add,entry_execute initial hpc,Option.bind_some]
    exact hEmbedded
  have hHalt : Halted rootProgram final :=
    embedProgram_halt_target wrapperPrefix fixedProgram [] .halt out hHaltCore
  have weaker : RootPost m bits arena p start out := postOut.requested
  have hHigh (i : ℕ) (hi : 40000 ≤ i) : start.indices i=(cleared initial).indices i := by
    simp [start,entered,cleared,Function.update_of_ne (by omega : i≠33000)]
  have hPost : RootPost m bits arena p (cleared initial) final := by
    refine ⟨weaker.count,weaker.output_lower,weaker.fresh,weaker.root_words,?_,
      weaker.memory_prefix,?_,weaker.real_frame⟩
    · exact weaker.stack.trans (by simp [start,entered,cleared])
    · intro i hi;exact (weaker.index_frame i hi).trans (hHigh i hi)
  have hClock:= (NLARootRecursionTreeBound.tree_clock_bound D hD m tc hTree).2
  have hRouteR : (tr:ℝ)≤6 := by exact_mod_cast hRouterClock
  have hAllClock : ((2+(tc+tr):ℕ):ℝ)≤(3000*D)*NLARootRecursionPositiveMass.weight m+8 := by
    simp only [Nat.cast_add,Nat.cast_ofNat]
    linarith only [hClock,hRouteR]
  exact ⟨2+(tc+tr),final,hAll,hHalt,hPost,postOut.output_exact,postOut.frontier_exact,
    weaker.stack.trans hTop,postOut.return_phase.trans hPhase,hAllClock⟩

theorem execute_of_global_solver
    (D : ℝ) (hD : 0≤D) (m bits source arena growth : ℕ)
    (solved : CertifiedSolvesDegree (NLARootRecursionGlobalProfile.profile m bits arena growth) D m)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖≤1) (hSeparate : source+2*(m+1)≤arena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j<m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      RootPost m bits arena p (cleared initial) final ∧
      final.indices 19=arena ∧ final.indices 20=arena+2*m ∧
      final.indices 5=0 ∧ final.indices 33000=0 ∧
      (ticks:ℝ)≤(3000*D)*NLARootRecursionPositiveMass.weight m+8 := by
  exact execute_of_certified_solver (NLARootRecursionGlobalProfile.profile m bits arena growth) D hD
    m bits source arena solved p hp hDegree hUnit hSeparate
    (NLARootRecursionGlobalProfile.initial_profile m bits source arena growth 0 0 (by omega) (by decide))
    initial hpc hM hBits hSource hArena hWords

end NLARootRecursiveInitializedTop
end
