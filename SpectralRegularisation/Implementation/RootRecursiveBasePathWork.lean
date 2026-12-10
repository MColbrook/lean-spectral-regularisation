module

public import SpectralRegularisation.Implementation.RootRecursiveCoreControlWork

@[expose] public section

/-! Actual placed-kernel composition and complete degree0/1 path of the
single fixed root program. The path includes the request-floor instructions,
charged kernel-return jumps, degree comparison and physical base solver.
It ends at the return router, as required by the recursive invariant; the
router itself has not yet executed. No recursive child/clock oracle is used.
Attribution: compiler, control guards and exact stable base endpoint reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveBasePath
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLARootRecursiveCoreProgram
  NLARootRecursiveCoreControl NLARootStableResult

theorem placed_kernel_execute (radix power j target ticks : ℕ)
    (source : Program) (hj : j<(parts radix power).length)
    (hPart : (parts radix power)[j]=kernelFragment source target)
    (initial output : MachineState) (hpc : initial.pc=label radix power j)
    (hRun : execute source ticks {initial with pc:=0}=some output)
    (hHalt : Halted source output) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) (ticks+1) initial=
      some {output with pc:=label radix power target} := by
  have hStart : relocateState (label radix power j) {initial with pc:=0}=initial := by
    change {initial with pc:=label radix power j+0}=initial
    rw [Nat.add_zero,←hpc]
  have h:=assembled_kernel_execute (parts radix power) j target ticks hj source hPart
    {initial with pc:=0} output hRun hHalt
  change execute (assemble (parts radix power)) (ticks+1)
    (relocateState (label radix power j) {initial with pc:=0})=
      some {output with pc:=label radix power target} at h
  rw [hStart] at h
  exact h

theorem base_path_correct (radix power m bits source arena : ℕ) (hm : m≤1)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (initial : MachineState) (hpc : initial.pc=label radix power 0)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j<m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute (NLARootRecursiveCoreProgram.coreProgram radix power) ticks initial=some final ∧
      final.pc=label radix power 20 ∧ ticks≤26 ∧ RootCallPost m bits arena p initial final := by
  have hpc0 : initial.pc=0 := hpc.trans (entry_label radix power)
  obtain ⟨tf,f,hRunF,hHaltF,hPcF,hClockF,hRequestF,hDegreeF,hMemF,hRealF,hIndexF⟩:=
    NLARootRequestFloor.floorProgram_correct m bits initial hpc0 hM hBits
  have hRunF' : execute NLARootRequestFloor.floorProgram tf {initial with pc:=0}=some f := by
    have hi : {initial with pc:=0}=initial := by rw [←hpc0]
    rw [hi];exact hRunF
  let ready : MachineState:={f with pc:=label radix power 1}
  have hPlaceF : execute (NLARootRecursiveCoreProgram.coreProgram radix power) (tf+1) initial=some ready :=
    placed_kernel_execute radix power 0 1 tf NLARootRequestFloor.floorProgram
      (by rw [parts_length];decide) (by rfl) initial f hpc hRunF' hHaltF
  let guarded:=branched ready 0 2 (label radix power 2) (label radix power 3)
  have hGuard : execute (NLARootRecursiveCoreProgram.coreProgram radix power) 2 ready=some guarded :=
    degree_guard radix power ready rfl
  have hGIndex (i : ℕ) (hPriv : i≠33524) (hOut : i∉[4500,33310,33312,33313]) :
      guarded.indices i=initial.indices i :=
    ((branched_frames ready 0 2 (label radix power 2) (label radix power 3)).2.2 i hPriv).trans
      (hIndexF i hOut)
  have hGM : guarded.indices 0=m := (hGIndex 0 (by decide) (by decide)).trans hM
  have hGS : guarded.indices 15=source := (hGIndex 15 (by decide) (by decide)).trans hSource
  have hGA : guarded.indices 17=arena := (hGIndex 17 (by decide) (by decide)).trans hArena
  have hReadyM : ready.indices 0=m := (hIndexF 0 (by decide)).trans hM
  have hGpc : guarded.pc=label radix power 2 := by
    simp [guarded,branched,hReadyM,show m<2 by omega]
  have hGMem : guarded.memory=initial.memory := hMemF
  have hGReal : guarded.registers=initial.registers := hRealF
  have hGWords : ∀ j<m+1,readComplex guarded.memory source j=p.coeff j := by
    rw [hGMem];exact hWords
  obtain ⟨tb,out,hRunB,hHaltB,hClockB,hPcB,post⟩:=
    NLARootStableBase.baseProgram_stablePost m bits source arena hm p hp hDegree
      {guarded with pc:=0} rfl hGM hGS hGA hGWords
  let final : MachineState:={out with pc:=label radix power 20}
  have hPlaceB : execute (NLARootRecursiveCoreProgram.coreProgram radix power) (tb+1) guarded=some final :=
    placed_kernel_execute radix power 2 20 tb NLARootBaseExecution.baseProgram
      (by rw [parts_length];decide) (by rfl) guarded out hGpc hRunB hHaltB
  have hTail : execute (NLARootRecursiveCoreProgram.coreProgram radix power) (2+(tb+1)) ready=some final := by
    rw [execute_add,hGuard,Option.bind_some]
    exact hPlaceB
  have hAll : execute (NLARootRecursiveCoreProgram.coreProgram radix power)
      ((tf+1)+(2+(tb+1))) initial=some final := by
    rw [execute_add,hPlaceF,Option.bind_some]
    exact hTail
  refine ⟨(tf+1)+(2+(tb+1)),final,hAll,rfl,by omega,?_⟩
  refine ⟨⟨post.count,post.output_lower,post.fresh,post.root_words,?_,?_,?_,?_⟩,
    post.output_exact,post.frontier_exact,?_⟩
  · exact post.stack.trans (hGIndex 5 (by decide) (by decide))
  · intro x hx
    exact (post.memory_prefix x hx).trans (congrFun hGMem x)
  · intro i hi
    exact (post.index_frame i hi).trans (hGIndex i (by omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega))
  · intro i hi
    exact (post.real_frame i hi).trans (congrFun hGReal i)
  · exact post.return_phase.trans (hGIndex 33000 (by decide) (by decide))

end NLARootRecursiveBasePath
end
