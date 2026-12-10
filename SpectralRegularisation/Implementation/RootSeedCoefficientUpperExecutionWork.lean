module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem coefficientUpper_runs (initial : MachineState) (hp : initial.pc=0)
    (hSepR : initial.indices 15+2*(initial.indices 0+1) ≤ initial.indices 16)
    (hSepT : initial.indices 16+2*(initial.indices 0+1) ≤ initial.indices 17) :
    ∃ ticks f, StageRuns sources initial ticks f ∧
      ticks ≤ 150*(initial.indices 0+1)^2 ∧ Output initial f := by
  let a := run captureAssignments initial
  obtain ⟨heA,hhA,hpcA⟩ := program_correct captureAssignments initial hp
  obtain ⟨r,heR,hhR,hR⟩ := reverse_phase initial hSepR
  let b := run upperAssignments {r with pc:=0}
  obtain ⟨heB,hhB,hpcB⟩ := program_correct upperAssignments {r with pc:=0} rfl
  obtain ⟨tu,u,heU,hhU,htU,hU⟩ := upper_phase initial r hR hSepT
  let o := run restoreAssignments {u with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩ := program_correct restoreAssignments {u with pc:=0} rfl
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0} := ⟨rfl,rfl,rfl⟩
  have h5 := prepend_runs heO hhO hNil
  have h4 := prepend_runs heU hhU h5
  have h3 := prepend_runs heB hhB h4
  have h2 := prepend_runs heR hhR h3
  have h1 := prepend_runs heA hhA h2
  let ticks := 7+1+(11*(initial.indices 0+1)+7)+1+3+1+tu+1+4+1
  let f := shiftedFinal sources {o with pc:=0}
  have hRuns : StageRuns sources initial ticks f := by
    convert h1 using 1 <;>
      dsimp [sources,captureProgram,upperSetupProgram,restoreProgram,ticks,f,shiftedFinal,
        captureAssignments,upperAssignments,restoreAssignments] <;> ring
  have hEnd := shiftedFinal_fields sources {o with pc:=0}
  have hMem : f.memory=u.memory :=
    hEnd.1.trans (run_memory restoreAssignments {u with pc:=0})
  have hReal : f.registers=u.registers :=
    hEnd.2.1.trans (run_reals restoreAssignments {u with pc:=0})
  have hCache : Cache initial f := by
    apply (setters_preserve_cache (hU.cache.pc_transfer 0) restoreAssignments (by simp)).preserved
    intro i hi hj
    exact congrFun hEnd.2.2 i
  have hData : Data initial f := by
    apply hU.transfer hCache hMem
    · intro i hi
      exact (congrFun hEnd.2.2 i).trans
        (setters_high restoreAssignments (by simp) {u with pc:=0} i hi)
    · intro i hi
      exact congrFun hReal i
  have hLow := restore_values (hU.cache.pc_transfer 0)
  refine ⟨ticks,f,hRuns,coefficientUpper_clock_bound _ tu htU,?_⟩
  exact ⟨(congrFun hEnd.2.2 0).trans hLow.1,
    (congrFun hEnd.2.2 15).trans hLow.2.1,
    (congrFun hEnd.2.2 16).trans hLow.2.2.1,
    (congrFun hEnd.2.2 17).trans hLow.2.2.2,hData⟩

theorem coefficientUpperProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hSepR : initial.indices 15+2*(initial.indices 0+1) ≤ initial.indices 16)
    (hSepT : initial.indices 16+2*(initial.indices 0+1) ≤ initial.indices 17) :
    ∃ ticks f, execute coefficientUpperProgram ticks initial=some f ∧
      Halted coefficientUpperProgram f ∧ ticks ≤ 150*(initial.indices 0+1)^2 ∧
      Output initial f := by
  obtain ⟨ticks,f,hr,ht,ho⟩ := coefficientUpper_runs initial hp hSepR hSepT
  exact ⟨ticks,f,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedCoefficientUpperMachine
end
