module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDifferenceWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateReverseWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateTransposeWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateProductWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateCopyWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateUpdateWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateOutputWork
public import SpectralRegularisation.Implementation.RootSeedRowUpdateClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem rowUpdate_runs (initial : MachineState) (hp : initial.pc=0) (hL : Layout initial) :
    ∃ ticks f, StageRuns sources initial ticks f ∧
      ticks ≤ 500*(initial.indices 0+1)^2 ∧ Output initial f := by
  let c := run captureAssignments initial
  obtain ⟨heC,hhC,hpcC⟩ := program_correct captureAssignments initial hp
  have hc : Cache initial c := capture_cache initial
  let a := run capacityAssignments {c with pc:=0}
  obtain ⟨heA,hhA,hpcA⟩ := program_correct capacityAssignments {c with pc:=0} rfl
  have ha : Allocated initial a := capacity_values (hc.pc_transfer 0)
  have hMemA : a.memory=initial.memory :=
    (run_memory capacityAssignments {c with pc:=0}).trans (run_memory captureAssignments initial)
  have hForeignA : ForeignFrame initial a :=
    ((setters_foreign captureAssignments (by simp) initial).pc_transfer 0).trans
      (setters_foreign capacityAssignments (by simp) {c with pc:=0})
  have hDataA : CommonData initial a (differenceBase initial) :=
    ⟨ha,fun addr _ => congrFun hMemA addr,hForeignA⟩
  let d := run differenceAssignments {a with pc:=0}
  obtain ⟨heD,hhD,hpcD⟩ := program_correct differenceAssignments {a with pc:=0} rfl
  obtain ⟨td,b,heB,hhB,htB,hB⟩ := difference_phase initial a hL hDataA
  let r := run reverseAssignments {b with pc:=0}
  obtain ⟨heR,hhR,hpcR⟩ := program_correct reverseAssignments {b with pc:=0} rfl
  obtain ⟨e,heE,hhE,hE⟩ := reverse_phase initial b hB
  let t := run transposeAssignments {e with pc:=0}
  obtain ⟨heT,hhT,hpcT⟩ := program_correct transposeAssignments {e with pc:=0} rfl
  obtain ⟨tt,g,heG,hhG,htG,hG⟩ := transpose_phase initial e hL hE
  let p := run productAssignments {g with pc:=0}
  obtain ⟨heP,hhP,hpcP⟩ := program_correct productAssignments {g with pc:=0} rfl
  obtain ⟨j,heJ,hhJ,hJ⟩ := product_phase initial g hG
  let k := run copyAssignments {j with pc:=0}
  obtain ⟨heK,hhK,hpcK⟩ := program_correct copyAssignments {j with pc:=0} rfl
  obtain ⟨tc,l,heL,hhL,htL,hCopy⟩ := copy_phase initial j hL hJ
  let u := run updateAssignments {l with pc:=0}
  obtain ⟨heU,hhU,hpcU⟩ := program_correct updateAssignments {l with pc:=0} rfl
  obtain ⟨ta,z,heZ,hhZ,htZ,hZ⟩ := update_phase initial l hL hCopy
  let o := run restoreAssignments {z with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩ := program_correct restoreAssignments {z with pc:=0} rfl
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0} := ⟨rfl,rfl,rfl⟩
  have h15 := prepend_runs heO hhO hNil
  have h14 := prepend_runs heZ hhZ h15
  have h13 := prepend_runs heU hhU h14
  have h12 := prepend_runs heL hhL h13
  have h11 := prepend_runs heK hhK h12
  have h10 := prepend_runs heJ hhJ h11
  have h9 := prepend_runs heP hhP h10
  have h8 := prepend_runs heG hhG h9
  have h7 := prepend_runs heT hhT h8
  have h6 := prepend_runs heE hhE h7
  have h5 := prepend_runs heR hhR h6
  have h4 := prepend_runs heB hhB h5
  have h3 := prepend_runs heD hhD h4
  have h2 := prepend_runs heA hhA h3
  have h1 := prepend_runs heC hhC h2
  let ticks := 22+1+12+1+4+1+td+1+3+1+(11*initial.indices 0+7)+1+4+1+tt+1+5+1+
    NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+1+3+1+tc+1+4+1+ta+1+22+1
  let f := shiftedFinal sources {o with pc:=0}
  have hRuns : StageRuns sources initial ticks f := by
    convert h1 using 1 <;>
      dsimp [sources,captureProgram,capacityProgram,differenceSetupProgram,reverseSetupProgram,
        transposeSetupProgram,productSetupProgram,copySetupProgram,updateSetupProgram,restoreProgram,
        ticks,f,shiftedFinal,captureAssignments,capacityAssignments,differenceAssignments,reverseAssignments,
        transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments] <;> ring
  have hEnd := shiftedFinal_fields sources {o with pc:=0}
  have hMem : f.memory=z.memory := hEnd.1.trans (run_memory restoreAssignments {z with pc:=0})
  have hAllocated : Allocated initial f := by
    apply (setters_allocated (hZ.allocated.pc_transfer 0) restoreAssignments (by simp)).preserved
    intro i hi hj
    exact congrFun hEnd.2.2 i
  have hForeign : ForeignFrame z f := by
    constructor
    · intro i hi
      exact (congrFun hEnd.2.2 i).trans (setters_high restoreAssignments (by simp) {z with pc:=0} i hi)
    · intro r hr
      exact (congrFun hEnd.2.1 r).trans (congrFun (run_reals restoreAssignments {z with pc:=0}) r)
  have ho : Output initial f :=
    ⟨(restored_values (hZ.allocated.pc_transfer 0)).indices_transfer hEnd.2.2,
      hZ.transfer hAllocated hMem hForeign⟩
  exact ⟨ticks,f,hRuns,rowUpdate_clock_bound _ td tt tc ta htB htG htL htZ,ho⟩

theorem rowUpdateProgram_correct (initial : MachineState) (hp : initial.pc=0) (hL : Layout initial) :
    ∃ ticks f, execute rowUpdateProgram ticks initial=some f ∧ Halted rowUpdateProgram f ∧
      ticks ≤ 500*(initial.indices 0+1)^2 ∧ Output initial f := by
  obtain ⟨ticks,f,hr,ht,ho⟩ := rowUpdate_runs initial hp hL
  exact ⟨ticks,f,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedRowUpdateMachine
end
