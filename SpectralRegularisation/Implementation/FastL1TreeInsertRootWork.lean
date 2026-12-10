module

public import SpectralRegularisation.Implementation.FastL1TreeInsertLoopWork
public import SpectralRegularisation.Implementation.FastL1TreeInsertAuditWork

@[expose] public section

/-! Fixed-code add-only insertion from the ordinary stored scene and
the invariant already derived by construction and earlier inserts.
The complete descent, including setup, has a linear-in-depth clock. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record
  NLAFastL1TreeShape NLAFastL1TreeMeaning NLAFastL1TreeParentLoopData
  NLAFastL1TreeInsertProgram NLAFastL1TreeInsertMetadata NLAFastL1TreeInsertLoop

theorem insertProgram_correct (D treeBase g : ℕ) (xs : List Record) (labels : ℕ → ℕ)
    (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState) (hp : s.pc=0)
    (hScene : Scene xs labels) (hSize : xs.length ≤ 2^D) (hg : g<xs.length)
    (hBase : s.indices 114500=treeBase) (hLimit : s.indices 114501=2^D-1)
    (hValue : s.registers 6=f (labels g)) (hLabel : s.registers 7=(labels g:ℝ))
    (hKey : s.registers 14=key (xs.getD g NLAFastL1TreeNodes.defaultRecord))
    (hBoundaries : Boundaries (2^D) xs treeBase 0 s.memory)
    (hFull : Full D xs.length treeBase labels f active s.memory) :
    ∃ ticks final,execute insertProgram ticks s=some final ∧ Halted insertProgram final ∧
      Boundaries (2^D) xs treeBase 0 final.memory ∧
      Full D xs.length treeBase labels f (insert (labels g) active) final.memory ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114410 ∨ (114419 ≤ i ∧ i<114502) ∨ 114514 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,14 ≤ i → final.registers i=s.registers i) ∧
      final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 ∧ ticks ≤ 44*D+33 := by
  let ready:=run setupAssignments s
  have hpc : ready.pc=5:=by simp [ready,run_pc,setupAssignments,hp]
  have hMemory : ready.memory=s.memory:=run_memory setupAssignments s
  have hReals : ready.registers=s.registers:=run_reals setupAssignments s
  have hMeta : Metadata D treeBase xs labels f g 0 0 ready := {
    base:=by simp [ready,setupAssignments,run,applyAssignment,destination,value,hBase]
    limit:=by simp [ready,setupAssignments,run,applyAssignment,destination,value,hLimit]
    index:=by simp [ready,setupAssignments,run,applyAssignment,destination,value,nodeIndex]
    zero:=by simp [ready,setupAssignments,run,applyAssignment,destination,value]
    one:=by simp [ready,setupAssignments,run,applyAssignment,destination,value]
    two:=by simp [ready,setupAssignments,run,applyAssignment,destination,value]
    nine:=by simp [ready,setupAssignments,run,applyAssignment,destination,value]
    point_value:=by rw [hReals];exact hValue
    point_label:=by rw [hReals];exact hLabel
    point_key:=by rw [hReals];exact hKey
    boundaries:=by rw [hMemory];exact hBoundaries}
  have hMember : g∈leaves xs.length 0 D:=by rw [root_leaves _ _ hSize];exact Finset.mem_range.mpr hg
  have hProgress : Progress D xs.length treeBase labels f active (labels g) 0 ready.memory:=by
    rw [hMemory]
    exact progress_zero D xs.length treeBase labels f active (labels g) s.memory hFull
  obtain ⟨t,final,hRest,hHalt,hBound,hNew,hOutside,ht⟩:=
    insert_suffix_correct D D treeBase g 0 0 xs labels f active ready hScene (by omega)
      hpc hMeta (by simp) hMember hProgress
  have hAll : execute insertProgram (5+t) s=some final:=by
    rw [execute_add,setup_execute s hp,Option.bind_some]
    exact hRest
  obtain ⟨hI,hR,hSix,hSeven⟩:=NLAFastL1TreeInsertAudit.execution_frames s final (5+t) hAll
  exact ⟨5+t,final,hAll,hHalt,hBound,hNew,fun a ha=>(hOutside a ha).trans (congrFun hMemory a),
    hI,hR,hSix,hSeven,by omega⟩

end NLAFastL1TreeInsertRoot
end
