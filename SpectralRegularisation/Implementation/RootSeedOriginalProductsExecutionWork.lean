module

public import SpectralRegularisation.Implementation.RootSeedOriginalProductsLastWork

@[expose] public section

/-! Actual fixed original-coordinate suffix, including setup, six ordinary
cubic products, metadata restoration, output publication and every transfer.
Only source-buffer layout and pc0 are execution inputs; no trace or inverse
identity is needed to execute this multiplication suffix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedOriginalProductsProgram
  NLARootSeedOriginalProductsState NLARootSeedOriginalProductCall NLARootSeedOriginalProductsReady

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  frontier : final.indices 31=initial.indices 31+12*(initial.indices 0*initial.indices 0)
  x_pointer : final.indices 91084=initial.indices 31+2*(initial.indices 0*initial.indices 0)
  y_pointer : final.indices 91085=initial.indices 31+6*(initial.indices 0*initial.indices 0)
  b_pointer : final.indices 91086=initial.indices 31+10*(initial.indices 0*initial.indices 0)
  live_frontier : final.indices 91087=initial.indices 31+12*(initial.indices 0*initial.indices 0)
  x : readMatrix final.memory (final.indices 91084) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91082) (initial.indices 0)
  y : readMatrix final.memory (final.indices 91085) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 91083) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 17) (initial.indices 0)
  b : readMatrix final.memory (final.indices 91086) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91080) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
            readMatrix initial.memory (initial.indices 17) (initial.indices 0)
  memory_frame : ∀ x,x < initial.indices 31 ∨
    initial.indices 31+12*(initial.indices 0*initial.indices 0) ≤ x → final.memory x=initial.memory x
  high_indices : ∀ i,47200 ≤ i → i < 102000 ∨ 103000 ≤ i →
    i≠91084 → i≠91085 → i≠91086 → i≠91087 → final.indices i=initial.indices i
  real_frame : ∀ i,8 ≤ i → final.registers i=initial.registers i

theorem restored_result {initial current : MachineState}
    (h : NLARootSeedOriginalProductsLast.Result initial current) :
    Result initial (run restoreAssignments {current with pc:=0}) := by
  let final := run restoreAssignments {current with pc:=0}
  have hReset : Cache initial {current with pc:=0} :=
    ⟨h.ready.cache.values,h.ready.cache.zero,h.ready.cache.two⟩
  have sReset : Storage (initial.indices 0) (initial.indices 31) {current with pc:=0} :=
    ⟨h.ready.storage.ru,h.ready.storage.x,h.ready.storage.wl,h.ready.storage.y,
      h.ready.storage.intermediate,h.ready.storage.b,h.ready.storage.frontier⟩
  obtain ⟨hf,hx,hy,hb,he⟩ := restore_outputs hReset sReset
  have hm : final.memory=current.memory := run_memory restoreAssignments {current with pc:=0}
  have hr : final.registers=current.registers := run_reals restoreAssignments {current with pc:=0}
  refine ⟨restore_metadata hReset 0 (by decide) (by decide),
    restore_metadata hReset 4500 (by decide) (by decide),?_,hf,hx,hy,hb,he,?_,?_,?_,?_,?_,?_⟩
  · intro i hi hj h31
    have hSaved : ∀ j,15 ≤ j → j ≤ 35 → j∈savedIndices := by decide
    exact restore_metadata hReset i (hSaved i hi hj) h31
  · rw [hx,hm]
    exact h.x
  · rw [hy,hm]
    exact h.y
  · rw [hb,hm]
    exact h.b
  · intro x hx
    rw [hm]
    exact h.ready.memory x hx
  · intro i hi hout hX hY hB hEnd
    exact (restore_index_frame {current with pc:=0} i hi hX hY hB hEnd).trans
      (h.ready.high_indices i hi hout)
  · intro i hi
    rw [hr]
    exact h.ready.reals i hi

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.dimension,h.bits,h.metadata,h.frontier,h.x_pointer,h.y_pointer,h.b_pointer,h.live_frontier,
    h.x,h.y,h.b,h.memory_frame,h.high_indices,h.real_frame⟩

theorem originalProductsProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hS : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91083+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute originalProductsProgram ticks initial=some final ∧
      Halted originalProductsProgram final ∧ final.pc=size ∧
      ticks ≤ 500*(initial.indices 0+1)^3 ∧ Result initial final := by
  obtain ⟨ready,eReady,hReady⟩ := setup_ready initial
  obtain ⟨tFirst,first,eFirst,cFirst,hFirst⟩ :=
    NLARootSeedOriginalProductsFirst.first_products_correct initial ready hReady hR hL hU hW hS
  obtain ⟨tLast,last,eLast,cLast,hLast⟩ :=
    NLARootSeedOriginalProductsLast.last_products_correct initial first hFirst hV hT
  let restored := run restoreAssignments {last with pc:=0}
  have hRestore := program_correct restoreAssignments {last with pc:=0} rfl
  have eRestore : execute (program restoreAssignments) 28 {last with pc:=0}=some restored := by
    simpa only [assignment_lengths.2.2.1] using hRestore.1
  have eTail : ChainExecution [program restoreAssignments] last 29 restored :=
    .cons _ [] last restored restored 28 0 eRestore hRestore.2.1 (.nil restored)
  have e01 := NLARootSeedTriangularJoin.chain_append eReady _ _ _ eFirst
  have e02 := NLARootSeedTriangularJoin.chain_append e01 _ _ _ eLast
  have e03 := NLARootSeedTriangularJoin.chain_append e02 _ _ _ eTail
  let ticks := 36+tFirst+tLast+29
  have hSources : ([program saveAssignments,program storageAssignments]++
      NLARootSeedOriginalProductsFirst.firstSources++NLARootSeedOriginalProductsLast.lastSources++
        [program restoreAssignments])=sources := by
    simp only [sources,products,List.flatMap_cons,List.flatMap_nil,List.nil_append,
      NLARootSeedOriginalProductsFirst.firstSources,NLARootSeedOriginalProductsLast.lastSources,List.append_assoc]
  have hTrace : ChainExecution sources initial ticks restored := by
    rw [←hSources]
    exact e03
  let final := {restored with pc:=size}
  have hResult : Result initial restored := restored_result hLast
  have hResultFinal : Result initial final := by
    have h := hResult.pc_transfer initial.pc size
    simpa only [show {initial with pc:=initial.pc}=initial by cases initial;rfl] using h
  refine ⟨ticks,final,chain_executes hTrace hp,program_halted final rfl,rfl,?_,hResultFinal⟩
  have hPos : 0 < (initial.indices 0+1)^3 := pow_pos (by omega) 3
  dsimp only [ticks]
  omega

end NLARootSeedOriginalProductsExecution
end
