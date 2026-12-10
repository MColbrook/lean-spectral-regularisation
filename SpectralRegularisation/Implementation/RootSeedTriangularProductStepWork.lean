module

public import SpectralRegularisation.Implementation.RootSeedTriangularStateWork
public import SpectralRegularisation.Implementation.RootSeedTriangularJoinWork

@[expose] public section

/-! One actual fixed ordinary matrix call with its actual ABI setter.
This helper constructs the source execution, preserving all protected
metadata and retaining the exact output memory frame for later stages. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularProductStep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedTriangularProgram NLARootSeedTriangularCache
  NLARootSeedTriangularState

theorem product_step (n output base lower upper left right destination : ℕ)
    (initial input : MachineState) (args : List Assignment)
    (hArgs : args ∈ [firstProductAssignments,secondProductAssignments])
    (hCache : Cache initial input) (hStorage : Storage n output base input)
    (hABI : (run args {input with pc:=0}).indices 47000=n ∧
      (run args {input with pc:=0}).indices 47001=n ∧
      (run args {input with pc:=0}).indices 47002=left ∧
      (run args {input with pc:=0}).indices 47003=right ∧
      (run args {input with pc:=0}).indices 47004=destination)
    (hLeft : left+2*(n*n) ≤ destination) (hRight : right+2*(n*n) ≤ destination)
    (hLower : lower ≤ destination) (hUpper : destination+2*(n*n) ≤ upper) :
    ∃ ticks final,ChainExecution [program args,NLAOrdinaryRectangularProductProgram.matrixProgram]
        input ticks final ∧ ticks ≤ 60*(n+1)^3 ∧ Cache initial final ∧
      Storage n output base final ∧
      readMatrix final.memory destination n=readMatrix input.memory left n*readMatrix input.memory right n ∧
      (∀ a,a < destination ∨ destination+2*(n*n) ≤ a → final.memory a=input.memory a) ∧
      Frame lower upper input final := by
  have hLength : args.length=5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl <;> decide
  have hSetters : args ∈ [conjugateAssignments,rowsAssignments,firstProductAssignments,
      secondProductAssignments,restoreAssignments] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs ⊢
    tauto
  have hAllSetters : args ∈ [saveAssignments,storageAssignments,conjugateAssignments,rowsAssignments,
      firstProductAssignments,secondProductAssignments,restoreAssignments] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs ⊢
    tauto
  let prepared := run args {input with pc:=0}
  have hSetup := program_correct args {input with pc:=0} rfl
  have hSetupExec : execute (program args) 5 {input with pc:=0}=some prepared := by
    simpa only [hLength] using hSetup.1
  have hProtectedSetup := setters_protected args hSetters {input with pc:=0}
  have hCacheReset : Cache initial {input with pc:=0} := hCache.transfer (fun _ _ => rfl)
  have hCachePrepared : Cache initial prepared :=
    NLARootSeedTriangularState.Cache.protected_transfer hCacheReset hProtectedSetup
  have hStoragePrepared := (hStorage.pc_transfer 0).transfer hProtectedSetup
  have hMemoryPrepared : prepared.memory=input.memory := run_memory args {input with pc:=0}
  obtain ⟨final,he,hh,hpcFinal,_,_,_,hProduct,hMemory,hIndices,hReals⟩ :=
    NLARootSeedOrdinaryMatrixProduct.squareProgram_correct n left right destination {prepared with pc:=0}
      rfl hABI.1 hABI.2.1 hABI.2.2.1 hABI.2.2.2.1 hABI.2.2.2.2 hLeft hRight
  have hProtectedProduct : ∀ i,ProtectedIndex i → final.indices i=prepared.indices i := by
    intro i hi
    exact hIndices i (by unfold ProtectedIndex at hi;omega)
  have hCacheFinal := NLARootSeedTriangularState.Cache.protected_transfer hCachePrepared hProtectedProduct
  have hStorageFinal := hStoragePrepared.transfer hProtectedProduct
  have hMemoryFinal : ∀ a,a < destination ∨ destination+2*(n*n) ≤ a → final.memory a=input.memory a := by
    intro a ha
    exact (hMemory a ha).trans (congrFun hMemoryPrepared a)
  have hProductFinal : readMatrix final.memory destination n=readMatrix input.memory left n*readMatrix input.memory right n := by
    simpa only [hMemoryPrepared] using hProduct
  have hFrameSetup : Frame lower upper input prepared := by
    have hf := ssa_frame lower upper args {input with pc:=0} hAllSetters
    exact ⟨hf.memory,hf.indices,hf.reals⟩
  have hFrameProduct : Frame lower upper prepared final := by
    have hf : Frame lower upper {prepared with pc:=0} final := by
      apply Frame.of_kernel hLower hUpper hMemory
      · intro i hi
        exact hIndices i (by unfold StableIndex at hi;omega)
      · intro i hi
        exact hReals i (by omega)
    exact ⟨hf.memory,hf.indices,hf.reals⟩
  refine ⟨5+1+(NLAOrdinaryRectangularProductProgram.clock n n+1+0),final,?_,?_,
    hCacheFinal,hStorageFinal,hProductFinal,hMemoryFinal,hFrameSetup.trans hFrameProduct⟩
  · exact .cons _ _ input prepared final 5 _ hSetupExec hSetup.2.1
      (.cons _ [] prepared final final (NLAOrdinaryRectangularProductProgram.clock n n) 0 he hh (.nil final))
  · have hc := NLARootSeedOrdinaryMatrixProduct.squareClock_le n
    have hp : 0 < (n+1)^3 := pow_pos (by omega) 3
    omega

end NLARootSeedTriangularProductStep
end
