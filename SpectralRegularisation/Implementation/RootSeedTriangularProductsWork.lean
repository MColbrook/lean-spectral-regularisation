module

public import SpectralRegularisation.Implementation.RootSeedTriangularProductDataWork

@[expose] public section

/-! Two actual ordinary cubic multiplications write WH and then T=WHU.
The original H is read from its saved pointer34 and the unchanged prefix.
No multiplication trace or matrix value is supplied as an assumption. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularProducts
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler Matrix
  NLAMatrixMemoryRefinement NLARootSeedTriangularProgram NLARootSeedTriangularCache
  NLARootSeedTriangularState NLARootSeedTriangularViews NLARootSeedPhysicalGramVector
  NLARootSeedGramMatrices NLARootSeedTriangularProductStep NLARootSeedTriangularProductData

theorem products_correct (n source output : ℕ) (initial input : MachineState)
    (hn : initial.indices 0=n) (hHSpan : initial.indices 34+2*(n*n) ≤ output)
    (h : NLARootSeedTriangularDual.Result n source output initial input) :
    ∃ ticks final,ChainExecution [program firstProductAssignments,
        NLAOrdinaryRectangularProductProgram.matrixProgram,program secondProductAssignments,
        NLAOrdinaryRectangularProductProgram.matrixProgram] input ticks final ∧
      ticks ≤ 120*(n+1)^3 ∧ Result n source output initial final := by
  let base := output+2*(n*n)+4*n
  let dualBase := base+2*(n*n)
  let intermediate := base+4*(n*n)
  let triangular := base+6*(n*n)
  let upper := output+10*(n*n)+4*n
  have hCacheReset : Cache initial {input with pc:=0} := h.cache.transfer (fun _ _ => rfl)
  have hABI1 := firstProduct_values hCacheReset hn (h.storage.pc_transfer 0)
  obtain ⟨ticks1,middle,hTrace1,hClock1,hCache1,hStorage1,hProduct1,hMemory1,hFrame1⟩ :=
    product_step n output base output upper dualBase (initial.indices 34) intermediate
      initial input firstProductAssignments (by simp) h.cache h.storage hABI1
      (by dsimp [dualBase,intermediate];omega)
      (by dsimp [intermediate,base];omega) (by dsimp [intermediate,base];omega)
      (by dsimp [intermediate,base,upper];omega)
  have hMiddle : NLARootSeedTriangularDual.Result n source output initial middle :=
    dual_transfer n source output intermediate initial input middle h
      (by dsimp [intermediate,base];omega) (fun a ha => hMemory1 a (Or.inl ha)) hCache1 hStorage1 hFrame1
  have hColumns1 : outputColumn n output middle.memory=outputColumn n output input.memory := by
    funext i
    exact output_column_prefix_eq n output intermediate middle.memory input.memory
      (by dsimp [intermediate,base];omega) (fun a ha => hMemory1 a (Or.inl ha)) i
  have hHInput : readMatrix input.memory (initial.indices 34) n=readMatrix initial.memory (initial.indices 34) n :=
    readMatrix_prefix_eq n (initial.indices 34) output input.memory initial.memory hHSpan
      (fun a ha => h.frame.memory a (Or.inl ha))
  have hDualInput : readMatrix input.memory dualBase n=dual (outputColumn n output input.memory) := by
    convert h.dual using 1 <;> dsimp [dualBase,base] <;> congr 1 <;> ring
  have hIntermediate : readMatrix middle.memory intermediate n=
      dual (outputColumn n output middle.memory)*readMatrix initial.memory (initial.indices 34) n := by
    rw [hProduct1,hDualInput,hHInput,hColumns1]
  have hCacheMiddleReset : Cache initial {middle with pc:=0} := hMiddle.cache.transfer (fun _ _ => rfl)
  have hABI2 := secondProduct_values hCacheMiddleReset hn (hMiddle.storage.pc_transfer 0)
  obtain ⟨ticks2,final,hTrace2,hClock2,hCache2,hStorage2,hProduct2,hMemory2,hFrame2⟩ :=
    product_step n output base output upper intermediate base triangular
      initial middle secondProductAssignments (by simp) hMiddle.cache hMiddle.storage hABI2
      (by dsimp [intermediate,triangular];omega) (by dsimp [triangular];omega)
      (by dsimp [triangular,base];omega) (by dsimp [triangular,base,upper];omega)
  have hFinal : NLARootSeedTriangularDual.Result n source output initial final :=
    dual_transfer n source output triangular initial middle final hMiddle
      (by dsimp [triangular,base];omega) (fun a ha => hMemory2 a (Or.inl ha)) hCache2 hStorage2 hFrame2
  have hColumns2 : outputColumn n output final.memory=outputColumn n output middle.memory := by
    funext i
    exact output_column_prefix_eq n output triangular final.memory middle.memory
      (by dsimp [triangular,base];omega) (fun a ha => hMemory2 a (Or.inl ha)) i
  have hTriangular : readMatrix final.memory triangular n=
      conjugated (readMatrix initial.memory (initial.indices 34) n) (outputColumn n output final.memory) := by
    rw [hProduct2,hIntermediate,hMiddle.unitary,hColumns2]
    rfl
  refine ⟨ticks1+ticks2,final,?_,by omega,⟨hFinal,?_⟩⟩
  · exact NLARootSeedTriangularJoin.chain_append hTrace1 _ final ticks2 hTrace2
  · convert hTriangular using 1 <;> dsimp [triangular,base] <;> congr 1 <;> ring

end NLARootSeedTriangularProducts
end
