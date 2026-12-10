module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectMeaningWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectStateWork

@[expose] public section

/-! Actual execution from input node words and R_H words to V and R_H*V.
The only layout assumptions are that both input spans precede the live frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirectProduct
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLASeedEigenvectorDirectProgram NLASeedEigenvectorDirectSave
  NLASeedEigenvectorDirectState NLASeedEigenvectorDirectMeaning
  NLAMatrixMemoryRefinement

structure ProductResult (initial current : MachineState) : Prop where
  cache : Cache initial current
  vandermonde : readMatrix current.memory (initial.indices 31) (initial.indices 0)=
    descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0)
  product : readMatrix current.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0))
    (initial.indices 0)=readMatrix initial.memory (initial.indices 29) (initial.indices 0)*
      descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0)
  memory : ∀ x,x < initial.indices 31 ∨ initial.indices 31+4*(initial.indices 0*initial.indices 0) ≤ x →
    current.memory x=initial.memory x
  indices : ∀ i,90000 ≤ i → i < 98000 ∨ 100000 ≤ i → current.indices i=initial.indices i
  reals : ∀ i,12 ≤ i → current.registers i=initial.registers i

theorem product_execution (initial : MachineState) (hp : initial.pc=0)
    (hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31)
    (hLeft : initial.indices 29+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks current,execute eigenvectorProgram ticks initial=some current ∧ current.pc=address 4 ∧
      ticks ≤ 65*(initial.indices 0+1)^3+
        NLAOrdinaryRectangularProductProgram.clock (initial.indices 0) (initial.indices 0)+46 ∧
      ProductResult initial current := by
  let savedRaw:=run saveAssignments {initial with pc:=0}
  let saved:=callResult 0 1 savedRaw
  have hsRaw:=program_correct saveAssignments {initial with pc:=0} rfl
  have heSave : execute eigenvectorProgram 38 initial=some saved := by
    simpa only [save_length] using execute_call 0 1 (program saveAssignments) (by decide) rfl
      initial savedRaw (by simpa [address] using hp) saveAssignments.length hsRaw.1 hsRaw.2.1
  have hsValues:=save_values {initial with pc:=0}
  have hn : saved.indices 98000=initial.indices 0 := hsValues.2.2.2.2.2.2.2.2.1
  have hnode : saved.indices 98001=initial.indices 91051 := hsValues.2.2.2.2.2.2.2.2.2.1
  have hbase : saved.indices 98002=initial.indices 31 := hsValues.2.2.2.2.2.2.2.2.2.2
  have hsMemory : saved.memory=initial.memory := run_memory saveAssignments {initial with pc:=0}
  have hsReals : saved.registers=initial.registers := run_reals saveAssignments {initial with pc:=0}
  have hsCache : Cache initial saved := by
    have h:=(cache_saved {initial with pc:=0}).pc_transfer initial.pc (address 1)
    simpa only [saved,savedRaw,callResult,relocateState] using h
  obtain ⟨vTicks,vRaw,heVRaw,hhV,hpcV,hclockV,hVRaw⟩:=
    NLASeedDescendingVandermonde.vandermondeProgram_correct {saved with pc:=0} rfl
      (by rw [hn,hnode,hbase];exact hNodes)
  let vState:=callResult 1 2 vRaw
  have heV : execute eigenvectorProgram (vTicks+1) saved=some vState :=
    execute_call 1 2 NLASeedDescendingVandermondeProgram.vandermondeProgram (by decide) rfl
      saved vRaw rfl vTicks heVRaw hhV
  have hV : NLASeedDescendingVandermonde.Result saved vState :=
    ⟨hVRaw.words,hVRaw.memory_frame,hVRaw.index_frame,hVRaw.real_frame⟩
  have hvCache : Cache initial vState :=
    hsCache.transfer (fun i hi=>hV.index_frame i (Or.inr (by omega)))
  have hvMeaning:=vandermonde_meaning initial saved vState hn hnode hbase hsMemory hV
  have hvMemory (x : ℕ) (hx : x < initial.indices 31 ∨
      initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ x) :
      vState.memory x=initial.memory x := by
    have h:=hV.memory_frame x (by rw [hn,hbase];exact hx)
    exact h.trans (congrFun hsMemory x)
  let matrixRaw:=run matrixAssignments {vState with pc:=0}
  let matrixReady:=callResult 2 3 matrixRaw
  have hmRaw:=program_correct matrixAssignments {vState with pc:=0} rfl
  have heMatrixSetup : execute eigenvectorProgram 6 vState=some matrixReady :=
    execute_call 2 3 (program matrixAssignments) (by decide) rfl vState matrixRaw rfl 5 hmRaw.1 hmRaw.2.1
  have hmCache : Cache initial matrixReady :=
    hvCache.transfer (fun i hi=>matrix_index_frame _ i (Or.inr (by omega)))
  have hmABI:=matrix_abi hvCache
  have hmN : matrixReady.indices 47000=initial.indices 0 := hmABI.1
  have hmN' : matrixReady.indices 47001=initial.indices 0 := hmABI.2.1
  have hmLeft : matrixReady.indices 47002=initial.indices 29 := hmABI.2.2.1
  have hmRight : matrixReady.indices 47003=initial.indices 31 := hmABI.2.2.2.1
  have hmOutput : matrixReady.indices 47004=initial.indices 31+2*(initial.indices 0*initial.indices 0) := hmABI.2.2.2.2
  have hmMemory : matrixReady.memory=vState.memory := run_memory matrixAssignments {vState with pc:=0}
  have hmReals : matrixReady.registers=vState.registers := run_reals matrixAssignments {vState with pc:=0}
  obtain ⟨pRaw,hePRaw,hhP,hpcP,hpN,hpOutput,hpEnd,hpMeaning,hpMemory,hpIndices,hpReals⟩:=
    NLARootSeedOrdinaryMatrixProduct.squareProgram_correct (initial.indices 0) (initial.indices 29)
      (initial.indices 31) (initial.indices 31+2*(initial.indices 0*initial.indices 0))
      {matrixReady with pc:=0} rfl hmN hmN' hmLeft hmRight hmOutput (by omega) le_rfl
  let current:=callResult 3 4 pRaw
  have heP : execute eigenvectorProgram
      (NLAOrdinaryRectangularProductProgram.clock (initial.indices 0) (initial.indices 0)+1)
      matrixReady=some current :=
    execute_call 3 4 NLAOrdinaryRectangularProductProgram.matrixProgram (by decide) rfl
      matrixReady pRaw rfl _ hePRaw hhP
  have he01:=NLAScalarTrialSelector.execute_trans eigenvectorProgram 38 (vTicks+1)
    initial saved vState heSave heV
  have he02:=NLAScalarTrialSelector.execute_trans eigenvectorProgram _ 6
    initial vState matrixReady he01 heMatrixSetup
  have he03:=NLAScalarTrialSelector.execute_trans eigenvectorProgram _ _
    initial matrixReady current he02 heP
  refine ⟨38+(vTicks+1)+6+(NLAOrdinaryRectangularProductProgram.clock (initial.indices 0) (initial.indices 0)+1),
    current,he03,rfl,?_,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hn] at hclockV
    omega
  · exact hmCache.transfer (fun i hi=>hpIndices i (by omega))
  · have h:=matrix_prefix (initial.indices 0) (initial.indices 31)
        (initial.indices 31+2*(initial.indices 0*initial.indices 0))
        matrixReady.memory current.memory le_rfl (fun x hx=>hpMemory x (Or.inl hx))
    rw [h,hmMemory]
    exact hvMeaning
  · have hleftMeaning : readMatrix matrixReady.memory (initial.indices 29) (initial.indices 0)=
        readMatrix initial.memory (initial.indices 29) (initial.indices 0) := by
      apply matrix_prefix _ _ (initial.indices 31) _ _ hLeft
      intro x hx
      rw [hmMemory]
      exact hvMemory x (Or.inl hx)
    change readMatrix pRaw.memory _ _=_
    rw [hpMeaning,hleftMeaning,hmMemory,hvMeaning]
  · intro x hx
    have hmOutside : x < initial.indices 31+2*(initial.indices 0*initial.indices 0) ∨
        initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤ x := by
      rcases hx with hx|hx <;> omega
    have hvOutside : x < initial.indices 31 ∨
        initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ x := by
      rcases hx with hx|hx <;> omega
    exact (hpMemory x hmOutside).trans ((congrFun hmMemory x).trans (hvMemory x hvOutside))
  · intro i hi hj
    have hvi : vState.indices i=saved.indices i := by
      apply hV.index_frame
      rcases hj with hj|hj
      · exact Or.inl ⟨by omega,by omega,by omega⟩
      · exact Or.inr (by omega)
    have hsi : saved.indices i=initial.indices i :=
      save_index_frame {initial with pc:=0} i hj
    exact (hpIndices i (by omega)).trans
      ((matrix_index_frame _ i (Or.inr (by omega))).trans (hvi.trans hsi))
  · intro i hi
    exact (hpReals i (by omega)).trans
      ((congrFun hmReals i).trans ((hV.real_frame i hi).trans (congrFun hsReals i)))

end NLASeedEigenvectorDirectProduct
end
