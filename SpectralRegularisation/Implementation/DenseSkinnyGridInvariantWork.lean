module

public import SpectralRegularisation.Implementation.DenseSkinnyOutputViewsWork
public import SpectralRegularisation.Implementation.DenseSkinnyControlWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyGridInvariant
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLADenseSkinnyProgram NLADenseSkinnySetup NLADenseSkinnyGeometry
open NLADenseSkinnyInitialization NLADenseSkinnyScatter NLADenseSkinnyOutputViews
open NLADenseSkinnyControl NLADenseSkinnyBlockSum NLAThinProductBlocking

def workspaceEnd (q R n w a b out : ℕ) : ℕ := NLAUniformMatrixRoot.workspaceEnd q R w
  (tileA n w a b out) (tileB n w a b out) (tileC n w a b out)

theorem workspace_covers_output (q R n w a b out : ℕ) :
    freshBase n w a b out+2*paddedOrder n w*w ≤ workspaceEnd q R n w a b out := by
  have hCover := NLAMatrixRootSetup.rawEnd_covers w (tileA n w a b out) (tileB n w a b out) (tileC n w a b out)
  have hOrder := tile_ordered n w a b out
  unfold workspaceEnd NLAUniformMatrixRoot.workspaceEnd tileA at *
  omega

structure GridInvariant (q R n w a b out row column : ℕ) (initial s : MachineState) : Prop
    extends Caches n w a b out s where
  blocks : ∀ u < blockCount n w,
    outputBlock s.memory (freshBase n w a b out) w u =
      if u < row then cumulative (NLADenseSkinnyTileInputs.readDense initial.memory a n)
        (NLADenseSkinnyTileInputs.readSkinny initial.memory b n w) u (blockCount n w)
      else if u = row then cumulative (NLADenseSkinnyTileInputs.readDense initial.memory a n)
        (NLADenseSkinnyTileInputs.readSkinny initial.memory b n w) u column else 0
  memory : ∀ x, x < freshBase n w a b out ∨ workspaceEnd q R n w a b out ≤ x → s.memory x = initial.memory x

theorem GridInvariant.transfer {q R n w a b out row column : ℕ} {initial s t : MachineState}
    (h : GridInvariant q R n w a b out row column initial s) (hCache : Caches n w a b out t)
    (hm : t.memory = s.memory) : GridInvariant q R n w a b out row column initial t := by
  refine ⟨hCache,?_,?_⟩
  · intro u hu;rw [hm];exact h.blocks u hu
  · intro x hx;rw [hm];exact h.memory x hx

theorem initial_grid_invariant (q R n w a b out : ℕ) (initial s : MachineState)
    (hCache : Caches n w a b out s)
    (hZero : NLADenseSkinnyTileInputs.readSkinny s.memory (freshBase n w a b out) (paddedOrder n w) w = 0)
    (hMemory : ∀ x, x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*w ≤ x → s.memory x = initial.memory x) :
    GridInvariant q R n w a b out 0 0 initial s := by
  refine ⟨hCache,?_,?_⟩
  · intro u hu
    rw [outputBlock_zero s.memory n w (freshBase n w a b out) u hu hZero]
    simp [cumulative_zero]
  · intro x hx
    exact hMemory x (by have h := workspace_covers_output q R n w a b out;omega)

theorem tile_scatter_step {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b out row column : ℕ) (initial s : MachineState) (hpc : s.pc = address scheme 6)
    (h : GridInvariant q R n w a b out row column initial s)
    (hRow : s.indices 1613 = row) (hColumn : s.indices 1614 = column)
    (hR : row < blockCount n w) (hC : column < blockCount n w) :
    ∃ ticks final, execute (denseSkinnyProgram scheme) ticks s = some final ∧ final.pc = address scheme 8 ∧
      ticks ≤ NLAThinTileInputs.tileClock q R w+32*(w*w+1)+15 ∧
      GridInvariant q R n w a b out row (column+1) initial final ∧
      final.indices 1613 = row ∧ final.indices 1614 = column ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tTile,tile,hTile,htTile,hTileCache,hTileRow,hTileColumn,hProduct,hmTile,hiTile,hrTile⟩ :=
    tile_call_trace scheme hq n w a b out row column s h.toCaches hRow hColumn
  have heTile := execute_sources scheme 6 tTile (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources]) s tile hpc hTile
  let middle : MachineState := {tile with pc := address scheme 7}
  have hMiddleCache := cache_with_pc hTileCache (address scheme 7)
  obtain ⟨tScatter,result,hScatter,htScatter,hResultCache,hResultRow,hResultColumn,hValues,hmScatter,hiScatter,hiHigh,hrScatter⟩ :=
    scatter_trace scheme n w a b out row column middle hMiddleCache hTileRow hTileColumn hR hC
  have heScatter := execute_sources scheme 7 tScatter (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources]) middle result rfl hScatter
  let final : MachineState := {result with pc := address scheme 8}
  have hBefore : freshBase n w a b out+2*paddedOrder n w*w ≤ tileA n w a b out := by unfold tileA;omega
  have hBlock (u : ℕ) (hu : u < blockCount n w) :
      outputBlock middle.memory (freshBase n w a b out) w u =
        outputBlock s.memory (freshBase n w a b out) w u :=
    outputBlock_low_frame s.memory tile.memory n w (freshBase n w a b out) (tileA n w a b out) u hu hBefore
      (by intro x hx;exact hmTile x (Or.inl hx))
  have hEnds := fresh_covers n w a b out
  have hLeft := NLADenseSkinnyTileInputs.readDense_low_frame initial.memory s.memory a n
    (freshBase n w a b out) hEnds.1 (by intro x hx;exact h.memory x (Or.inl hx))
  have hRight := NLADenseSkinnyTileInputs.readSkinny_low_frame initial.memory s.memory b n w
    (freshBase n w a b out) hEnds.2.1 (by intro x hx;exact h.memory x (Or.inl hx))
  rw [hLeft,hRight] at hProduct
  have hOld : outputBlock middle.memory (freshBase n w a b out) w row =
      cumulative (NLADenseSkinnyTileInputs.readDense initial.memory a n)
        (NLADenseSkinnyTileInputs.readSkinny initial.memory b n w) row column := by
    rw [hBlock row hR,h.blocks row hR]
    simp
  have hNew : outputBlock result.memory (freshBase n w a b out) w row =
      cumulative (NLADenseSkinnyTileInputs.readDense initial.memory a n)
        (NLADenseSkinnyTileInputs.readSkinny initial.memory b n w) row (column+1) := by
    ext r c
    have hv := hValues r c
    change outputBlock result.memory _ _ row r c = outputBlock middle.memory _ _ row r c+
      NLAMatrixMemoryRefinement.readMatrix tile.memory (tileC n w a b out) w r c at hv
    rw [hOld,hProduct] at hv
    simpa only [cumulative_succ,Matrix.add_apply] using hv
  have hFinalInvariant : GridInvariant q R n w a b out row (column+1) initial final := by
    refine ⟨cache_with_pc hResultCache (address scheme 8),?_,?_⟩
    · intro u hu
      change outputBlock result.memory _ _ u = _
      by_cases huEq : u = row
      · subst u;simpa using hNew
      · have hPreserved := scatter_preserves_other_block middle.memory result.memory
          (freshBase n w a b out) w row u huEq hmScatter
        rw [hPreserved,hBlock u hu,h.blocks u hu]
        simp only [huEq,ite_false]
    · intro x hx
      have hOutside : x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*w ≤ x := by
        have hEnd := workspace_covers_output q R n w a b out
        omega
      have hScatterFrame := hmScatter x (scatter_frame_outside_output n w a b out row x hR hOutside)
      have hTileFrame := hmTile x (by unfold workspaceEnd at hx;have hOrder := tile_ordered n w a b out;omega)
      exact hScatterFrame.trans (hTileFrame.trans (h.memory x hx))
  refine ⟨tTile+tScatter,final,?_,rfl,by omega,hFinalInvariant,hResultRow,hResultColumn,?_,?_⟩
  · rw [execute_add,heTile,Option.bind_some]
    exact heScatter
  · intro i hi
    exact (hiHigh i hi).trans (hiTile i hi)
  · intro i hi
    exact (hrScatter i hi).trans (hrTile i hi)

end NLADenseSkinnyGridInvariant
