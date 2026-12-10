module

public import SpectralRegularisation.Implementation.UniformThinProductBlockGeometryWork
public import SpectralRegularisation.Implementation.UniformThinProductControlWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductGridInvariant
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformThinProductProgram NLAUniformThinProductSetup NLAUniformThinProductGeometry
open NLAUniformThinProductInitialization NLAUniformThinProductScatter NLAUniformThinProductBlockGeometry
open NLAUniformThinProductControl NLAMatrixMemoryRefinement NLAThinProductBlocking

def workspaceEnd (q R n w a b out : ℕ) : ℕ := NLAUniformMatrixRoot.workspaceEnd q R w
  (tileA n w a b out) (tileB n w a b out) (tileC n w a b out)

theorem workspace_covers_output (q R n w a b out : ℕ) :
    freshBase n w a b out+2*paddedOrder n w*paddedOrder n w ≤ workspaceEnd q R n w a b out := by
  have hCover := NLAMatrixRootSetup.rawEnd_covers w (tileA n w a b out) (tileB n w a b out) (tileC n w a b out)
  have hOrder := tile_ordered n w a b out
  unfold workspaceEnd NLAUniformMatrixRoot.workspaceEnd tileA at *
  omega

structure GridInvariant (q R n w a b out row column : ℕ) (initial s : MachineState) : Prop
    extends Caches n w a b out s where
  blocks : ∀ u < blockCount n w, ∀ v < blockCount n w,
    readBlock s.memory (freshBase n w a b out) (paddedOrder n w) w u v =
      if u < row ∨ u = row ∧ v < column then
        tileProduct (NLAThinTileInputs.readLeft initial.memory a n w) (NLAThinTileInputs.readRight initial.memory b n w) u v else 0
  memory : ∀ x, x < freshBase n w a b out ∨ workspaceEnd q R n w a b out ≤ x → s.memory x = initial.memory x

theorem GridInvariant.transfer {q R n w a b out row column : ℕ} {initial s t : MachineState}
    (h : GridInvariant q R n w a b out row column initial s) (hCache : Caches n w a b out t)
    (hm : t.memory = s.memory) : GridInvariant q R n w a b out row column initial t := by
  refine ⟨hCache,?_,?_⟩
  · intro u hu v hv;rw [hm];exact h.blocks u hu v hv
  · intro x hx;rw [hm];exact h.memory x hx

theorem block_low_frame (before after : ℕ → ℝ) (n w a b out stop row column : ℕ)
    (hEnd : freshBase n w a b out+2*paddedOrder n w*paddedOrder n w ≤ stop)
    (hLow : ∀ x, x < stop → after x = before x) (hRow : row < blockCount n w) (hColumn : column < blockCount n w) :
    readBlock after (freshBase n w a b out) (paddedOrder n w) w row column =
      readBlock before (freshBase n w a b out) (paddedOrder n w) w row column := by
  ext r c
  simp only [readBlock_cell]
  have hr := block_end_le n w row hRow
  have hc := block_end_le n w column hColumn
  exact NLAThinTileProduct.readCell_low_frame before after (freshBase n w a b out)
    (paddedOrder n w) (paddedOrder n w) stop hEnd hLow
      ⟨row*w+r.val,by omega⟩ ⟨column*w+c.val,by omega⟩

theorem initial_grid_invariant (q R n w a b out : ℕ) (initial s : MachineState)
    (hCache : Caches n w a b out s) (hZero : readMatrix s.memory (freshBase n w a b out) (paddedOrder n w) = 0)
    (hMemory : ∀ x, x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*paddedOrder n w ≤ x → s.memory x = initial.memory x) :
    GridInvariant q R n w a b out 0 0 initial s := by
  refine ⟨hCache,?_,?_⟩
  · intro u hu v hv
    simp only [Nat.not_lt_zero,or_false,and_false,ite_false]
    ext r c
    have hr := block_end_le n w u hu
    have hc := block_end_le n w v hv
    have hEntry := congrFun (congrFun hZero ⟨u*w+r.val,by omega⟩) ⟨v*w+c.val,by omega⟩
    simpa only [NLAThinTileInputs.readMatrix_cell,readBlock_cell,Matrix.zero_apply] using hEntry
  · intro x hx
    exact hMemory x (by have h := workspace_covers_output q R n w a b out;omega)

theorem tile_scatter_step {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b out row column : ℕ) (initial s : MachineState) (hpc : s.pc = address scheme 6)
    (h : GridInvariant q R n w a b out row column initial s)
    (hRow : s.indices 1613 = row) (hColumn : s.indices 1614 = column)
    (hR : row < blockCount n w) (hC : column < blockCount n w) :
    ∃ ticks final, execute (thinProductProgram scheme) ticks s = some final ∧ final.pc = address scheme 8 ∧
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
  have hBefore : freshBase n w a b out+2*paddedOrder n w*paddedOrder n w ≤ tileA n w a b out := by unfold tileA;omega
  have hBlock (u v : ℕ) (hu : u < blockCount n w) (hv : v < blockCount n w) :
      readBlock middle.memory (freshBase n w a b out) (paddedOrder n w) w u v =
        readBlock s.memory (freshBase n w a b out) (paddedOrder n w) w u v :=
    block_low_frame s.memory tile.memory n w a b out (tileA n w a b out) u v hBefore
      (by intro x hx;exact hmTile x (Or.inl hx)) hu hv
  have hEnds := fresh_covers n w a b out
  have hLeft := NLAThinTileProduct.readLeft_low_frame initial.memory s.memory a n w (freshBase n w a b out) hEnds.1
    (by intro x hx;exact h.memory x (Or.inl hx))
  have hRight := NLAThinTileProduct.readRight_low_frame initial.memory s.memory b n w (freshBase n w a b out) hEnds.2.1
    (by intro x hx;exact h.memory x (Or.inl hx))
  rw [hLeft,hRight] at hProduct
  have hOld : readBlock middle.memory (freshBase n w a b out) (paddedOrder n w) w row column = 0 := by
    rw [hBlock row column hR hC,h.blocks row hR column hC]
    simp
  have hNew : readBlock result.memory (freshBase n w a b out) (paddedOrder n w) w row column =
      tileProduct (NLAThinTileInputs.readLeft initial.memory a n w) (NLAThinTileInputs.readRight initial.memory b n w) row column := by
    ext r c
    have hv := hValues r c
    rw [hOld] at hv
    change _ = (0 : Matrix (Fin w) (Fin w) ℂ) r c+readMatrix tile.memory (tileC n w a b out) w r c at hv
    rw [hProduct] at hv
    simpa only [Matrix.zero_apply,zero_add] using hv
  have hFinalInvariant : GridInvariant q R n w a b out row (column+1) initial final := by
    refine ⟨cache_with_pc hResultCache (address scheme 8),?_,?_⟩
    · intro u hu v hv
      change readBlock result.memory _ _ _ u v = _
      by_cases huEq : u = row
      · by_cases hvEq : v = column
        · subst u;subst v
          simpa using hNew
        · have hPreserved := scatter_preserves_other_block n w (freshBase n w a b out) row column u v hC hv
            (Or.inr hvEq) middle.memory result.memory hmScatter
          rw [hPreserved,hBlock u v hu hv,h.blocks u hu v hv]
          have hPred : (u < row ∨ u = row ∧ v < column) ↔ (u < row ∨ u = row ∧ v < column+1) := by omega
          simp only [hPred]
      · have hPreserved := scatter_preserves_other_block n w (freshBase n w a b out) row column u v hC hv
          (Or.inl huEq) middle.memory result.memory hmScatter
        rw [hPreserved,hBlock u v hu hv,h.blocks u hu v hv]
        have hPred : (u < row ∨ u = row ∧ v < column) ↔ (u < row ∨ u = row ∧ v < column+1) := by omega
        simp only [hPred]
    · intro x hx
      have hOutside : x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*paddedOrder n w ≤ x := by
        have hEnd := workspace_covers_output q R n w a b out
        omega
      have hScatterFrame := hmScatter x (scatter_frame_outside_output n w a b out row column x hR hC hOutside)
      have hTileFrame := hmTile x (by unfold workspaceEnd at hx;have hOrder := tile_ordered n w a b out;omega)
      exact hScatterFrame.trans (hTileFrame.trans (h.memory x hx))
  refine ⟨tTile+tScatter,final,?_,rfl,by omega,hFinalInvariant,hResultRow,hResultColumn,?_,?_⟩
  · rw [execute_add,heTile,Option.bind_some]
    exact heScatter
  · intro i hi
    exact (hiHigh i hi).trans (hiTile i hi)
  · intro i hi
    exact (hrScatter i hi).trans (hrTile i hi)

end NLAUniformThinProductGridInvariant
