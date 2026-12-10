module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateControlWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateReadyWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateWriteback
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData
open NLAPolynomialTileAccumulateControl NLAPolynomialTileAccumulateReady

theorem writeback_execute (L : Layout) (s : MachineState)
    (hpc : s.pc=address 6) (hc : Cached L s) (hCols : L.cols ≤ L.order)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count)  ≤  L.temporary) :
    ∃ ticks t, execute tileProgram ticks s=some t ∧ t.pc=address 8 ∧
      ticks  ≤  copiedRows L*(12*rowStride L+16)+33 ∧ Cached L t ∧
      NLAStridedRowCopyData.Copied s.memory t.memory (L.order*L.count) (rowStride L)
        L.temporary (destinationStart L) (copiedRows L) (rowStride L) ∧
      (∀ z, z < destinationStart L ∨ destinationStart L+copiedRows L*(2*rowStride L) ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hWrites : ∀ a∈writebackAssignments, destination a < 13400 := by
    simp [writebackAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx⟩ := assignments_execute L writebackAssignments 6 7
    (by decide) rfl hWrites s hpc hc
  have hReady : ready.indices 0=copiedRows L ∧ ready.indices 1=rowStride L ∧
      ready.indices 2=L.order*L.count ∧ ready.indices 3=rowStride L ∧
      ready.indices 15=L.temporary ∧ ready.indices 16=destinationStart L := by
    simpa only [hidx] using writeback_ready L s hc
  obtain ⟨tc,u,hec,hhc,hpu,htc,hw,h0,h1,h15,h16,hm,hic,hrc⟩ :=
    NLAStridedRowCopyExecution.rowCopyProgram_correct (copiedRows L) (rowStride L)
      (L.order*L.count) (rowStride L) L.temporary (destinationStart L) {ready with pc:=0}
      rfl hReady.1 hReady.2.1 hReady.2.2.1 hReady.2.2.2.1 hReady.2.2.2.2.1 hReady.2.2.2.2.2
      (writeback_width L hCols) (by rfl) (writeback_separate L hBefore)
  have hCall := execute_call 7 8 NLAStridedRowCopyProgram.rowCopyProgram (by decide)
    rfl ready u hpr tc hec hhc
  have hExec : execute tileProgram (7+(tc+1)) s=some (callResult 7 8 u) := by
    rw [execute_add,show execute tileProgram 7 s=some ready by simpa [writebackAssignments] using hs,
      Option.bind_some]
    exact hCall
  refine ⟨7+(tc+1),callResult 7 8 u,hExec,rfl,by omega,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · apply cached_transfer L ready _ hcr
    intro i hi
    exact hic i (by omega)
  · simpa only [hsm,callResult,relocateState] using hw
  · intro z hz
    exact (hm z hz).trans (congrFun hsm z)

end NLAPolynomialTileAccumulateWriteback
