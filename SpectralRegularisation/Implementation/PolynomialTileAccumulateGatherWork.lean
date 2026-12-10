module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateControlWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateReadyWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateGather
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData
open NLAPolynomialTileAccumulateControl NLAPolynomialTileAccumulateReady

theorem gather_execute (L : Layout) (s : MachineState)
    (hpc : s.pc=address 1) (hc : Cached L s)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count)  ≤  L.temporary) :
    ∃ ticks t, execute tileProgram ticks s=some t ∧ t.pc=address 3 ∧
      ticks  ≤  L.order*L.order*(20*L.count+41)+58 ∧ Cached L t ∧
      NLABatchedPolynomialWindowData.Completed (windowLayout L) t.memory s.memory (L.order*L.order) ∧
      (∀ z, z < L.temporary ∨ temporaryEnd L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hWrites : ∀ a∈gatherAssignments, destination a < 13400 := by
    simp [gatherAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx⟩ := assignments_execute L gatherAssignments 1 2
    (by decide) rfl hWrites s hpc hc
  have hReady := gather_ready L s hc
  have hi : NLABatchedPolynomialWindowData.Inputs (windowLayout L) {ready with pc:=0} := by
    constructor
    · simpa only [hidx] using hReady.outRows
    · simpa only [hidx] using hReady.sourceRows
    · simpa only [hidx] using hReady.sourceCols
    · simpa only [hidx] using hReady.sourceCount
    · simpa only [hidx] using hReady.outCount
    · simpa only [hidx] using hReady.rowStart
    · simpa only [hidx] using hReady.colStart
    · simpa only [hidx] using hReady.rowStride
    · simpa only [hidx] using hReady.colStride
    · simpa only [hidx] using hReady.rowCap
    · simpa only [hidx] using hReady.outCols
    · simpa only [hidx] using hReady.shift
    · simpa only [hidx] using hReady.source
    · simpa only [hidx] using hReady.output
  obtain ⟨tw,u,hew,hhw,hpu,htw,hw,h0,h1,h2,h15,h16,hm,hiw,hrw⟩ :=
    NLABatchedPolynomialWindowExecution.panelProgram_correct (windowLayout L) {ready with pc:=0}
      rfl hi (by simpa only [windowLayout] using hBefore) (by simp [windowLayout])
  have hCall := execute_call 2 3 NLABatchedPolynomialWindowProgram.panelProgram (by decide)
    rfl ready u hpr tw hew hhw
  have hExec : execute tileProgram (15+(tw+1)) s=some (callResult 2 3 u) := by
    rw [execute_add,show execute tileProgram 15 s=some ready by simpa [gatherAssignments] using hs,
      Option.bind_some]
    exact hCall
  refine ⟨15+(tw+1),callResult 2 3 u,hExec,rfl,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · simp only [windowLayout] at htw
    rw [show 8*L.count+12*L.count+41=20*L.count+41 by omega] at htw
    omega
  · apply cached_transfer L ready _ hcr
    intro i hi
    exact hiw i (by omega)
  · simpa only [windowLayout,hsm,callResult,relocateState] using hw
  · intro z hz
    apply (hm z ?_).trans (congrFun hsm z)
    simpa [windowLayout,temporaryEnd,temporaryCount,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hz

end NLAPolynomialTileAccumulateGather
