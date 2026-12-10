module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateControlWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateReadyWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateAdd
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData
open NLAPolynomialTileAccumulateControl NLAPolynomialTileAccumulateReady

theorem add_execute (L : Layout) (s : MachineState)
    (hpc : s.pc=address 4) (hc : Cached L s)
    (hAlpha : NLAToomWeightedAccumulate.inputValue s=1)
    (hSeparate : L.tile+2*temporaryCount L ≤ L.temporary) :
    ∃ ticks t, execute tileProgram ticks s=some t ∧ t.pc=address 6 ∧
      ticks  ≤  22*temporaryCount L+10 ∧ Cached L t ∧
      (∀ i < temporaryCount L, NLAToomWeightedAccumulate.complexWord t.memory L.temporary i=
        NLAToomWeightedAccumulate.complexWord s.memory L.temporary i+
        NLAToomWeightedAccumulate.complexWord s.memory L.tile i) ∧
      (∀ z, z < L.temporary ∨ temporaryEnd L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hWrites : ∀ a∈accumulateAssignments, destination a < 13400 := by
    simp [accumulateAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx⟩ := assignments_execute L accumulateAssignments 4 5
    (by decide) rfl hWrites s hpc hc
  have hReady : ready.indices 0=temporaryCount L ∧ ready.indices 16=L.tile ∧
      ready.indices 17=L.temporary := by
    simpa only [hidx] using accumulate_ready L s hc
  have hAlphaReady : NLAToomWeightedAccumulate.inputValue {ready with pc:=0}=1 := by
    simpa only [NLAToomWeightedAccumulate.inputValue,hsr] using hAlpha
  obtain ⟨ta,u,hea,hha,hpu,hw,hm,h0,hia,hra,hta⟩ :=
    NLAToomWeightedAccumulate.accumulateProgram_correct (temporaryCount L) L.tile L.temporary 1
      {ready with pc:=0} rfl hReady.1 hReady.2.1 hReady.2.2 hAlphaReady (Or.inr hSeparate)
  have hCall := execute_call 5 6 NLAToomWeightedAccumulate.accumulateProgram (by decide)
    rfl ready u hpr ta hea hha
  have hExec : execute tileProgram (4+(ta+1)) s=some (callResult 5 6 u) := by
    rw [execute_add,show execute tileProgram 4 s=some ready by simpa [accumulateAssignments] using hs,
      Option.bind_some]
    exact hCall
  refine ⟨4+(ta+1),callResult 5 6 u,hExec,rfl,by omega,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · apply cached_transfer L ready _ hcr
    intro i hi
    exact hia i (by omega)
  · intro i hi
    simpa only [hsm,one_mul,callResult,relocateState] using hw i hi
  · intro z hz
    exact (hm z (by simpa only [temporaryEnd] using hz)).trans (congrFun hsm z)

end NLAPolynomialTileAccumulateAdd
