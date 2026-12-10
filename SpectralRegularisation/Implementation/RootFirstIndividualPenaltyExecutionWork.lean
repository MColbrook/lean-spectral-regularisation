module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyClearWork

@[expose] public section

/-! Actual four-stage charged execution. Raw vector spans are explicit here;
the original-input caller derives both from its produced direction outputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem Cleared.input_pc_forget {n : ℕ} {initial final : MachineState} (pc : ℕ)
    (h : Cleared n {initial with pc:=pc} final) : Cleared n initial final :=
  ⟨h.dimension,h.right_rank,h.left_rank,h.source15,h.source16,h.frontier,h.error_pointer,
    h.column_pointer,h.row_pointer,h.zero_words,h.memory,h.indices,h.reals⟩

theorem published_output_pc {initial final : MachineState}
    (h : NLARootDirectPenaltyPublished.Result initial final) (pc : ℕ) :
    NLARootDirectPenaltyPublished.Result initial {final with pc:=pc} :=
  ⟨h.value,h.high_value,h.memory,h.indices,h.registers,h.raw_witness⟩

theorem actual_execution (n : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (hn : initial.indices 0=n) (hd : 0 < initial.registers 90000)
    (hu : initial.indices 110010+2*n ≤ initial.indices 31)
    (hv : initial.indices 110011+2*n ≤ initial.indices 31) :
    ∃ (ticks : ℕ) (ready kernel : MachineState),
      execute program ticks initial=some {kernel with pc:=size} ∧
      Halted program {kernel with pc:=size} ∧ ticks ≤ clock n ∧
      Cleared n initial ready ∧
      execute NLARootDirectPenaltyPublished.program (NLARootDirectPenaltyCoefficient.ticks n+4)
        {ready with pc:=0}=some kernel ∧
      Halted NLARootDirectPenaltyPublished.program kernel ∧
      NLARootDirectPenaltyPublished.Result {ready with pc:=0} kernel := by
  obtain ⟨tc,ready,hTrace,hClock,hClear⟩:=clear_prefix n initial hn
  have hDelta : 0 < ({ready with pc:=0}:MachineState).registers 90000 := by
    change 0 < ready.registers 90000
    rw [hClear.reals 90000 (by decide)]
    exact hd
  have hE : ready.indices 118000+2*(ready.indices 0*ready.indices 0) ≤ ready.indices 31 := by
    rw [hClear.error_pointer,hClear.dimension,hClear.frontier]
  have hU : ready.indices 118001+2*ready.indices 0 ≤ ready.indices 31 := by
    rw [hClear.column_pointer,hClear.dimension,hClear.frontier]
    omega
  have hV : ready.indices 118002+2*ready.indices 0 ≤ ready.indices 31 := by
    rw [hClear.row_pointer,hClear.dimension,hClear.frontier]
    omega
  obtain ⟨kernel,heP,hhP,hPub⟩:=NLARootDirectPenaltyPublished.program_correct
    {ready with pc:=0} rfl hDelta hE hU hV
  have hePub : execute NLARootDirectPenaltyPublished.program
      (NLARootDirectPenaltyCoefficient.ticks n+4) {ready with pc:=0}=some kernel := by
    simpa only [hClear.dimension] using heP
  have hLast : ChainExecution [NLARootDirectPenaltyPublished.program] ready
      (NLARootDirectPenaltyCoefficient.ticks n+4+1+0) kernel :=
    .cons _ [] ready kernel kernel _ 0 hePub hhP (.nil kernel)
  let ticks:=tc+(NLARootDirectPenaltyCoefficient.ticks n+4+1+0)
  have hAll : ChainExecution sources initial ticks kernel := by
    have joined:=NLARootSeedTriangularJoin.chain_append hTrace
      [NLARootDirectPenaltyPublished.program] kernel _ hLast
    simpa only [sources,List.take,List.cons_append,List.nil_append] using joined
  have he:=NLARootChargedChainEndpoint.chain_executes sources size
    (by simp [sources]) initial kernel ticks hp hAll
  refine ⟨ticks,ready,kernel,he,program_halted _ rfl,?_,hClear,hePub,hhP,hPub⟩
  dsimp [ticks,clock,NLARootDirectPenaltyCoefficient.ticks]
  nlinarith only [hClock]

end NLARootFirstIndividualPenalty
end
