module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallExecutionWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallHeaderWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallResultWork

@[expose] public section

/-! Actual conditional invocation, including both non-call exits. Every
successful kernel trace and certificate is constructed from the produced
selection snapshot, and every header/setter/transfer tick is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation
attribute [local irreducible] callSize callProgram

theorem conditional_program_correct (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (initial : MachineState)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    ∃ ticks final,execute program ticks {initial with pc:=0}=some final ∧ Halted program final ∧
      ticks ≤ 20000*(n+1)^2+10 ∧ Result n A delta seedProgram p initial final ticks := by
  by_cases hc : initial.indices 120190=1
  · obtain ⟨tk,k,kernel,heCall,hhCall,heK,hhK,htK,hK⟩:=call_execution n A delta seedProgram p initial h
    let final : MachineState:=relocateState headerProgram.length {kernel with pc:=callSize}
    have hStart : relocateState headerProgram.length {headerData initial with pc:=0}=headerData initial := by
      rw [header_length]
      rfl
    have heEmbed : execute program (tk+5) (headerData initial)=some final := by
      have he:=embedProgram_execute headerProgram callProgram [.halt] .halt (tk+5)
        {headerData initial with pc:=0} {kernel with pc:=callSize} heCall
      simpa only [program,hStart] using he
    have heAll : execute program (tk+10) {initial with pc:=0}=some final := by
      rw [show tk+10=5+(tk+5) by omega,execute_add,header_called initial hc,Option.bind_some]
      exact heEmbed
    have hhAll : Halted program final := by
      have hh:=embedProgram_halt_target headerProgram callProgram [.halt] .halt {kernel with pc:=callSize} hhCall
      exact hh
    have f : Frame n initial final := (frame_of_kernel h hK).pc_transfer (headerProgram.length+callSize)
    refine ⟨tk+10,final,heAll,hhAll,by omega,?_⟩
    refine ⟨h,f.dimension,f.bits,f.reference h,f.meanings h,f.parameter_words h,f.memory_prefix,
      f.frontier_growth,f.frontier_bound,f.metadata,f.high_indices,f.reals,?_,?_⟩
    · intro hNo
      exact False.elim (hNo hc)
    · intro _
      refine ⟨tk,k,kernel,heK,hhK,htK,hK,?_,?_,?_,rfl⟩ <;> rfl
  · let ticks : ℕ:=if initial.indices 120190=0 then 4 else 5
    let final : MachineState:={headerData initial with pc:=stop}
    have he : execute program ticks {initial with pc:=0}=some final := by
      by_cases h0 : initial.indices 120190=0
      · simpa only [ticks,if_pos h0] using header_returned initial h0
      · simpa only [ticks,if_neg h0] using header_skipped initial h0 hc
    have f:=frame_of_header h stop
    refine ⟨ticks,final,he,program_stop_halted final rfl,?_,?_⟩
    · dsimp only [ticks]
      split_ifs <;> omega
    · refine ⟨h,f.dimension,f.bits,f.reference h,f.meanings h,f.parameter_words h,f.memory_prefix,
        f.frontier_growth,f.frontier_bound,f.metadata,f.high_indices,f.reals,?_,?_⟩
      · intro _
        exact ⟨rfl,rfl,header_index_frame initial 31 (Or.inl (by decide)),header_index_frame initial,rfl⟩
      · intro hCall
        exact False.elim (hc hCall)

end NLARootFirstIndividualCall
end

