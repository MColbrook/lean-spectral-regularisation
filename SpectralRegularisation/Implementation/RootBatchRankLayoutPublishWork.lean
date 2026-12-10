module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutWordsWork
public import SpectralRegularisation.Implementation.RootBatchRecoverStagingFromLogControlWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def publishArgs : List Assignment := [.literal 3 0,.add 187170 194070 3,
  .add 187171 187170 194061,.add 187173 187171 194062,.add 187172 187173 194063,
  .add 113711 187172 194064,.add 113712 113711 194062,.add 140017 113712 194064,
  .add 187480 140017 194061,.add 187481 187480 180000,.add 31 187481 180000]

theorem publish_layout (s : MachineState) (pc : s.pc = 0) :
    let a := run publishArgs s
    let B := s.indices 194070
    execute (program publishArgs) 11 s = some a ∧ Halted (program publishArgs) a ∧
    a.memory = s.memory ∧ a.registers = s.registers ∧
    a.indices 31 = B + gatherSize s.indices compactFields ∧
    (∀ x ∈ compactFields, a.indices x.1 = B + publishedOffset s.indices x.1 compactFields) ∧
    ∀ i : ℕ, 20 ≤ i → i ≠ 31 → i ∉ compactFields.map Prod.fst → a.indices i = s.indices i := by
  intro a B
  obtain ⟨step,halt,_⟩ := program_correct publishArgs s pc
  refine ⟨step,halt,run_memory _ _,run_reals _ _,?_,?_,?_⟩
  · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063+s.indices 194064+s.indices 194062+s.indices 194064+s.indices 194061+s.indices 180000+s.indices 180000 = _
    simp only [B,compactFields,gatherSize]
    omega
  · intro x hx
    simp only [compactFields,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change s.indices 194070+0 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063+s.indices 194064 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063+s.indices 194064+s.indices 194062 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063+s.indices 194064+s.indices 194062+s.indices 194064 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063+s.indices 194064+s.indices 194062+s.indices 194064+s.indices 194061 = _
      simp [B,compactFields,publishedOffset] <;> omega
    · change s.indices 194070+0+s.indices 194061+s.indices 194062+s.indices 194063+s.indices 194064+s.indices 194062+s.indices 194064+s.indices 194061+s.indices 180000 = _
      simp [B,compactFields,publishedOffset] <;> omega
  · intro i hi nf unused
    apply run_index_outside
    intro op inc written
    have used : i ∈ publishArgs.map destination := List.mem_map.mpr ⟨op,inc,written.symm⟩
    simp only [publishArgs,List.map_cons,List.map_nil,destination,List.mem_cons,List.not_mem_nil,or_false] at used
    simp only [compactFields,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at unused
    omega
end NLARootBatch.RankStorage
end
