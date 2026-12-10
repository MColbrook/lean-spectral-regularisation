module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixExecutionWork

@[expose] public section

/-! All code and all backend constants are fixed before every runtime state.
The only runtime proof conditions concern ordinary source words/layout. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffix
open DeterministicSpectralRegularisation NLAComplexSelectionMemory NLASeedOriginalSuffixProgram

theorem exists_fixed_seed_suffix :
    ∃ (q R : ℕ) (C : ℝ) (kernel p : Program),2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      p=suffixProgram q R kernel ∧
      ∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
        initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31 →
        initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        (∀ i j : Fin (initial.indices 0),i < j →
          word initial.memory (initial.indices 91081) j.val-
            word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) →
        ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
          final.pc=size q R kernel ∧ (ticks:ℝ) ≤ C*((initial.indices 0:ℝ)+1)^3 ∧ Result q R initial final := by
  obtain ⟨q,R,C,kernel,hq,hRank,hC,hBackend,hCaller⟩:=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+900,kernel,suffixProgram q R kernel,hq,hRank,by linarith,rfl,?_⟩
  intro initial hp hn hT hV hR hL hU hW hDiv
  exact suffixProgram_correct q R kernel C hq hC.le hBackend initial hp hn hT hV hR hL hU hW hDiv

end NLASeedOriginalSuffix
end
