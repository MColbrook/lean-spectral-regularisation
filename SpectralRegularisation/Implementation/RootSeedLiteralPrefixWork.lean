module

public import SpectralRegularisation.Implementation.RootSeedLiteralPreludeWork
public import SpectralRegularisation.Implementation.RootSeedPrefixPropertiesWork

@[expose] public section

/-! The complete initialized prefix starts from the manuscript's literal
input state. The three ordinary preparation instructions execute before
the fixed coefficient/target/F/UWT/jitter chain. Every transfer is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedLiteralPrefix
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedLiteralPrelude NLARootSeedPrefixProgram NLARootSeedPrefixRoot
open scoped Matrix.Norms.L2Operator

def literalInput (n : ℕ) (A : CMatrix n) (delta : ℝ) : MachineState :=
  {prepared (initialState n A delta) with pc:=0}

def sources (coefficient : Program) : List Program :=
  [preludeProgram,seedPrefixProgram coefficient]

def size (coefficient : Program) : ℕ := ((sources coefficient).map List.length).sum

def literalPrefixProgram (coefficient : Program) : Program :=
  chainCode (sources coefficient) 0 (size coefficient)++[.halt]

theorem literal_input_fields (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    (literalInput n A delta).pc=0 ∧ (literalInput n A delta).indices 0=n ∧
      (literalInput n A delta).indices 15=2 ∧
      (literalInput n A delta).registers 89=delta ∧
      (literalInput n A delta).memory=(initialState n A delta).memory := by
  have h := literal_inputs n A delta
  exact ⟨rfl,h.1,h.2.1,h.2.2.1,rfl⟩

theorem literal_input_matrix (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    NLARootSeedInitializedMachine.inputMatrix (literalInput n A delta)=A := by
  change NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory=A
  rw [←NLARootSeedPrefixEigenvectors.readMatrix_eq_matrixWords]
  exact (literal_inputs n A delta).2.2.2

theorem compiled_length (coefficient : Program) :
    (chainCode (sources coefficient) 0 (size coefficient)).length=size coefficient :=
  chainCode_length _ _ _

theorem program_halted (coefficient : Program) (s : MachineState) (hp : s.pc=size coefficient) :
    Halted (literalPrefixProgram coefficient) s := by
  have h := instruction_at_prefix (chainCode (sources coefficient) 0 (size coefficient)) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,literalPrefixProgram,hp] using h

theorem literalPrefixProgram_correct (q R : ℕ) (C : ℝ) (coefficient : Program)
    (hSpec : CoefficientSpec q R C coefficient)
    (n : ℕ) (A : CMatrix n) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) (hA : ‖A‖ ≤ 1) :
    ∃ ticks intermediate final,
      execute (literalPrefixProgram coefficient) ticks (initialState n A delta)=some final ∧
      Halted (literalPrefixProgram coefficient) final ∧ final.pc=size coefficient ∧
      (ticks:ℝ) ≤ timeBudget q R C (literalInput n A delta)+5 ∧
      NLARootSeedPrefixJitter.Result q R (literalInput n A delta) intermediate final := by
  have hFields := literal_input_fields n A delta
  have hRead : NLAMatrixMemoryRefinement.readMatrix (initialState n A delta).memory 2 n=A := by
    have h := (literal_inputs n A delta).2.2.2
    change NLAMatrixMemoryRefinement.readMatrix (initialState n A delta).memory 2 n=A at h
    exact h
  have hRawNorm : ‖NLAMatrixMemoryRefinement.readMatrix (initialState n A delta).memory 2 n‖ ≤ 1 := by
    rw [hRead]
    exact hA
  have hRawNormWords : ‖NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory‖ ≤ 1 := by
    rw [←NLARootSeedPrefixEigenvectors.readMatrix_eq_matrixWords]
    exact hRawNorm
  have hInput : ‖NLARootSeedInitializedMachine.inputMatrix (literalInput n A delta)‖ ≤ 1 := by
    change ‖NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory‖ ≤ 1
    exact hRawNormWords
  obtain ⟨ticks,intermediate,last,he,hh,hpc,hClock,hResult⟩ :=
    seedPrefixProgram_correct q R C coefficient hSpec (literalInput n A delta) rfl
      (by simpa only [hFields.2.1] using hn)
      (by simpa only [hFields.2.2.2.1] using hd)
      (by simpa only [hFields.2.2.2.1] using hu)
      hInput
  let initial := initialState n A delta
  let middle := prepared initial
  have hPrelude := prelude_correct initial rfl
  have hFirst : execute preludeProgram 3 {initial with pc:=0}=some middle := by
    have hReset : {initial with pc:=0}=initial := rfl
    rw [hReset]
    exact hPrelude.1
  have hTail : ChainExecution [seedPrefixProgram coefficient] middle (ticks+1+0) last :=
    .cons _ [] middle last last ticks 0 he hh (.nil last)
  have hTrace : ChainExecution (sources coefficient) initial (3+1+(ticks+1+0)) last :=
    .cons _ _ initial middle last 3 _ hFirst hPrelude.2.1 hTail
  let final := {last with pc:=size coefficient}
  have hExec := NLARootChargedChainEndpoint.chain_executes (sources coefficient) (size coefficient)
    (by simp [sources]) initial last (3+1+(ticks+1+0)) rfl hTrace
  refine ⟨3+1+(ticks+1+0),intermediate,final,hExec,program_halted coefficient final rfl,rfl,?_,
    result_pc_transfer hResult _⟩
  push_cast
  linarith only [hClock]

theorem exists_fixed_literal_prefix :
    ∃ q R C coefficient,2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),2 ≤ n → 0 < delta → delta ≤ 1 → ‖A‖ ≤ 1 →
        ∃ ticks intermediate final,
          execute (literalPrefixProgram coefficient) ticks (initialState n A delta)=some final ∧
          Halted (literalPrefixProgram coefficient) final ∧ final.pc=size coefficient ∧
          (ticks:ℝ) ≤ timeBudget q R C (literalInput n A delta)+5 ∧
          NLARootSeedPrefixJitter.Result q R (literalInput n A delta) intermediate final := by
  obtain ⟨q,R,C,coefficient,hq,hR,hC,hSpec⟩ := exists_coefficient_spec
  exact ⟨q,R,C,coefficient,hq,hR,hC,fun n A delta hn hd hu hA =>
    literalPrefixProgram_correct q R C coefficient hSpec n A delta hn hd hu hA⟩

end NLARootSeedLiteralPrefix
end
