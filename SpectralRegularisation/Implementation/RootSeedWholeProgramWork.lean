module

public import SpectralRegularisation.Implementation.RootSeedLiteralPrefixWork
public import SpectralRegularisation.Implementation.RootSeedPrefixSuffixInputsWork
public import SpectralRegularisation.Implementation.SeedOriginalSuffixUniformWork

@[expose] public section

/-! One actual seed program from the literal manuscript input through the
stored original-coordinate X,Y,B products. Coefficient and inverse schemes
are fixed before every input; all intermediate results are constructed by
the executed stages and both compiler transfers are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedWholeProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedPrefixProgram NLARootSeedLiteralPrefix NLARootSeedPrefixSuffixInputs
open scoped Matrix.Norms.L2Operator

def sources (coefficient : Program) (iq iR : ℕ) (kernel : Program) : List Program :=
  [literalPrefixProgram coefficient,NLASeedOriginalSuffixProgram.suffixProgram iq iR kernel]

def size (coefficient : Program) (iq iR : ℕ) (kernel : Program) : ℕ :=
  ((sources coefficient iq iR kernel).map List.length).sum

def seedProgram (coefficient : Program) (iq iR : ℕ) (kernel : Program) : Program :=
  chainCode (sources coefficient iq iR kernel) 0 (size coefficient iq iR kernel)++[.halt]

structure Result (q R iq iR : ℕ) (raw final : MachineState) : Prop where
  stages : ∃ coefficient boundary,
    NLARootSeedPrefixJitter.Result q R raw coefficient boundary ∧
      NLASeedOriginalSuffix.Result iq iR boundary final

theorem compiled_length (coefficient : Program) (iq iR : ℕ) (kernel : Program) :
    (chainCode (sources coefficient iq iR kernel) 0 (size coefficient iq iR kernel)).length=
      size coefficient iq iR kernel := chainCode_length _ _ _

theorem program_halted (coefficient : Program) (iq iR : ℕ) (kernel : Program)
    (s : MachineState) (hp : s.pc=size coefficient iq iR kernel) :
    Halted (seedProgram coefficient iq iR kernel) s := by
  have h := instruction_at_prefix (chainCode (sources coefficient iq iR kernel) 0
    (size coefficient iq iR kernel)) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,seedProgram,hp] using h

theorem seedProgram_correct (q R iq iR : ℕ) (coefficient kernel : Program) (C IC : ℝ)
    (hCoeff : CoefficientSpec q R C coefficient) (hiq : 2 ≤ iq) (hIC : 0 ≤ IC)
    (hInverse : NLAExternalUniformInverseBackend.StandaloneSpec kernel iq iR 3 IC)
    (n : ℕ) (A : CMatrix n) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) (hA : ‖A‖ ≤ 1) :
    ∃ ticks final,
      execute (seedProgram coefficient iq iR kernel) ticks (initialState n A delta)=some final ∧
      Halted (seedProgram coefficient iq iR kernel) final ∧ final.pc=size coefficient iq iR kernel ∧
      (ticks:ℝ) ≤ timeBudget q R C (literalInput n A delta)+(IC+900)*((n:ℝ)+1)^3+7 ∧
      Result q R iq iR (literalInput n A delta) final := by
  obtain ⟨a,coefficientState,boundary,he1,hh1,hpc1,hClock1,hPrefix⟩ :=
    literalPrefixProgram_correct q R C coefficient hCoeff n A delta hn hd hu hA
  have hFields := literal_input_fields n A delta
  obtain ⟨b,last,he2,hh2,hpc2,hClock2,hSuffix⟩ := suffix_from_prefix_correct q R iq iR kernel IC
    hiq hIC hInverse (literalInput n A delta) coefficientState boundary
      (by simpa only [hFields.2.1] using hn) hPrefix
  have hClock2n : (b:ℝ) ≤ (IC+900)*((n:ℝ)+1)^3 := by
    simpa only [hFields.2.1] using hClock2
  let initial := initialState n A delta
  have hFirst : execute (literalPrefixProgram coefficient) a {initial with pc:=0}=some boundary := by
    have hReset : {initial with pc:=0}=initial := rfl
    rw [hReset]
    exact he1
  have hTail : ChainExecution [NLASeedOriginalSuffixProgram.suffixProgram iq iR kernel]
      boundary (b+1+0) last := .cons _ [] boundary last last b 0 he2 hh2 (.nil last)
  have hTrace : ChainExecution (sources coefficient iq iR kernel) initial (a+1+(b+1+0)) last :=
    .cons _ _ initial boundary last a _ hFirst hh1 hTail
  let final := {last with pc:=size coefficient iq iR kernel}
  have hExec := NLARootChargedChainEndpoint.chain_executes (sources coefficient iq iR kernel)
    (size coefficient iq iR kernel) (by simp [sources]) initial last (a+1+(b+1+0)) rfl hTrace
  refine ⟨a+1+(b+1+0),final,hExec,program_halted coefficient iq iR kernel final rfl,rfl,?_,
    ⟨⟨coefficientState,boundary,hPrefix,hSuffix.pc_transfer boundary.pc (size coefficient iq iR kernel)⟩⟩⟩
  push_cast
  linarith only [hClock1,hClock2n]

theorem exists_fixed_seed_program :
    ∃ (p : Program) (q R iq iR : ℕ) (C IC : ℝ),0 < C ∧ 0 < IC ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),2 ≤ n → 0 < delta → delta ≤ 1 → ‖A‖ ≤ 1 →
        ∃ ticks final,execute p ticks (initialState n A delta)=some final ∧ Halted p final ∧
          (ticks:ℝ) ≤ timeBudget q R C (literalInput n A delta)+(IC+900)*((n:ℝ)+1)^3+7 ∧
          Result q R iq iR (literalInput n A delta) final := by
  obtain ⟨q,R,C,coefficient,hq,hR,hC,hCoeff⟩ := exists_coefficient_spec
  obtain ⟨iq,iR,IC,kernel,hiq,hiR,hIC,hInverse,hCaller⟩ :=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨seedProgram coefficient iq iR kernel,q,R,iq,iR,C,IC,hC,hIC,?_⟩
  intro n A delta hn hd hu hA
  obtain ⟨ticks,final,he,hh,hpc,hClock,hResult⟩ := seedProgram_correct q R iq iR coefficient kernel C IC
    hCoeff hiq hIC.le hInverse n A delta hn hd hu hA
  exact ⟨ticks,final,he,hh,hClock,hResult⟩

end NLARootSeedWholeProgram
end
