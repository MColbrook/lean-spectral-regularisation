module

public import SpectralRegularisation.Implementation.RootSeedNormalizedCertificateWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedRootWork
public import SpectralRegularisation.Implementation.RootSeedWholeRuntimeWork
public import SpectralRegularisation.Implementation.RootSeedNormalizedClockWork

@[expose] public section

/-! One fixed literal-input program executes the entire seed and then the
actual column-normalization program. Every certificate and trace is
constructed internally, and both compiler transfer steps are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedLiteralPrefix NLARootSeedPrefixEigenvectors
  NLARootSeedNormalizedCertificate NLARootSeedColumnNormalizationAllocatedProgram
open scoped Matrix.Norms.L2Operator

def sources (seedProgram : Program) : List Program := [seedProgram,columnNormalizationProgram]

def size (seedProgram : Program) : ℕ := ((sources seedProgram).map List.length).sum

def normalizedSeedProgram (seedProgram : Program) : Program :=
  chainCode (sources seedProgram) 0 (size seedProgram)++[.halt]

theorem program_halted (seedProgram : Program) (s : MachineState) (hp : s.pc=size seedProgram) :
    Halted (normalizedSeedProgram seedProgram) s := by
  have h:=instruction_at_prefix (chainCode (sources seedProgram) 0 (size seedProgram)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,normalizedSeedProgram,hp,size] using h

theorem original_certificate_of_whole {q R iq iR : ℕ} {raw final : MachineState}
    (h : NLARootSeedWholeProgram.Result q R iq iR raw final)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 ≤ 1)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix raw‖ ≤ 1) :
    NLASeedOriginalCompleteCertificate.Certificate raw final := by
  obtain ⟨coefficient,boundary,hPrefix,hSuffix⟩:=h.stages
  exact NLASeedOriginalCompleteCertificate.complete_certificate hPrefix hSuffix hn hd hu hA

theorem append_normalization (seedProgram : Program) (initial raw seed : MachineState) (a : ℕ)
    (hp : initial.pc=0) (heSeed : execute seedProgram a initial=some seed) (hhSeed : Halted seedProgram seed)
    (c : NLASeedOriginalCompleteCertificate.Certificate raw seed)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 ≤ 1) :
    ∃ (b : ℕ) (final : MachineState),
      execute (normalizedSeedProgram seedProgram) (a+1+(b+1+0)) initial=some final ∧
      Halted (normalizedSeedProgram seedProgram) final ∧
      b ≤ 1000*(raw.indices 0+1)^2 ∧ Certificate raw final := by
  have hYX : NLARootSeedColumnNormalization.sourceY {seed with pc:=0}*
      NLARootSeedColumnNormalization.sourceX {seed with pc:=0}=1 := by
    change readMatrix seed.memory (seed.indices 91085) (seed.indices 0)*
      readMatrix seed.memory (seed.indices 91084) (seed.indices 0)=1
    rw [c.dimension]
    exact c.inverse.2
  have hXY : NLARootSeedColumnNormalization.sourceX {seed with pc:=0}*
      NLARootSeedColumnNormalization.sourceY {seed with pc:=0}=1 := by
    change readMatrix seed.memory (seed.indices 91084) (seed.indices 0)*
      readMatrix seed.memory (seed.indices 91085) (seed.indices 0)=1
    rw [c.dimension]
    exact c.inverse.1
  obtain ⟨b,last,heNorm,hhNorm,_,hb,hNorm⟩:=
    NLARootSeedColumnNormalizationAllocatedRoot.columnNormalizationProgram_correct
      {seed with pc:=0} rfl (by simpa only [c.dimension] using hn)
      (c.matrix_spans 91084 (Or.inr (Or.inr (Or.inl rfl))))
      (c.matrix_spans 91085 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hYX hXY
  have hReset : {initial with pc:=0}=initial := by cases initial; simp_all
  have hFirst : execute seedProgram a {initial with pc:=0}=some seed := by
    rw [hReset]
    exact heSeed
  have hTail : ChainExecution [columnNormalizationProgram] seed (b+1+0) last :=
    .cons _ [] seed last last b 0 heNorm hhNorm (.nil last)
  have hTrace : ChainExecution (sources seedProgram) initial (a+1+(b+1+0)) last :=
    .cons _ _ initial seed last a _ hFirst hhSeed hTail
  have hExec:=NLARootChargedChainEndpoint.chain_executes (sources seedProgram) (size seedProgram)
    (by simp [sources]) initial last (a+1+(b+1+0)) hp hTrace
  have hCertificate:=normalized_certificate c (normalization_initial_pc hNorm) hn hd hu
  exact ⟨b,{last with pc:=size seedProgram},hExec,program_halted seedProgram _ rfl,
    by simpa only [c.dimension] using hb,certificate_pc_transfer hCertificate (size seedProgram)⟩

theorem exists_verified_normalized_seed :
    ∃ (program : Program) (K : ℝ),0 < K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ ticks final,execute program ticks (initialState n A delta)=some final ∧ Halted program final ∧
          Certificate (literalInput n A delta) final ∧
          ‖readMatrix final.memory (final.indices 91086) n-A‖ < delta/4 ∧
          (ticks:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨p,q,R,iq,iR,K,hK,hProgram⟩:=NLARootSeedWholeRuntime.exists_fixed_seed_program_with_rate
  refine ⟨normalizedSeedProgram p,NLARootCubicMainLogRate.mainLogCoefficient (K+1002) 12,
    NLARootCubicMainLogRate.main_log_coefficient_positive (K+1002) 12 (by linarith only [hK]),?_⟩
  intro n A delta hn hd hHalf hA
  have hu : delta ≤ 1 := by linarith only [hHalf]
  obtain ⟨a,seed,heSeed,hhSeed,hStages,hClock⟩:=hProgram n A delta hn hd hu hA
  have hFields:=literal_input_fields n A delta
  have hRead : readMatrix (initialState n A delta).memory 2 n=A := by
    have h:=literal_input_matrix n A delta
    change NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory=A at h
    exact (readMatrix_eq_matrixWords n 2 (initialState n A delta).memory).trans h
  have hInput : ‖NLARootSeedInitializedMachine.inputMatrix (literalInput n A delta)‖ ≤ 1 := by
    change ‖NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory‖ ≤ 1
    rw [←readMatrix_eq_matrixWords,hRead]
    exact hA
  have hC:=original_certificate_of_whole hStages
    (by simpa only [hFields.2.1] using hn)
    (by simpa only [hFields.2.2.2.1] using hd)
    (by simpa only [hFields.2.2.2.1] using hu) hInput
  obtain ⟨b,final,he,hh,hb,hCertificate⟩:=append_normalization p (initialState n A delta)
    (literalInput n A delta) seed a rfl heSeed hhSeed hC
      (by simpa only [hFields.2.1] using hn)
      (by simpa only [hFields.2.2.2.1] using hd)
      (by simpa only [hFields.2.2.2.1] using hu)
  have hbN : b ≤ 1000*(n+1)^2 := by simpa only [hFields.2.1] using hb
  have hTime:=NLARootSeedNormalizedClock.combined_main_clock K n delta a b (a+1+(b+1+0))
    hK.le hn hd hu hClock hbN (by omega)
  have hError:=hCertificate.original.error
  change ‖readMatrix final.memory (final.indices 91086) n-
    NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory‖ < delta/4 at hError
  rw [←readMatrix_eq_matrixWords,hRead] at hError
  exact ⟨a+1+(b+1+0),final,he,hh,hCertificate,hError,hTime⟩

end NLARootSeedNormalizedProgram
end
