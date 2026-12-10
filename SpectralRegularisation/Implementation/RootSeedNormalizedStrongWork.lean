module

public import SpectralRegularisation.Implementation.RootSeedNormalizedProgramWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationBoundsWork

@[expose] public section

/-! Strong current-state bounds for the existing normalized seed program.
The raw seed and normalization certificates are constructed from the same
fixed execution. The approved normalized15 sources and code are unchanged.

Borrowed proofs: Result.scaled_basis_caps and Result.right_square_bound
are the reviewed physical normalization bounds. The charged composition
and literal-input setup below reuse the argument of append_normalization
and exists_verified_normalized_seed with attribution; no second runtime
normalization is added and no repeated kernel proof credit is claimed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedStrong
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLARootSeedLiteralPrefix NLARootSeedColumnNormalization
open scoped Matrix.Norms.L2Operator

def rawProduct (seed : MachineState) : ℝ := ‖sourceX seed‖*‖sourceY seed‖

def rawCap (raw : MachineState) : ℝ := (51/50:ℝ)*
  NLARootSeedTriangularSubstitutionBounds.scale (raw.indices 0) 4
    (raw.registers 89/(8*(raw.indices 0:ℝ)))^(4*raw.indices 0+1)

structure Certificate (raw seed final : MachineState) : Prop where
  seed_certificate : NLASeedOriginalCompleteCertificate.Certificate raw seed
  normalized : NLARootSeedNormalizedCertificate.Certificate raw final
  normalization : NLARootSeedColumnNormalization.Result seed final
  raw_condition : rawProduct seed ≤ rawCap raw
  right_square : ‖NLARootSeedNormalizedCertificate.matrix final 91088‖^2 ≤ (raw.indices 0:ℝ)
  right_bound : ‖NLARootSeedNormalizedCertificate.matrix final 91088‖ ≤ (raw.indices 0:ℝ)
  dual_bound : ‖NLARootSeedNormalizedCertificate.matrix final 91089‖ ≤
    (2*(raw.indices 0:ℝ))*rawProduct seed
  condition_bound : ‖NLARootSeedNormalizedCertificate.matrix final 91088‖*
    ‖NLARootSeedNormalizedCertificate.matrix final 91089‖ ≤
      (9/8:ℝ)*(raw.indices 0:ℝ)*rawProduct seed

theorem certificate_pc_transfer {raw seed final : MachineState}
    (h : Certificate raw seed final) (pc : ℕ) :
    Certificate raw seed {final with pc:=pc} := by
  exact {h with
    normalized:=NLARootSeedNormalizedCertificate.certificate_pc_transfer h.normalized pc
    normalization:={h.normalization with}}

theorem strong_certificate {raw seed final : MachineState}
    (c : NLASeedOriginalCompleteCertificate.Certificate raw seed)
    (h : NLARootSeedColumnNormalization.Result seed final)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 ≤ 1) :
    Certificate raw seed final := by
  have hN : 1 ≤ seed.indices 0 := by rw [c.dimension]; omega
  have hCaps:=h.scaled_basis_caps hN
  have hSquare:=h.right_square_bound
  dsimp only [outputX,outputY] at hCaps hSquare
  change _ ≤ (9/8:ℝ)*(seed.indices 0:ℝ)*rawProduct seed ∧
    _ ≤ (seed.indices 0:ℝ) ∧ _ ≤ (2*(seed.indices 0:ℝ))*rawProduct seed at hCaps
  rw [c.dimension] at hCaps hSquare
  refine {
    seed_certificate:=c
    normalized:=NLARootSeedNormalizedCertificate.normalized_certificate c h hn hd hu
    normalization:=h
    raw_condition:=?_
    right_square:=?_
    right_bound:=?_
    dual_bound:=?_
    condition_bound:=?_ }
  · unfold rawProduct rawCap sourceX sourceY
    rw [c.dimension]
    exact c.raw_condition
  · unfold NLARootSeedNormalizedCertificate.matrix
    rw [h.dimension,c.dimension]
    exact hSquare
  · unfold NLARootSeedNormalizedCertificate.matrix
    rw [h.dimension,c.dimension]
    exact hCaps.2.1
  · unfold NLARootSeedNormalizedCertificate.matrix
    rw [h.dimension,c.dimension]
    exact hCaps.2.2
  · unfold NLARootSeedNormalizedCertificate.matrix
    rw [h.dimension,c.dimension]
    exact hCaps.1

theorem append_normalization_strong (seedProgram : Program)
    (initial raw seed : MachineState) (a : ℕ)
    (hp : initial.pc=0) (heSeed : execute seedProgram a initial=some seed)
    (hhSeed : Halted seedProgram seed)
    (c : NLASeedOriginalCompleteCertificate.Certificate raw seed)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 ≤ 1) :
    ∃ (b : ℕ) (final : MachineState),
      execute (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram)
        (a+1+(b+1+0)) initial=some final ∧
      Halted (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) final ∧
      b ≤ 1000*(raw.indices 0+1)^2 ∧ Certificate raw seed final := by
  have hYX : sourceY {seed with pc:=0}*sourceX {seed with pc:=0}=1 := by
    change readMatrix seed.memory (seed.indices 91085) (seed.indices 0)*
      readMatrix seed.memory (seed.indices 91084) (seed.indices 0)=1
    rw [c.dimension]
    exact c.inverse.2
  have hXY : sourceX {seed with pc:=0}*sourceY {seed with pc:=0}=1 := by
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
  have hTail : NLAUniformMatrixScheduler.ChainExecution
      [NLARootSeedColumnNormalizationAllocatedProgram.columnNormalizationProgram] seed (b+1+0) last :=
    .cons _ [] seed last last b 0 heNorm hhNorm (.nil last)
  have hTrace : NLAUniformMatrixScheduler.ChainExecution
      (NLARootSeedNormalizedProgram.sources seedProgram) initial (a+1+(b+1+0)) last :=
    .cons _ _ initial seed last a _ hFirst hhSeed hTail
  have hExec:=NLARootChargedChainEndpoint.chain_executes
    (NLARootSeedNormalizedProgram.sources seedProgram) (NLARootSeedNormalizedProgram.size seedProgram)
    (by simp [NLARootSeedNormalizedProgram.sources]) initial last (a+1+(b+1+0)) hp hTrace
  have hCertificate:=strong_certificate c
    (NLARootSeedNormalizedCertificate.normalization_initial_pc hNorm) hn hd hu
  exact ⟨b,{last with pc:=NLARootSeedNormalizedProgram.size seedProgram},hExec,
    NLARootSeedNormalizedProgram.program_halted seedProgram _ rfl,
    by simpa only [c.dimension] using hb,
    certificate_pc_transfer hCertificate (NLARootSeedNormalizedProgram.size seedProgram)⟩

theorem exists_verified_strong_normalized_seed :
    ∃ (seedProgram : Program) (K : ℝ),0 < K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ (a b : ℕ) (seed final : MachineState),
          execute seedProgram a (initialState n A delta)=some seed ∧ Halted seedProgram seed ∧
          execute (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram)
            (a+1+(b+1+0)) (initialState n A delta)=some final ∧
          Halted (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) final ∧
          b ≤ 1000*(n+1)^2 ∧ Certificate (literalInput n A delta) seed final ∧
          ‖readMatrix final.memory (final.indices 91086) n-A‖ < delta/4 ∧
          ((a+1+(b+1+0):ℕ):ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨p,q,R,iq,iR,K,hK,hProgram⟩:=NLARootSeedWholeRuntime.exists_fixed_seed_program_with_rate
  refine ⟨p,NLARootCubicMainLogRate.mainLogCoefficient (K+1002) 12,
    NLARootCubicMainLogRate.main_log_coefficient_positive (K+1002) 12 (by linarith only [hK]),?_⟩
  intro n A delta hn hd hHalf hA
  have hu : delta ≤ 1 := by linarith only [hHalf]
  obtain ⟨a,seed,heSeed,hhSeed,hStages,hClock⟩:=hProgram n A delta hn hd hu hA
  have hFields:=literal_input_fields n A delta
  have hRead : readMatrix (initialState n A delta).memory 2 n=A := by
    have h:=literal_input_matrix n A delta
    change NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory=A at h
    exact (NLARootSeedPrefixEigenvectors.readMatrix_eq_matrixWords n 2 (initialState n A delta).memory).trans h
  have hInput : ‖NLARootSeedInitializedMachine.inputMatrix (literalInput n A delta)‖ ≤ 1 := by
    change ‖NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory‖ ≤ 1
    rw [←NLARootSeedPrefixEigenvectors.readMatrix_eq_matrixWords,hRead]
    exact hA
  have hC:=NLARootSeedNormalizedProgram.original_certificate_of_whole hStages
    (by simpa only [hFields.2.1] using hn)
    (by simpa only [hFields.2.2.2.1] using hd)
    (by simpa only [hFields.2.2.2.1] using hu) hInput
  obtain ⟨b,final,he,hh,hb,hCertificate⟩:=append_normalization_strong p (initialState n A delta)
    (literalInput n A delta) seed a rfl heSeed hhSeed hC
      (by simpa only [hFields.2.1] using hn)
      (by simpa only [hFields.2.2.2.1] using hd)
      (by simpa only [hFields.2.2.2.1] using hu)
  have hbN : b ≤ 1000*(n+1)^2 := by simpa only [hFields.2.1] using hb
  have hTime:=NLARootSeedNormalizedClock.combined_main_clock K n delta a b (a+1+(b+1+0))
    hK.le hn hd hu hClock hbN (by omega)
  have hError:=hCertificate.normalized.original.error
  change ‖readMatrix final.memory (final.indices 91086) n-
    NLARootSeedKrylovWordBridge.matrixWords n 2 (initialState n A delta).memory‖ < delta/4 at hError
  rw [←NLARootSeedPrefixEigenvectors.readMatrix_eq_matrixWords,hRead] at hError
  exact ⟨a,b,seed,final,heSeed,hhSeed,he,hh,hbN,hCertificate,hError,hTime⟩

end NLARootSeedNormalizedStrong
end
