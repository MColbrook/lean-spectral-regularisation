module

public import SpectralRegularisation.Implementation.RootLiteralInitialFactsWork
public import SpectralRegularisation.Implementation.RootInitialReferenceControllerWork
public import SpectralRegularisation.Implementation.RootInitialReferenceClockWork

@[expose] public section

/-! Literal input to the complete initial structured reference. One code
list and one constant are chosen before every dimension, matrix and
tolerance. All seed, policy, m/k, radius, scalar and matrix certificates
are internally obtained from actual charged executions. The source data
is an output witness, not an additional premise of the whole program.
This is initialization, not the iterative/global Theorem1.1 endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialReference
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedLiteralPrefix NLARootLiteralInitialFacts NLARootOldPoleSeedFacts
  NLARootInitialReferenceController NLARootCubicMainLogRate
  NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator

def InitialHistory (n q R : ℕ) (A : CMatrix n) (delta : ℝ) (final : MachineState) : Prop :=
  ∃ seed normalized : MachineState,
    NLARootSeedNormalizedStrong.Certificate (literalInput n A delta) seed normalized ∧
    History n q R {normalized with pc:=0} final A
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91084)
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91085)

def sources {q R : ℕ} (seedProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram,controllerProgram scheme]

def size {q R : ℕ} (seedProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources seedProgram scheme).map List.length).sum

def literalProgram {q R : ℕ} (seedProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources seedProgram scheme) 0 (size seedProgram scheme)++[.halt]

theorem program_halted {q R : ℕ} (seedProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size seedProgram scheme) : Halted (literalProgram seedProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources seedProgram scheme) 0 (size seedProgram scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,literalProgram,hp,size] using h

theorem InitialHistory.pc_transfer {n q R : ℕ} {A : CMatrix n} {delta : ℝ} {final : MachineState}
    (h : InitialHistory n q R A delta final) (pc : ℕ) :
    InitialHistory n q R A delta {final with pc:=pc} := by
  rcases h with ⟨seed,normalized,c,ri,r,hr,f,ir,hd,hL,hm,hk⟩
  exact ⟨seed,normalized,c,ri,r,hr,f,
    NLARootOldPoleInitialRuntimeRoot.result_pc_transfer ir pc,hd,hL,hm,hk⟩

theorem exists_verified_literal_initial_reference {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) :
    ∃ (p : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ (ticks : ℕ) (final : MachineState) (D : NLAResolventTrueVectors.SourceData n 1 1),
          execute p ticks (initialState n A delta)=some final ∧ Halted p final ∧
          NLALocalIterationRootGeometry.Geometry final ∧ final.indices 0=n ∧ final.indices 1=1 ∧
          SourceWords n final D ∧ final.registers 90000=delta ∧
          final.indices 107800=NLARootInitialPhasePolicy.initialDepth n ∧
          final.indices 107700=NLARootPhaseParameters.phaseM n (NLARootInitialPhasePolicy.initialDepth n) ∧
          final.indices 107710=NLARootPhaseParameters.phaseK n ∧
          (final.indices 91010:ℝ) ≤ logBudget ((n:ℝ)/delta) ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta ≤ ‖D.B.charpoly.discr‖ ∧
          (ticks:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨seedProgram,Kseed,hKseed,hSeed⟩:=NLARootSeedNormalizedStrong.exists_verified_strong_normalized_seed
  let C:ℕ:=NLARootOldPoleOuterProduct.coefficient q R+3002
  let Kextra:ℝ:=mainLogCoefficient ((C:ℝ)+10408) 12
  have hKextra : 0<Kextra := main_log_coefficient_positive _ _ (by positivity)
  refine ⟨literalProgram seedProgram scheme,Kseed+Kextra,by linarith only [hKseed,hKextra],?_⟩
  intro n A delta hn hd hHalf hA
  have hu : delta ≤ 1 := by linarith only [hHalf]
  obtain ⟨a,b,seed,normalized,heSeed,hhSeed,heNorm,hhNorm,hb,hCertificate,hSeedError,hSeedClock⟩:=
    hSeed n A delta hn hd hHalf hA
  have f:=literal_seed_facts n A delta seed normalized hCertificate hn hd hHalf hA
  have f0:=f.pc_transfer 0
  have fields:=literal_input_fields n A delta
  have hDelta : normalized.registers 90000=delta :=
    hCertificate.normalized.original.saved_delta.trans fields.2.2.2.1
  have hLevel:=literal_level_bound n A delta seed normalized hCertificate hn hd hu
  obtain ⟨tc,current,heC,hhC,hGeometry,hClockC,hN,hWidth,hL,hD,hDepth,hM,hK,D,hWords,hError,hDiscr⟩:=
    NLARootInitialReferenceController.program_correct scheme hq {normalized with pc:=0} rfl A
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91084)
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91085) f0
  let ts:=a+1+(b+1+0)
  let ticks:=ts+1+(tc+1+0)
  have hTrace : ChainExecution (sources seedProgram scheme) (initialState n A delta) ticks current :=
    .cons _ _ (initialState n A delta) normalized current ts (tc+1+0) heNorm hhNorm
      (.cons _ [] normalized current current tc 0 heC hhC (.nil current))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources seedProgram scheme)
    (size seedProgram scheme) (by simp [sources]) (initialState n A delta) current ticks rfl hTrace
  let final:MachineState:={current with pc:=size seedProgram scheme}
  have hFinalDelta : final.registers 90000=delta := hD.trans hDelta
  have hRest : tc+2 ≤ C*(n+1)^2+10000*(n+1)+200*(normalized.indices 91010+1)+8 := by
    dsimp only [C]
    nlinarith only [hClockC,Nat.zero_le n,Nat.zero_le (n*n)]
  have hRestReal : (tc:ℝ)+2 ≤ (C:ℝ)*((n:ℝ)+1)^2+10000*((n:ℝ)+1)+
      200*((normalized.indices 91010:ℝ)+1)+8 := by exact_mod_cast hRest
  have hOver:=NLARootInitialReferenceClock.controller_main_clock C n (normalized.indices 91010)
    delta hn hd hu hLevel
  have hTail : (tc:ℝ)+2 ≤ Kextra*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := hRestReal.trans hOver
  refine ⟨ticks,final,D,he,program_halted seedProgram scheme final rfl,
    {hGeometry with},hN,hWidth,hWords,hFinalDelta,hDepth,hM,hK,?_,?_,?_,?_⟩
  · change (current.indices 91010:ℝ) ≤ _
    rw [hL]
    exact hLevel
  · rw [hDelta] at hError
    exact hError
  · rw [hDelta] at hDiscr
    exact hDiscr
  · calc
      (ticks:ℝ)=(ts:ℝ)+((tc:ℝ)+2) := by dsimp only [ticks];push_cast;ring
      _ ≤ Kseed*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12+
          Kextra*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := add_le_add hSeedClock hTail
      _=(Kseed+Kextra)*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by ring

/- Attributed literal composition replay retaining the constructed seed
and runtime history; existing endpoint/code unchanged, zero repeated credit. -/
theorem exists_verified_literal_initial_reference_with_history {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) :
    ∃ (p : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ (ticks : ℕ) (final : MachineState) (D : NLAResolventTrueVectors.SourceData n 1 1),
          execute p ticks (initialState n A delta)=some final ∧ Halted p final ∧
          NLALocalIterationRootGeometry.Geometry final ∧ final.indices 0=n ∧ final.indices 1=1 ∧
          SourceWords n final D ∧ InitialHistory n q R A delta final ∧ final.registers 90000=delta ∧
          final.indices 107800=NLARootInitialPhasePolicy.initialDepth n ∧
          final.indices 107700=NLARootPhaseParameters.phaseM n (NLARootInitialPhasePolicy.initialDepth n) ∧
          final.indices 107710=NLARootPhaseParameters.phaseK n ∧
          (final.indices 91010:ℝ) ≤ logBudget ((n:ℝ)/delta) ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta ≤ ‖D.B.charpoly.discr‖ ∧
          (ticks:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨seedProgram,Kseed,hKseed,hSeed⟩:=NLARootSeedNormalizedStrong.exists_verified_strong_normalized_seed
  let C:ℕ:=NLARootOldPoleOuterProduct.coefficient q R+3002
  let Kextra:ℝ:=mainLogCoefficient ((C:ℝ)+10408) 12
  have hKextra : 0<Kextra := main_log_coefficient_positive _ _ (by positivity)
  refine ⟨literalProgram seedProgram scheme,Kseed+Kextra,by linarith only [hKseed,hKextra],?_⟩
  intro n A delta hn hd hHalf hA
  have hu : delta ≤ 1 := by linarith only [hHalf]
  obtain ⟨a,b,seed,normalized,heSeed,hhSeed,heNorm,hhNorm,hb,hCertificate,hSeedError,hSeedClock⟩:=
    hSeed n A delta hn hd hHalf hA
  have f:=literal_seed_facts n A delta seed normalized hCertificate hn hd hHalf hA
  have f0:=f.pc_transfer 0
  have fields:=literal_input_fields n A delta
  have hDelta : normalized.registers 90000=delta :=
    hCertificate.normalized.original.saved_delta.trans fields.2.2.2.1
  have hLevel:=literal_level_bound n A delta seed normalized hCertificate hn hd hu
  obtain ⟨tc,current,heC,hhC,hGeometry,hClockC,hN,hWidth,hL,hD,hDepth,hM,hK,hHistory,D,hWords,hError,hDiscr⟩:=
    NLARootInitialReferenceController.program_correct_with_history scheme hq {normalized with pc:=0} rfl A
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91084)
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91085) f0
  let ts:=a+1+(b+1+0)
  let ticks:=ts+1+(tc+1+0)
  have hTrace : ChainExecution (sources seedProgram scheme) (initialState n A delta) ticks current :=
    .cons _ _ (initialState n A delta) normalized current ts (tc+1+0) heNorm hhNorm
      (.cons _ [] normalized current current tc 0 heC hhC (.nil current))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources seedProgram scheme)
    (size seedProgram scheme) (by simp [sources]) (initialState n A delta) current ticks rfl hTrace
  let final:MachineState:={current with pc:=size seedProgram scheme}
  have hFinalDelta : final.registers 90000=delta := hD.trans hDelta
  have hRest : tc+2 ≤ C*(n+1)^2+10000*(n+1)+200*(normalized.indices 91010+1)+8 := by
    dsimp only [C]
    nlinarith only [hClockC,Nat.zero_le n,Nat.zero_le (n*n)]
  have hRestReal : (tc:ℝ)+2 ≤ (C:ℝ)*((n:ℝ)+1)^2+10000*((n:ℝ)+1)+
      200*((normalized.indices 91010:ℝ)+1)+8 := by exact_mod_cast hRest
  have hOver:=NLARootInitialReferenceClock.controller_main_clock C n (normalized.indices 91010)
    delta hn hd hu hLevel
  have hTail : (tc:ℝ)+2 ≤ Kextra*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := hRestReal.trans hOver
  have hHistoryCurrent : InitialHistory n q R A delta current :=
    ⟨seed,normalized,hCertificate,hHistory⟩
  have hHistoryFinal:=hHistoryCurrent.pc_transfer (size seedProgram scheme)
  refine ⟨ticks,final,D,he,program_halted seedProgram scheme final rfl,
    {hGeometry with},hN,hWidth,hWords,hHistoryFinal,hFinalDelta,hDepth,hM,hK,?_,?_,?_,?_⟩
  · change (current.indices 91010:ℝ) ≤ _
    rw [hL]
    exact hLevel
  · rw [hDelta] at hError
    exact hError
  · rw [hDelta] at hDiscr
    exact hDiscr
  · calc
      (ticks:ℝ)=(ts:ℝ)+((tc:ℝ)+2) := by dsimp only [ticks];push_cast;ring
      _ ≤ Kseed*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12+
          Kextra*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := add_le_add hSeedClock hTail
      _=(Kseed+Kextra)*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by ring

end NLARootLiteralInitialReference
end
