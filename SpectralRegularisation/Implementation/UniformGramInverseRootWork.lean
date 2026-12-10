module

public import SpectralRegularisation.Implementation.UniformGramInverseRecoveryWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAUniformGramInversePreparation
open NLAUniformGramInverseCore NLAUniformGramInverseRecovery NLAUniformGramInverseCropAlgebra
open NLAIdentityPaddingRefinement NLAMatrixMemoryRefinement NLAFastGramInverseRuntime
open scoped ComplexConjugate ComplexOrder

def rootClock (q R n : ℕ) : ℕ :=
  let level := Nat.clog 2 n
  let N := 2^level
  inverseClock q R 2000 level+2*NLAUniformMatrixRoot.rootClock q R N+500*(N*N+1)

def workspaceEnd (q R n a out : ℕ) : ℕ := max
  (gramEnd q R n (2^(Nat.clog 2 n)) a out)
  (recoveryEnd q R n (2^(Nat.clog 2 n)) (Nat.clog 2 n) a out)

/-- The entire root source chain constructs all padded/Gram/inverse/recovery
arrays from the raw input. Invertibility is a mathematical correctness
condition; no inverse, pivot, Gram or padded-array witness is an input. -/
theorem root_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a out : ℕ) (s : MachineState)
    (hN : s.indices 1300 = n) (hA : s.indices 1301 = a) (hOut : s.indices 1302 = out)
    (hUnit : IsUnit (readMatrix s.memory a n)) :
    ∃ ticks final, ChainExecution (rootSources scheme) s ticks final ∧ ticks ≤ rootClock q R n ∧
      readMatrix final.memory out n*readMatrix s.memory a n = 1 ∧
      readMatrix s.memory a n*readMatrix final.memory out n = 1 ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) → (x < freshBase n a out ∨ workspaceEnd q R n a out ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let level := Nat.clog 2 n
  let N := 2^level
  have hCover : n ≤ N := Nat.le_pow_clog (by decide : 1 < 2) n
  let P := paddedIdentity n N hCover (readMatrix s.memory a n)
  obtain ⟨setup,hSetup,hCaches,hZero,hOne,hTwo,hmSetup,hrSetup,hiSetup⟩ := setup_trace scheme n a out s hN hA hOut
  change Caches q R n N level a out setup at hCaches
  obtain ⟨tPrepare,prepared,hPrepare,htPrepare,hPrepared,hPreparedZero,hGram,hAH,hmPrepare,hiPrepare,hrPrepare⟩ :=
    preparation_trace scheme hq n N level a out hCover setup hCaches hZero
  rw [hmSetup] at hGram hAH
  have hPositive : (readMatrix prepared.memory (gramBase n N a out) N).PosDef := by
    rw [hGram]
    exact NLAPositiveGramSchur.gram_posDef _ (paddedIdentity_isUnit n N hCover _ hUnit)
  obtain ⟨tCore,inverted,hCore,htCore,hInverted,hInverse,hCoreAH,hmCore,hiCore,hrCore⟩ :=
    core_trace scheme hq n N level a out rfl prepared hPrepared hPreparedZero hPositive
  rw [hGram] at hInverse
  rw [hAH] at hCoreAH
  obtain ⟨tRecovery,recovered,hRecovery,htRecovery,hRecovered,hRecoveredZero,hProduct,hmRecovery,hiRecovery,hrRecovery⟩ :=
    recovery_trace scheme hq n N level a out inverted hInverted
  rw [hCoreAH] at hProduct
  have hRecoveredInverse : readMatrix recovered.memory (recoveryBase q R n N level a out) N*P = 1 := by
    rw [hProduct]
    exact (NLAFastGramInverseAlgebra.gram_recovery P
      (readMatrix inverted.memory (NLAPositiveInverseLayout.output (gramBase n N a out) N) N) hInverse).1
  obtain ⟨tCrop,final,hCrop,htCrop,hCropValue,hmCrop,hiCrop,hrCrop⟩ :=
    crop_trace q R n N level a out hCover recovered hRecovered hRecoveredZero
  have hFinalInverse := crop_padded_inverse n N hCover (readMatrix s.memory a n)
    (readMatrix recovered.memory (recoveryBase q R n N level a out) N) hRecoveredInverse
  rw [←hCropValue] at hFinalInverse
  change ChainExecution [NLANaturalIndexCode.program initialAssignments,maximumProgram,
    NLAMatrixRadixPadding.paddingProgram 2,NLANaturalIndexCode.program (layoutAssignments q R)] s
      (3*Nat.clog 2 n+39) setup at hSetup
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append hSetup hPrepare) hCore) hRecovery) hCrop
  let ticks := (3*level+39)+tPrepare+tCore+tRecovery+tCrop
  have hTrace : ChainExecution (rootSources scheme) s ticks final := by
    simpa only [ticks,level,rootSources,preparationSources,coreSources,recoverySources,cropSources,List.append_assoc,
      List.cons_append,List.nil_append] using hAll
  have hRecoveryCover := NLAMatrixRootSetup.rawEnd_covers N
    (NLAPositiveInverseLayout.output (gramBase n N a out) N) (transposeBase n N a out) (recoveryBase q R n N level a out)
  have hRecoveryEnd : recoveryBase q R n N level a out ≤ recoveryEnd q R n N level a out := by
    have h := hRecoveryCover.2.2
    unfold recoveryEnd NLAUniformMatrixRoot.workspaceEnd
    omega
  refine ⟨ticks,final,hTrace,?_,hFinalInverse.1,hFinalInverse.2,?_,?_,?_⟩
  · have hLog : level ≤ n := Nat.clog_le_of_le_pow ((Nat.lt_pow_self (by decide : 1 < 2) : n < 2^n).le)
    have hSquare : N ≤ N*N+1 := (Nat.le_mul_self N).trans (Nat.le_add_right _ _)
    change ticks ≤ inverseClock q R 2000 level+2*NLAUniformMatrixRoot.rootClock q R N+500*(N*N+1)
    dsimp only [ticks]
    omega
  · intro x hOutApart hx
    have hEnd : workspaceEnd q R n a out = max (gramEnd q R n N a out) (recoveryEnd q R n N level a out) := rfl
    rw [hEnd] at hx
    have hPrepareApart : x < freshBase n a out ∨ gramEnd q R n N a out ≤ x := by omega
    have hCoreApart : x < freshBase n a out ∨ recoveryBase q R n N level a out ≤ x := by omega
    have hRecoveryApart : x < freshBase n a out ∨ recoveryEnd q R n N level a out ≤ x := by omega
    exact (hmCrop x hOutApart).trans ((hmRecovery x hRecoveryApart).trans
      ((hmCore x hCoreApart).trans ((hmPrepare x hPrepareApart).trans (congrFun hmSetup x))))
  · intro i hi
    exact (hiCrop i hi).trans ((hiRecovery i hi).trans ((hiCore i hi).trans ((hiPrepare i hi).trans (hiSetup i hi))))
  · intro i hi
    exact (hrCrop i hi).trans ((hrRecovery i hi).trans ((hrCore i hi).trans ((hrPrepare i hi).trans (congrFun hrSetup i))))

theorem rootProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a out : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1300 = n) (hA : s.indices 1301 = a) (hOut : s.indices 1302 = out)
    (hUnit : IsUnit (readMatrix s.memory a n)) :
    ∃ ticks final, execute (rootProgram scheme) ticks s = some final ∧ Halted (rootProgram scheme) final ∧
      final.pc = programSize (rootSources scheme) ∧ ticks ≤ rootClock q R n ∧
      readMatrix final.memory out n*readMatrix s.memory a n = 1 ∧
      readMatrix s.memory a n*readMatrix final.memory out n = 1 ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) → (x < freshBase n a out ∨ workspaceEnd q R n a out ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hm,hi,hr⟩ := root_trace scheme hq n a out s hN hA hOut hUnit
  have hNonempty : rootSources scheme ≠ [] := by simp [rootSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (rootSources scheme))
  simp only [List.nil_append,List.length_nil,if_neg hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (rootSources scheme)}
  refine ⟨ticks,final,he,?_,rfl,ht,hLeft,hRight,hm,hi,hr⟩
  change (rootProgram scheme)[programSize (rootSources scheme)]? = some .halt
  rw [rootProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLAUniformGramInverseRoot
