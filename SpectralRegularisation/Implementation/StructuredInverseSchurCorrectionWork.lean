module

public import SpectralRegularisation.Implementation.StructuredInverseSchurLowerWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurCorrection
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation NLAStructuredInverseSchurUpper
open NLASkinnyDenseSetup (readRect_low_frame)

def correctionEnd (q R : ℕ) (d : Data) : ℕ := max (schurBase d)
  (NLAStoredStructuredProductNumeratorCall.workspaceEnd q R (correctionData d))

theorem correction_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (original : ℕ → ℝ) (s : MachineState) (h : Caches d s)
    (hLive : LiveValues d original s)
    (hP : readRect s.memory (upperSolve d) d.n d.n = P d original)
    (hQ : readRect s.memory (lowerSolve d) d.n d.n = Q d original)
    (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect original d.k d.n d.n*M = 1) (hMK : M*readRect original d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d original M) (hInjective : Function.Injective (rightValues d original)) :
    ∃ ticks final, ChainExecution [program correctionArguments,NLAStoredStructuredProductProgram.structuredProductProgram scheme] s ticks final ∧
      ticks ≤ NLAStoredStructuredProductProgram.productClock q R (correctionData d)+13 ∧
      readRect final.memory (correction d) d.n d.n = Q d original*readRect original d.b d.n d.n ∧
      readRect final.memory (upperSolve d) d.n d.n = P d original ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d original ∧ Caches d final ∧ LiveValues d original final ∧
      (∀ x, x < correction d ∨ correctionEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4200 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let ready := run correctionArguments {s with pc := 0}
  have hArgs : NLAStoredStructuredProductProgram.Inputs (correctionData d) ready := by
    constructor <;> simp [ready,correctionData,correctionArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.lowerSolve_eq,h.b_eq,h.schurU_eq,h.rightFactor_eq,h.u1_eq,h.v2_eq,
      h.rightNodes_eq,h.correction_eq,h.zero]
  have hArgsFrame (i : ℕ) (hi : 4200 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [correctionArguments,destination]
    omega
  have hSource : NLAStoredStructuredProductProgram.Inputs (correctionData d) {ready with pc := 0} :=
    ⟨hArgs.n_eq,hArgs.w_eq,hArgs.a_eq,hArgs.b_eq,hArgs.ua_eq,hArgs.va_eq,hArgs.ub_eq,hArgs.vb_eq,
      hArgs.nodeA_eq,hArgs.nodeC_eq,hArgs.output_eq⟩
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hNodeEnd : d.rightNodes+2*d.n ≤ correction d := by
    have hn := hLayout.2.2.2.2.2.2.2.2.2
    simp only [correction,lowerSolve,upperSolve,schurV,schurU,rightFactor,leftFactor]
    omega
  have hSeparate : NLAStoredStructuredProductCompletionCall.OutputSeparated (correctionData d) :=
    ⟨Or.inr hNodeEnd,Or.inr hNodeEnd⟩
  have hNodes := LiveValues.nodes d original s hLive hLayout
  have hBValue := readRect_low_frame original s.memory d.b d.n d.n d.base
    (by simpa only [squareWords] using hLayout.2.1) hLive.source_memory
  have hU1Value := readRect_low_frame original s.memory d.u1 d.n d.w d.base
    (by simpa only [thinWords] using hLayout.2.2.2.2.1) hLive.source_memory
  have hV2Value := readRect_low_frame original s.memory d.v2 d.w d.n d.base
    (by simpa only [thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hLayout.2.2.2.2.2.2.2.1) hLive.source_memory
  have hFirst : Matrix.diagonal (rightValues d s.memory)*readRect s.memory (lowerSolve d) d.n d.n-
      readRect s.memory (lowerSolve d) d.n d.n*Matrix.diagonal (leftValues d original) =
      readRect s.memory (schurU d) d.n d.w*readRect s.memory (rightFactor d) d.w d.n := by
    rw [hNodes.2,hQ,hLive.u_eq,hLive.right_eq]
    exact lower_displacement d original M hKM hMK hDisp
  have hSecond : Matrix.diagonal (leftValues d original)*readRect s.memory d.b d.n d.n-
      readRect s.memory d.b d.n d.n*Matrix.diagonal (rightValues d s.memory) =
      readRect s.memory d.u1 d.n d.w*readRect s.memory d.v2 d.w d.n := by
    rw [hBValue,hNodes.2,hU1Value,hV2Value]
    obtain ⟨hLeading,hUpper,hLower,hLast⟩ := NLAStructuredSchurBlockDisplacement.block_relations M
      (Matrix.diagonal (leftValues d original)) (readRect original d.lowerRight d.n d.n)
      (Matrix.diagonal (rightValues d original)) (readRect original d.b d.n d.n)
      (readRect original d.c d.n d.n) (readRect original d.u1 d.n d.w) (readRect original d.u2 d.n d.w)
      (readRect original d.v1 d.w d.n) (readRect original d.v2 d.w d.n) hDisp
    exact hUpper
  have hFirstReady : Matrix.diagonal (rightValues d ready.memory)*readRect ready.memory (lowerSolve d) d.n d.n-
      readRect ready.memory (lowerSolve d) d.n d.n*Matrix.diagonal (leftValues d original) =
      readRect ready.memory (schurU d) d.n d.w*readRect ready.memory (rightFactor d) d.w d.n := by rw [hmArgs];exact hFirst
  have hSecondReady : Matrix.diagonal (leftValues d original)*readRect ready.memory d.b d.n d.n-
      readRect ready.memory d.b d.n d.n*Matrix.diagonal (rightValues d ready.memory) =
      readRect ready.memory d.u1 d.n d.w*readRect ready.memory d.v2 d.w d.n := by rw [hmArgs];exact hSecond
  have hAligned : ∀ i j : Fin d.n, rightValues d ready.memory i = rightValues d ready.memory j → i=j := by
    rw [hmArgs,hNodes.2]
    exact hInjective
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hOldCache,hm,hi,hr⟩ :=
    NLAStoredStructuredProductClient.structuredProductProgram_mul scheme hq (correctionData d) {ready with pc := 0}
      rfl hSource hSeparate (Matrix.diagonal (leftValues d original)) hFirstReady hSecondReady hAligned
  rw [hmArgs] at hValue hm
  change readRect final.memory (correction d) d.n d.n =
    readRect s.memory (lowerSolve d) d.n d.n*readRect s.memory d.b d.n d.n at hValue
  rw [hQ,hBValue] at hValue
  have hFresh : correction d ≤ NLAStoredStructuredProductProgram.freshBase (correctionData d) := by
    simp only [NLAStoredStructuredProductProgram.freshBase,correctionData]
    omega
  have hMemory (x : ℕ) (hx : x < correction d ∨ correctionEnd q R d ≤ x) : final.memory x = s.memory x := by
    rcases hx with hx|hx
    · exact hm x (Or.inl hx) (Or.inl (hx.trans_le hFresh))
    · have hOut : correction d+2*d.n*d.n ≤ x := by
        have he := (le_max_left _ _).trans hx
        simpa only [schurBase,squareWords] using he
      exact hm x (Or.inr hOut) (Or.inr ((le_max_right _ _).trans hx))
  have hLow (x : ℕ) (hx : x < correction d) : final.memory x = s.memory x := hMemory x (Or.inl hx)
  have hPFinal := readRect_low_frame s.memory final.memory (upperSolve d) d.n d.n (correction d)
    (by simp [correction,lowerSolve,squareWords]) hLow
  have hQFinal := readRect_low_frame s.memory final.memory (lowerSolve d) d.n d.n (correction d)
    (by simp [correction,squareWords]) hLow
  rw [hP] at hPFinal
  rw [hQ] at hQFinal
  have hStop : upperSolve d ≤ correction d := by simp [correction,lowerSolve]
    <;> omega
  refine ⟨correctionArguments.length+t+2,final,
    NLAStructuredProductKernelCalls.arguments_kernel_trace correctionArguments _ s final t he hh,
    by change 11+t+2 ≤ _;omega,hValue,hPFinal,hQFinal,
    Caches.transfer d h (by intro i hlo hhi;exact (hi i (by omega)).trans (hArgsFrame i hlo)),
    LiveValues.transfer d original s final hLive (correction d) hStop hLow,hMemory,?_,?_⟩
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLAStructuredInverseSchurCorrection
