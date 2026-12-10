module

public import SpectralRegularisation.Implementation.StructuredInverseSchurCorrectionWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurSubtraction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation
open NLASkinnyDenseSetup (readRect_low_frame)

theorem subtraction_trace (d : Data) (original : ℕ → ℝ) (s : MachineState) (h : Caches d s)
    (hLive : LiveValues d original s) (hLayout : Layout d)
    (hP : readRect s.memory (upperSolve d) d.n d.n = P d original)
    (hQ : readRect s.memory (lowerSolve d) d.n d.n = Q d original)
    (hCorrection : readRect s.memory (correction d) d.n d.n = Q d original*readRect original d.b d.n d.n) :
    ∃ ticks final, ChainExecution [program subtractionArguments,NLARealWordSubtract.subtractProgram] s ticks final ∧
      ticks ≤ 18*d.n*d.n+13 ∧ readRect final.memory (schurBase d) d.n d.n = S d original ∧
      readRect final.memory (upperSolve d) d.n d.n = P d original ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d original ∧
      readRect final.memory (correction d) d.n d.n = Q d original*readRect original d.b d.n d.n ∧
      Caches d final ∧ LiveValues d original final ∧
      (∀ x, x < schurBase d ∨ liveEnd d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4200 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let ready := run subtractionArguments {s with pc := 0}
  have hArgs : ready.indices 0 = 2*d.n*d.n ∧ ready.indices 15 = d.lowerRight ∧
      ready.indices 16 = correction d ∧ ready.indices 17 = schurBase d := by
    simp [ready,subtractionArguments,run,applyAssignment,value,destination,h.square_eq,h.lowerRight_eq,
      h.correction_eq,h.schurBase_eq,h.zero,squareWords]
  have hArgsFrame (i : ℕ) (hi : 4200 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [subtractionArguments,destination]
    omega
  have hBefore : d.base ≤ schurBase d := by
    simp only [schurBase,correction,lowerSolve,upperSolve,schurV,schurU,rightFactor,leftFactor]
    omega
  have hLeft : d.lowerRight+2*d.n*d.n ≤ schurBase d := by
    have hOriginal : d.lowerRight+2*d.n*d.n ≤ d.base := by
      simpa only [squareWords] using hLayout.2.2.2.1
    exact hOriginal.trans hBefore
  have hRight : correction d+2*d.n*d.n ≤ schurBase d := by simp [schurBase,squareWords]
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hm,hCount,hi,hr⟩ :=
    NLARealWordSubtractRect.subtractProgram_rectangular_correct d.n d.n d.lowerRight (correction d) (schurBase d)
      {ready with pc := 0} rfl hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2 (Or.inr hLeft) (Or.inr hRight)
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue hm
  have hDValue := readRect_low_frame original s.memory d.lowerRight d.n d.n d.base
    (by simpa only [squareWords] using hLayout.2.2.2.1) hLive.source_memory
  rw [hDValue,hCorrection] at hValue
  have hLow (x : ℕ) (hx : x < schurBase d) : final.memory x = s.memory x := hm x (Or.inl hx)
  have hPBound : upperSolve d+2*d.n*d.n ≤ schurBase d := by
    simp only [schurBase,correction,lowerSolve,squareWords]
    omega
  have hQBound : lowerSolve d+2*d.n*d.n ≤ schurBase d := by
    simp only [schurBase,correction,squareWords]
    omega
  have hPFinal := readRect_low_frame s.memory final.memory (upperSolve d) d.n d.n (schurBase d) hPBound hLow
  have hQFinal := readRect_low_frame s.memory final.memory (lowerSolve d) d.n d.n (schurBase d) hQBound hLow
  have hCFinal := readRect_low_frame s.memory final.memory (correction d) d.n d.n (schurBase d) hRight hLow
  rw [hP] at hPFinal
  rw [hQ] at hQFinal
  rw [hCorrection] at hCFinal
  have hStop : upperSolve d ≤ schurBase d := by
    simp only [schurBase,correction,lowerSolve]
    omega
  refine ⟨subtractionArguments.length+t+2,final,
    NLAStructuredProductKernelCalls.arguments_kernel_trace subtractionArguments _ s final t he hh,
    by change 4+t+2 ≤ _;omega,hValue,hPFinal,hQFinal,hCFinal,
    Caches.transfer d h (by intro i hlo hhi;exact (hi i (by omega)).trans (hArgsFrame i hlo)),
    LiveValues.transfer d original s final hLive (schurBase d) hStop hLow,?_,?_,?_⟩
  · intro x hx;exact hm x hx
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i (by omega)).trans (congrFun hrArgs i)

end NLAStructuredInverseSchurSubtraction
