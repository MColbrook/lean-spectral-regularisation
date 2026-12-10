module

/- Attributed source port of PolynomialInterpolationLevelLoopWork; original pinned source SHA256 350acceb8c7b886e032571fdc2be34c3cb16b5150fcf0948cea5a26c3407aa44. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationLevelCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationLevelLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode Polynomial
open NLAFFTClientPolynomialInterpolationLevelProgram NLAFFTClientPolynomialInterpolationLevelCalls

structure LevelInvariant (initial : MachineState) (P weightedSource productSource output
    weightedStride productStride outputStride : ℕ) (weighted product : ℕ → Polynomial ℂ)
    (j : ℕ) (s : MachineState) : Prop where
  capacity : s.indices 3001 = P
  weightedStep : s.indices 3005 = weightedStride
  productStep : s.indices 3006 = productStride
  outputStep : s.indices 3007 = outputStride
  doubleWeightedStep : s.indices 3015 = 2*weightedStride
  doubleProductStep : s.indices 3016 = 2*productStride
  weightedCursor : s.indices 3012 = weightedSource+(2*j)*weightedStride
  productCursor : s.indices 3013 = productSource+(2*j)*productStride
  outputCursor : s.indices 3014 = output+j*outputStride
  coefficients : ∀ i < j, ∀ c < 2*P-1, readComplex s.memory (output+i*outputStride) c =
    (weighted (2*i)*product (2*i+1)+product (2*i)*weighted (2*i+1)).coeff c
  memory : ∀ z, z < output ∨ output+j*outputStride ≤ z → s.memory z = initial.memory z
  indices : ∀ r, 3020 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 32 ≤ r → s.registers r = initial.registers r

theorem body_execution (k P M weightedSource productSource output weightedStride productStride outputStride j : ℕ)
    (hk : 32 ≤ k) (hP : 0 < P) (weighted product : ℕ → Polynomial ℂ)
    (hWDegree : ∀ i < 2*M, (weighted i).degree < (P : WithBot ℕ))
    (hPDegree : ∀ i < 2*M, (product i).degree < (P : WithBot ℕ))
    (hWStride : 2*P ≤ weightedStride) (hPStride : 2*P ≤ productStride)
    (hOStride : rowExtent k P ≤ outputStride)
    (hWBefore : weightedSource+2*M*weightedStride ≤ output)
    (hPBefore : productSource+2*M*productStride ≤ output)
    (initial s : MachineState)
    (hWWords : ∀ i < 2*M, ∀ c < P, readComplex initial.memory (weightedSource+i*weightedStride) c = (weighted i).coeff c)
    (hPWords : ∀ i < 2*M, ∀ c < P, readComplex initial.memory (productSource+i*productStride) c = (product i).coeff c)
    (hInv : LevelInvariant initial P weightedSource productSource output weightedStride productStride outputStride weighted product j s)
    (hj : j < M) (hCounter : s.indices 3008 = j) (hLimit : s.indices 3009 = M) (hOne : s.indices 3010 = 1) :
    ∃ ticks final, execute (levelProgram k) ticks {s with pc := 11} = some final ∧
      ticks ≤ rowClock k P+11 ∧
      (levelProgram k)[final.pc]? = some (.indexAdd 3008 3008 3010 10) ∧
      final.indices 3008 = j ∧ final.indices 3009 = M ∧ final.indices 3010 = 1 ∧
      LevelInvariant initial P weightedSource productSource output weightedStride productStride outputStride
        weighted product (j+1) (countedLoopBump final 3008 3010 10) := by
  have hLeft : 2*j < 2*M := by omega
  have hRight : 2*j+1 < 2*M := by omega
  have hWRead (i : ℕ) (hi : i < 2*M) : ∀ c < P,
      readComplex s.memory (weightedSource+i*weightedStride) c = (weighted i).coeff c := by
    have hEnd := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end P M weightedSource output weightedStride i hi hWStride hWBefore
    intro c hc
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory s.memory
      (weightedSource+i*weightedStride) P output (fun z hz => hInv.memory z (Or.inl hz)) hEnd c hc).trans (hWWords i hi c hc)
  have hPRead (i : ℕ) (hi : i < 2*M) : ∀ c < P,
      readComplex s.memory (productSource+i*productStride) c = (product i).coeff c := by
    have hEnd := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end P M productSource output productStride i hi hPStride hPBefore
    intro c hc
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory s.memory
      (productSource+i*productStride) P output (fun z hz => hInv.memory z (Or.inl hz)) hEnd c hc).trans (hPWords i hi c hc)
  let args := argumentState {s with pc := 11}
  have hArgs : args.indices 1100=P ∧ args.indices 1101=weightedSource+(2*j)*weightedStride ∧
      args.indices 1102=productSource+(2*j)*productStride ∧
      args.indices 1103=productSource+(2*j+1)*productStride ∧
      args.indices 1104=weightedSource+(2*j+1)*weightedStride ∧ args.indices 1105=output+j*outputStride := by
    have hv := arguments_values {s with pc := 11}
    simpa [args,hInv.capacity,hInv.weightedCursor,hInv.productCursor,hInv.outputCursor,
      hInv.productStep,hInv.weightedStep,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hv
  have hAMemory : args.memory=s.memory := run_memory arguments _
  have hAReals : args.registers=s.registers := run_reals arguments _
  have hAPC : args.pc=18 := by
    dsimp only [args,argumentState]
    rw [run_pc]
    rfl
  have hEndWL := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end P M weightedSource output weightedStride (2*j) hLeft hWStride hWBefore
  have hEndWR := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end P M weightedSource output weightedStride (2*j+1) hRight hWStride hWBefore
  have hEndPL := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end P M productSource output productStride (2*j) hLeft hPStride hPBefore
  have hEndPR := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end P M productSource output productStride (2*j+1) hRight hPStride hPBefore
  obtain ⟨ticks,result,he,hp,ht,hw,hm,hi,hr⟩ := row_execute k P
    (weightedSource+(2*j)*weightedStride) (productSource+(2*j)*productStride)
    (productSource+(2*j+1)*productStride) (weightedSource+(2*j+1)*weightedStride) (output+j*outputStride)
    hk hP (by omega) (by omega) (by omega) (by omega)
    (weighted (2*j)) (product (2*j)) (product (2*j+1)) (weighted (2*j+1))
    (hWDegree _ hLeft) (hPDegree _ hLeft) (hPDegree _ hRight) (hWDegree _ hRight)
    args hAPC hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2.1 hArgs.2.2.2.2.1 hArgs.2.2.2.2.2
    (by simpa only [hAMemory] using hWRead (2*j) hLeft)
    (by simpa only [hAMemory] using hPRead (2*j) hLeft)
    (by simpa only [hAMemory] using hPRead (2*j+1) hRight)
    (by simpa only [hAMemory] using hWRead (2*j+1) hRight)
  rw [hAMemory] at hm
  have hMeta (r : ℕ) (hr' : 3000 ≤ r) : result.indices r=s.indices r :=
    (hi r (by omega)).trans (argumentState_indices {s with pc := 11} r hr')
  have hReals (r : ℕ) (hr' : 32 ≤ r) : result.registers r=s.registers r :=
    (hr r hr').trans (congrFun hAReals r)
  let final := advanced k result
  have hTrace : execute (levelProgram k) (7+(ticks+3)) {s with pc := 11} = some final := by
    rw [execute_add,arguments_execute k _ rfl,Option.bind_some]
    change execute (levelProgram k) (ticks+3) args = some final
    rw [execute_add,he,Option.bind_some]
    exact advance_execute k result hp
  have hFour : 4*P ≤ outputStride := by
    have h := hOStride
    unfold rowExtent at h
    nlinarith only [h,Nat.zero_le (k*P)]
  have hNew : LevelInvariant initial P weightedSource productSource output weightedStride productStride outputStride
      weighted product (j+1) (countedLoopBump final 3008 3010 10) := by
    refine {
      capacity := ?_
      weightedStep := ?_
      productStep := ?_
      outputStep := ?_
      doubleWeightedStep := ?_
      doubleProductStep := ?_
      weightedCursor := ?_
      productCursor := ?_
      outputCursor := ?_
      coefficients := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · simpa [final,advanced,countedLoopBump] using (hMeta 3001 (by decide)).trans hInv.capacity
    · simpa [final,advanced,countedLoopBump] using (hMeta 3005 (by decide)).trans hInv.weightedStep
    · simpa [final,advanced,countedLoopBump] using (hMeta 3006 (by decide)).trans hInv.productStep
    · simpa [final,advanced,countedLoopBump] using (hMeta 3007 (by decide)).trans hInv.outputStep
    · simpa [final,advanced,countedLoopBump] using (hMeta 3015 (by decide)).trans hInv.doubleWeightedStep
    · simpa [final,advanced,countedLoopBump] using (hMeta 3016 (by decide)).trans hInv.doubleProductStep
    · simp [final,advanced,countedLoopBump,hMeta 3012 (by decide),hMeta 3015 (by decide),
        hInv.weightedCursor,hInv.doubleWeightedStep]
      ring
    · simp [final,advanced,countedLoopBump,hMeta 3013 (by decide),hMeta 3016 (by decide),
        hInv.productCursor,hInv.doubleProductStep]
      ring
    · simp [final,advanced,countedLoopBump,hMeta 3014 (by decide),hMeta 3007 (by decide),
        hInv.outputCursor,hInv.outputStep]
      ring
    · intro i hi' c hc
      change readComplex result.memory (output+i*outputStride) c = _
      by_cases hOld : i < j
      · exact (NLAFFTClientPolynomialProductTreeLevelLoop.previous_row_preserved s.memory result.memory P output outputStride i j
          hFour hOld (fun z hz => hm z (Or.inl hz)) c hc).trans (hInv.coefficients i hOld c hc)
      · have heq : i=j := by omega
        simpa only [heq] using hw c hc
    · exact NLAFFTClientPolynomialProductTreeLevelLoop.extended_memory initial.memory s.memory result.memory output outputStride
        (rowExtent k P) j hOStride hInv.memory hm
    · intro r hr'
      exact (show (countedLoopBump final 3008 3010 10).indices r=result.indices r by
        simp [final,advanced,countedLoopBump,Function.update_of_ne (by omega : r ≠ 3008),
          Function.update_of_ne (by omega : r ≠ 3012),Function.update_of_ne (by omega : r ≠ 3013),
          Function.update_of_ne (by omega : r ≠ 3014)]).trans ((hMeta r (by omega)).trans (hInv.indices r hr'))
    · intro r hr'
      exact (hReals r hr').trans (hInv.registers r hr')
  refine ⟨7+(ticks+3),final,hTrace,by omega,increment_fetch k,?_,?_,?_,hNew⟩
  · simpa [final,advanced] using (hMeta 3008 (by decide)).trans hCounter
  · simpa [final,advanced] using (hMeta 3009 (by decide)).trans hLimit
  · simpa [final,advanced] using (hMeta 3010 (by decide)).trans hOne

end NLAFFTClientPolynomialInterpolationLevelLoop
