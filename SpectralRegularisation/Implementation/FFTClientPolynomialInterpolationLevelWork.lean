module

/- Attributed source port of PolynomialInterpolationLevelWork; original pinned source SHA256 35b8141f2e2f14aaaeb1f8d69a758b673016e198c07f18bc446590694ba25c94. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationLevelLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationLevel
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode Polynomial
open NLAFFTClientPolynomialInterpolationLevelProgram NLAFFTClientPolynomialInterpolationLevelLoop

theorem ready_invariant (s : MachineState) (P weightedSource productSource output
    weightedStride productStride outputStride : ℕ) (weighted product : ℕ → Polynomial ℂ)
    (hP : s.indices 3001=P) (hW : s.indices 3002=weightedSource) (hProduct : s.indices 3003=productSource)
    (hOutput : s.indices 3004=output) (hWStep : s.indices 3005=weightedStride)
    (hPStep : s.indices 3006=productStride) (hOStep : s.indices 3007=outputStride) :
    LevelInvariant s P weightedSource productSource output weightedStride productStride outputStride weighted product 0 (ready s) := by
  refine {
    capacity := by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hP
    weightedStep := by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hWStep
    productStep := by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hPStep
    outputStep := by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hOStep
    doubleWeightedStep := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hWStep,Nat.mul_comm]
    doubleProductStep := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hPStep,Nat.mul_comm]
    weightedCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hW]
    productCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hProduct]
    outputCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hOutput]
    coefficients := by intro i hi;omega
    memory := by intro z hz;exact congrFun (run_memory setupAssignments s) z
    indices := ?_
    registers := by intro r hr;exact congrFun (run_reals setupAssignments s) r }
  intro r hr
  apply run_index_outside
  simp [setupAssignments,destination]
  omega

theorem levelProgram_correct (k P M weightedSource productSource output weightedStride productStride outputStride : ℕ)
    (hk : 32 ≤ k) (hP : 0 < P) (weighted product : ℕ → Polynomial ℂ)
    (hWDegree : ∀ i < 2*M, (weighted i).degree < (P : WithBot ℕ))
    (hPDegree : ∀ i < 2*M, (product i).degree < (P : WithBot ℕ))
    (hWStride : 2*P ≤ weightedStride) (hPStride : 2*P ≤ productStride) (hOStride : rowExtent k P ≤ outputStride)
    (hWBefore : weightedSource+2*M*weightedStride ≤ output) (hPBefore : productSource+2*M*productStride ≤ output)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 3000=M) (hCapacity : s.indices 3001=P)
    (hW : s.indices 3002=weightedSource) (hProduct : s.indices 3003=productSource) (hOutput : s.indices 3004=output)
    (hWStep : s.indices 3005=weightedStride) (hPStep : s.indices 3006=productStride) (hOStep : s.indices 3007=outputStride)
    (hWWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (weightedSource+i*weightedStride) c = (weighted i).coeff c)
    (hPWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (productSource+i*productStride) c = (product i).coeff c) :
    ∃ ticks final, execute (levelProgram k) ticks s = some final ∧ Halted (levelProgram k) final ∧
      final.pc=(rowCode k).length+22 ∧ ticks ≤ M*(rowClock k P+13)+11 ∧ final.indices 3008=M ∧
      (∀ i < M, ∀ c < 2*P-1, readComplex final.memory (output+i*outputStride) c =
        (weighted (2*i)*product (2*i+1)+product (2*i)*weighted (2*i+1)).coeff c) ∧
      (∀ z, z < output ∨ output+M*outputStride ≤ z → final.memory z=s.memory z) ∧
      (∀ r, 3020 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=s.registers r) := by
  have hInit := ready_invariant s P weightedSource productSource output weightedStride productStride outputStride
    weighted product hCapacity hW hProduct hOutput hWStep hPStep hOStep
  obtain ⟨ticks,final,he,hp,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at (levelProgram k) 3008 3009 3010 10 11 ((rowCode k).length+22) M (rowClock k P+11)
      (by decide) (by decide) (guard_fetch k)
      (LevelInvariant s P weightedSource productSource output weightedStride productStride outputStride weighted product)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution k P M weightedSource productSource output weightedStride productStride outputStride j
          hk hP weighted product hWDegree hPDegree hWStride hPStride hOStride hWBefore hPBefore
          s current hWWords hPWords hCurrent hj hc hl ho)
      M 0 (ready s) (by omega)
      (by rw [ready,run_pc,hpc];rfl)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value])
      (by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hM)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value]) hInit
  have hTrace : execute (levelProgram k) (10+ticks) s=some final := by
    rw [execute_add,NLAFFTClientPolynomialInterpolationLevelProgram.setup_execute k s hpc,Option.bind_some]
    exact he
  have hHalt : Halted (levelProgram k) final := by
    change (levelProgram k)[final.pc]?=some .halt
    rw [hp]
    exact NLAFFTClientPolynomialInterpolationLevelProgram.halt_fetch k
  have hCost : rowClock k P+11+2=rowClock k P+13 := by omega
  rw [hCost] at ht
  exact ⟨10+ticks,final,hTrace,hHalt,hp,by omega,hCounter,hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩

theorem levelProgram_in_caller (before after : Program) (stop : Instruction)
    (k P M weightedSource productSource output weightedStride productStride outputStride : ℕ)
    (hk : 32 ≤ k) (hP : 0 < P) (weighted product : ℕ → Polynomial ℂ)
    (hWDegree : ∀ i < 2*M, (weighted i).degree < (P : WithBot ℕ))
    (hPDegree : ∀ i < 2*M, (product i).degree < (P : WithBot ℕ))
    (hWStride : 2*P ≤ weightedStride) (hPStride : 2*P ≤ productStride) (hOStride : rowExtent k P ≤ outputStride)
    (hWBefore : weightedSource+2*M*weightedStride ≤ output) (hPBefore : productSource+2*M*productStride ≤ output)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 3000=M) (hCapacity : s.indices 3001=P)
    (hW : s.indices 3002=weightedSource) (hProduct : s.indices 3003=productSource) (hOutput : s.indices 3004=output)
    (hWStep : s.indices 3005=weightedStride) (hPStep : s.indices 3006=productStride) (hOStep : s.indices 3007=outputStride)
    (hWWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (weightedSource+i*weightedStride) c = (weighted i).coeff c)
    (hPWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (productSource+i*productStride) c = (product i).coeff c) :
    ∃ ticks final, execute (embedProgram before (levelProgram k) after stop) ticks s = some final ∧
      (embedProgram before (levelProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+((rowCode k).length+22) ∧ ticks ≤ M*(rowClock k P+13)+11 ∧
      final.indices 3008=M ∧
      (∀ i < M, ∀ c < 2*P-1, readComplex final.memory (output+i*outputStride) c =
        (weighted (2*i)*product (2*i+1)+product (2*i)*weighted (2*i+1)).coeff c) ∧
      (∀ z, z < output ∨ output+M*outputStride ≤ z → final.memory z=s.memory z) ∧
      (∀ r, 3020 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hCount,hw,hm,hi,hr⟩ := levelProgram_correct k P M weightedSource productSource
    output weightedStride productStride outputStride hk hP weighted product hWDegree hPDegree hWStride hPStride
    hOStride hWBefore hPBefore initial rfl hM hCapacity hW hProduct hOutput hWStep hPStep hOStep hWWords hPWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (levelProgram k) after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (levelProgram k) after stop result hh,
    congrArg (before.length+·) hp,ht,hCount,hw,hm,hi,hr⟩

end NLAFFTClientPolynomialInterpolationLevel
