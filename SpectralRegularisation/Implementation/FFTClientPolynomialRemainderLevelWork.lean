module

/- Attributed source port of PolynomialRemainderLevelWork; original pinned source SHA256 255c57a08713e642f0b29b0efcb5fc3e1dfcb7421242ffdccab8243df9cfb1fe. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderLevelLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderLevel
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAFFTClientPolynomialRemainderLevelProgram NLAFFTClientPolynomialRemainderLevelLoop
  NLAPolynomialProductTreeAlgebra NLAPolynomialRemainderTreeAlgebra NLAFFTClientPolynomialRemainderPairTree

theorem ready_invariant (s : MachineState) (k m h psrc qsrc output stride W : ℕ) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hR : s.indices 2481 = 2^h) (hP : s.indices 2482 = psrc) (hQ : s.indices 2483 = qsrc)
    (hOutput : s.indices 2484 = output) (hW : s.indices 2485 = W) (hStride : s.indices 2486 = stride) :
    LevelInvariant s k m h psrc qsrc output stride W p points 0 (ready s) := by
  refine {
    capacity := ?_
    workspace := ?_
    divisorStride := ?_
    parentStep := ?_
    divisorStep := ?_
    parentCursor := ?_
    divisorCursor := ?_
    outputCursor := ?_
    coefficients := by intro i hi;omega
    memory := by intro x hx hWork;exact congrFun (run_memory setupAssignments s) x
    indices := ?_
    registers := by intro r hr;exact congrFun (run_reals setupAssignments s) r }
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hR]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hW]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hStride]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hR,Nat.mul_comm]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hStride,Nat.mul_comm]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hP]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hQ]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hOutput]
  · intro r hr
    apply run_index_outside
    simp [setupAssignments,destination]
    omega

theorem levelProgram_correct (k m h M psrc qsrc output stride W : ℕ) (hk : 32 ≤ k)
    (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hStride : 2*(2^h+1) ≤ stride) (hPBefore : psrc+M*(4*(2^h)) ≤ output)
    (hQBefore : qsrc+2*M*stride ≤ output) (hOutputBefore : output+M*(4*(2^h)) ≤ W)
    (s : MachineState) (hpc : s.pc = 0) (hM : s.indices 2480 = M) (hR : s.indices 2481 = 2^h)
    (hP : s.indices 2482 = psrc) (hQ : s.indices 2483 = qsrc) (hOutput : s.indices 2484 = output)
    (hW : s.indices 2485 = W) (hStrideIndex : s.indices 2486 = stride)
    (hPWords : ∀ i < M, ∀ c < 2*(2^h), readComplex s.memory (psrc+i*(4*(2^h))) c =
      (nodeRemainder p m points (h+1) i).coeff c)
    (hQWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex s.memory (qsrc+i*stride) c =
      (nodePolynomial m points h i).coeff c) :
    ∃ steps final, execute (levelProgram k) steps s = some final ∧ Halted (levelProgram k) final ∧
      final.pc = (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26 ∧
      steps ≤ M*(pairClock k (2^h)+13)+15 ∧ final.indices 2450 = M ∧
      final.indices 2454 = psrc+M*(4*(2^h)) ∧ final.indices 2455 = qsrc+2*M*stride ∧
      final.indices 2456 = output+M*(4*(2^h)) ∧
      (∀ i < 2*M, ∀ c < 2^h, readComplex final.memory (output+i*(2*(2^h))) c =
        (nodeRemainder p m points h i).coeff c) ∧
      (∀ x, (x < output ∨ output+M*(4*(2^h)) ≤ x) →
        (x < W ∨ NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (2^h) W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2480 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s k m h psrc qsrc output stride W p points hR hP hQ hOutput hW hStrideIndex
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at (levelProgram k) 2450 2451 2452 14 15
      ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26) M (pairClock k (2^h)+11)
      (by decide) (by decide) (guard_fetch k) (LevelInvariant s k m h psrc qsrc output stride W p points)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current k m h M psrc qsrc output stride W j hk p points hStride hPBefore hQBefore
          hOutputBefore hPWords hQWords hCurrent hj hc hl ho)
      M 0 (ready s) (by omega) (by rw [ready,run_pc,hpc];rfl)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value])
      (by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hM)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value]) hInit
  have hTrace : execute (levelProgram k) (14+t) s = some final := by
    rw [execute_add,setup_execute k s hpc,Option.bind_some,he]
  have hHalt : Halted (levelProgram k) final := by
    change (levelProgram k)[final.pc]? = some .halt
    rw [hpcFinal]
    exact halt_fetch k
  have hCost : pairClock k (2^h)+11+2 = pairClock k (2^h)+13 := by omega
  rw [hCost] at ht
  exact ⟨14+t,final,hTrace,hHalt,hpcFinal,by omega,hCounter,hInv.parentCursor,hInv.divisorCursor,hInv.outputCursor,
    hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩

theorem levelProgram_in_caller (before after : Program) (stop : Instruction)
    (k m h M psrc qsrc output stride W : ℕ) (hk : 32 ≤ k) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hStride : 2*(2^h+1) ≤ stride) (hPBefore : psrc+M*(4*(2^h)) ≤ output)
    (hQBefore : qsrc+2*M*stride ≤ output) (hOutputBefore : output+M*(4*(2^h)) ≤ W)
    (s : MachineState) (hpc : s.pc = before.length) (hM : s.indices 2480 = M) (hR : s.indices 2481 = 2^h)
    (hP : s.indices 2482 = psrc) (hQ : s.indices 2483 = qsrc) (hOutput : s.indices 2484 = output)
    (hW : s.indices 2485 = W) (hStrideIndex : s.indices 2486 = stride)
    (hPWords : ∀ i < M, ∀ c < 2*(2^h), readComplex s.memory (psrc+i*(4*(2^h))) c =
      (nodeRemainder p m points (h+1) i).coeff c)
    (hQWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex s.memory (qsrc+i*stride) c =
      (nodePolynomial m points h i).coeff c) :
    ∃ steps final, execute (embedProgram before (levelProgram k) after stop) steps s = some final ∧
      (embedProgram before (levelProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+26) ∧
      steps ≤ M*(pairClock k (2^h)+13)+15 ∧ final.indices 2450 = M ∧
      final.indices 2454 = psrc+M*(4*(2^h)) ∧ final.indices 2455 = qsrc+2*M*stride ∧
      final.indices 2456 = output+M*(4*(2^h)) ∧
      (∀ i < 2*M, ∀ c < 2^h, readComplex final.memory (output+i*(2*(2^h))) c =
        (nodeRemainder p m points h i).coeff c) ∧
      (∀ x, (x < output ∨ output+M*(4*(2^h)) ≤ x) →
        (x < W ∨ NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (2^h) W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2480 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hpFinal,ht,hCounter,hParent,hDivisor,hOutCursor,hRows,hm,hi,hr⟩ :=
    levelProgram_correct k m h M psrc qsrc output stride W hk p points hStride hPBefore hQBefore hOutputBefore
      initial rfl hM hR hP hQ hOutput hW hStrideIndex hPWords hQWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (levelProgram k) after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (levelProgram k) after stop result hh,
    by change before.length+result.pc = _;rw [hpFinal],ht,hCounter,hParent,hDivisor,hOutCursor,hRows,hm,hi,hr⟩

end NLAFFTClientPolynomialRemainderLevel
