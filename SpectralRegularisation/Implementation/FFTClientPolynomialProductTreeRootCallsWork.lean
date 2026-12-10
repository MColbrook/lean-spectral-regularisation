module

/- Attributed source port of PolynomialProductTreeRootCallsWork; original pinned source SHA256 9f2143a6dd8ec625bf1be80914384e270afa2f80effd0ccaa2b86b4559058fd5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeRootProgram

theorem capacity_execution (k m : ℕ) (s : MachineState)
    (hpc : s.pc = address k 1) (hTarget : s.indices 1004 = m) :
    ∃ final, execute (rootProgram k) (3*Nat.clog 2 m+6) s = some final ∧ final.pc = address k 2 ∧
      final.indices 64 = 2^Nat.clog 2 m ∧ final.indices 65 = Nat.clog 2 m ∧
      m ≤ final.indices 64 ∧ final.indices 64 < 2*max 1 m ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, r ∉ [64,65,66,67] → final.indices r = s.indices r) := by
  obtain ⟨result,he,hh,hp,h64,h65,hm,hSize,hMemory,hRegisters,hIndices,hCost⟩ :=
    NLAToomRadixCapacity.capacityProgram_correct 2 m (by decide) {s with pc := 0} rfl hTarget
  have h64' : result.indices 64 = 2^Nat.clog 2 m := by
    simpa only [NLAFixedArityToom.paddedCount,NLAFixedArityToom.paddingLevel] using h64
  exact ⟨callResult k 1 2 result,
    execute_call k 1 2 (NLAToomRadixCapacity.capacityProgram 2) (by decide) rfl s result hpc
      (3*Nat.clog 2 m+5) he hh,rfl,h64',h65,hm,hSize,hMemory,hRegisters,hIndices⟩

theorem leaf_execution (k m L source output stride : ℕ) (points : ℕ → ℂ)
    (hStride : 4 ≤ stride) (hBefore : source+2*m ≤ output) (s : MachineState)
    (hpc : s.pc = address k 3) (hM : s.indices 2048 = m) (hL : s.indices 2049 = L)
    (hSource : s.indices 2050 = source) (hOutput : s.indices 2051 = output) (hStrideIndex : s.indices 2055 = stride)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 4 ∧ steps ≤ 27*L+9 ∧
      (∀ i < L, ∀ c < 2, readComplex final.memory (output+i*stride) c =
        (NLAPolynomialProductTreeLeaf.leafPolynomial (decide (i < m)) (points i)).coeff c) ∧
      (∀ x, x < output ∨ output+L*stride ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2060 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,result,he,hh,hp,ht,hCounter,hPoint,hDestination,hw,hm,hi,hr⟩ :=
    NLAPolynomialProductTreeLeafLoop.leafArrayProgram_correct m L source output stride points hStride hBefore
      {s with pc := 0} rfl hM hL hSource hOutput hStrideIndex hWords
  exact ⟨t+1,callResult k 3 4 result,
    execute_call k 3 4 NLAPolynomialProductTreeLeafArray.leafArrayProgram (by decide) rfl
      s result hpc t he hh,rfl,by omega,hw,hm,hi,hr⟩

theorem quotient_execution (k M : ℕ) (s : MachineState)
    (hpc : s.pc = address k 7) (hCount : s.indices 64 = 2*M) :
    ∃ final, execute (rootProgram k) (3*M+6) s = some final ∧ final.pc = address k 8 ∧
      final.indices 66 = M ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, r ≠ 66 → r ≠ 67 → r ≠ 68 → r ≠ 69 → final.indices r = s.indices r) := by
  obtain ⟨result,he,hh,hp,hM,hR,hm,hr,hi⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_correct 2 M 0 (by decide) (by decide) {s with pc := 0} rfl
      (by simpa only [Nat.add_zero] using hCount)
  exact ⟨callResult k 7 8 result,
    execute_call k 7 8 (NLAFixedNaturalQuotient.quotientProgram 2) (by decide) rfl
      s result hpc (3*M+5) he hh,rfl,hM,hm,hr,hi⟩

theorem parent_execution (k P M source output strideIn strideOut : ℕ) (hk : 32 ≤ k) (hP : 0 < P)
    (children : ℕ → Polynomial ℂ) (hDegree : ∀ i < 2*M, (children i).degree < (P : WithBot ℕ))
    (hInStride : 2*P ≤ strideIn) (hOutStride : (67*k+4)*P ≤ strideOut)
    (hBefore : source+2*M*strideIn ≤ output) (s : MachineState) (hpc : s.pc = address k 9)
    (hM : s.indices 2080 = M) (hCapacity : s.indices 2081 = P)
    (hSource : s.indices 2082 = source) (hOutput : s.indices 2083 = output)
    (hIn : s.indices 2084 = strideIn) (hOut : s.indices 2085 = strideOut)
    (hWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (source+i*strideIn) c = (children i).coeff c) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 10 ∧
      steps ≤ M*(NLAQuotientProductClientBackend.rootClock k P+12)+12 ∧
      final.indices 2086 = M ∧
      (∀ i < M, ∀ c < 2*P-1, readComplex final.memory (output+i*strideOut) c =
        (children (2*i)*children (2*i+1)).coeff c) ∧
      (∀ x, x < output ∨ output+M*strideOut ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2100 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,result,he,hh,hp,ht,hCounter,hSourceFinal,hOutputFinal,hw,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialProductTreeLevelProgram.levelProgram_correct k P M source output strideIn strideOut hk hP
      children hDegree hInStride hOutStride hBefore {s with pc := 0} rfl hM hCapacity hSource hOutput hIn hOut hWords
  exact ⟨t+1,callResult k 9 10 result,
    execute_call k 9 10 (NLAFFTClientPolynomialProductTreeLevel.levelProgram k) (by decide) rfl s result hpc t he hh,
    rfl,by omega,hCounter,hw,hm,hi,hr⟩

end NLAFFTClientPolynomialProductTreeRootCalls
