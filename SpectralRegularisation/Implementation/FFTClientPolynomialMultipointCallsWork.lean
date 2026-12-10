module

/- Attributed source port of PolynomialMultipointCallsWork; original pinned source SHA256 6654b5a1b5e7da509416247c1e0ab40617a72a41216f507129a9b547b2cf25f5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

theorem tree_execution (k m source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ)
    (hBefore : source+2*m ≤ B) (s : MachineState) (hpc : s.pc = address k 1)
    (hM : s.indices 0 = m) (hSource : s.indices 15 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 2 ∧
      steps ≤ NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+1 ∧
      m ≤ 2^Nat.clog 2 m ∧ final.indices 2201 = 2^Nat.clog 2 m ∧ final.indices 2202 = Nat.clog 2 m ∧
      final.indices 2205 = 2^Nat.clog 2 m+1 ∧
      final.indices 2206 = levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ a ≤ Nat.clog 2 m, ∀ i < nodeCount (Nat.clog 2 m) a, ∀ c < coefficientCapacity a,
        readComplex final.memory
          (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c =
          (nodePolynomial m points a i).coeff c) ∧
      (∀ x, x < B ∨ levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m+1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2230 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,result,he,hh,hp,ht,hSize,hL,hK,hNodes,hCap,hRoot,hRows,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialProductTreeRootExecution.rootProgram_correct k m source B hk points hBefore
      {s with pc := 0} rfl hM hSource hB hWords
  exact ⟨t+1,callResult k 1 2 result,
    execute_call k 1 2 (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k) (by decide) rfl s result hpc t he hh,
    rfl,by omega,hSize,hL,hK,hCap,hRoot,hRows,hm,hi,hr⟩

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

theorem node_execution (k N Uq psrc qsrc W C output : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+2*N ≤ W) (hQBefore : qsrc+2*Uq ≤ W) (hOutputBefore : output+2*C ≤ W)
    (p g : Polynomial ℂ) (hg : g.Monic) (hp : p.degree < (N : WithBot ℕ)) (hq : g.degree < (Uq : WithBot ℕ))
    (hBound : g.degree ≤ (C : WithBot ℕ)) (s : MachineState) (hpc : s.pc = address k 3)
    (hN : s.indices 2300 = N) (hUq : s.indices 2301 = Uq) (hPBase : s.indices 2302 = psrc)
    (hQBase : s.indices 2303 = qsrc) (hW : s.indices 2304 = W) (hC : s.indices 2305 = C)
    (hOutput : s.indices 2306 = output)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex s.memory qsrc i = g.coeff i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 4 ∧
      steps ≤ NLAFFTClientPolynomialRemainderNodeCalls.divisionClock k N Uq g.natDegree+19*C+50 ∧
      (∀ i < C, readComplex final.memory output i = (p %ₘ g).coeff i) ∧
      (∀ x, (x < output ∨ output+2*C ≤ x) →
        (x < W ∨ NLAFFTClientPolynomialRemainderNodeCalls.workspaceEnd k N W g.natDegree ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ r, 2360 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,result,he,hh,hpFinal,ht,hCount,hDestination,hw,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialRemainderNode.nodeProgram_correct k N Uq psrc qsrc W C output hk hPBefore hQBefore hOutputBefore
      p g hg hp hq hBound {s with pc := 0} rfl hN hUq hPBase hQBase hW hC hOutput hPWords hQWords
  exact ⟨t+1,callResult k 3 4 result,
    execute_call k 3 4 (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k) (by decide) rfl s result hpc t he hh,
    rfl,by omega,hw,hm,hi,hr⟩

theorem level_execution (k m h M psrc qsrc output stride W : ℕ) (hk : 32 ≤ k)
    (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hStride : 2*(2^h+1) ≤ stride) (hPBefore : psrc+M*(4*(2^h)) ≤ output)
    (hQBefore : qsrc+2*M*stride ≤ output) (hOutputBefore : output+M*(4*(2^h)) ≤ W)
    (s : MachineState) (hpc : s.pc = address k 9) (hM : s.indices 2480 = M) (hR : s.indices 2481 = 2^h)
    (hP : s.indices 2482 = psrc) (hQ : s.indices 2483 = qsrc) (hOutput : s.indices 2484 = output)
    (hW : s.indices 2485 = W) (hStrideIndex : s.indices 2486 = stride)
    (hPWords : ∀ i < M, ∀ c < 2*(2^h), readComplex s.memory (psrc+i*(4*(2^h))) c =
      (NLAPolynomialRemainderTreeAlgebra.nodeRemainder p m points (h+1) i).coeff c)
    (hQWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex s.memory (qsrc+i*stride) c =
      (nodePolynomial m points h i).coeff c) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 10 ∧
      steps ≤ M*(NLAFFTClientPolynomialRemainderPairTree.pairClock k (2^h)+13)+16 ∧
      (∀ i < 2*M, ∀ c < 2^h, readComplex final.memory (output+i*(2*(2^h))) c =
        (NLAPolynomialRemainderTreeAlgebra.nodeRemainder p m points h i).coeff c) ∧
      (∀ x, (x < output ∨ output+M*(4*(2^h)) ≤ x) →
        (x < W ∨ NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (2^h) W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2480 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,result,he,hh,hpFinal,ht,hCounter,hSource,hDivisor,hDestination,hw,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialRemainderLevel.levelProgram_correct k m h M psrc qsrc output stride W hk p points
      hStride hPBefore hQBefore hOutputBefore {s with pc := 0} rfl hM hR hP hQ hOutput hW hStrideIndex hPWords hQWords
  exact ⟨t+1,callResult k 9 10 result,
    execute_call k 9 10 (NLAFFTClientPolynomialRemainderLevelProgram.levelProgram k) (by decide) rfl s result hpc t he hh,
    rfl,by omega,hw,hm,hi,hr⟩

end NLAFFTClientPolynomialMultipointCalls
