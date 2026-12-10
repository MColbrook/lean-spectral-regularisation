module

/- Attributed source port of ToomPolynomialDivisionMachineWork; original pinned source SHA256 c79bfd4fe859748111910a5ca3cb55c3f1d4051ce210cce610e416903df793bc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FastPolynomialDivisionMachineWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork

@[expose] public section

/-! Concrete ordinary-input division using the verified quotient-FFT product program. No multiplication-program or reciprocal certificate is an input. The clock remains the explicit quotient-FFT product clock. -/

noncomputable section

namespace NLAFFTClientPolynomialDivisionMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLAComplexPolynomialScale NLANewtonStepMachine NLATruncatedReciprocalMachine
  NLAFastPolynomialDivisionMachine

theorem divisionProgram_correct (k : ℕ) (hk : 32 ≤ k)
    (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hp : p.degree < (N : WithBot ℕ)) (hDegree : q.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hPBase : initial.indices 1040 = psrc) (hQBase : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = q.coeff i) :
    let g := scaledPolynomial q q.leadingCoeff
    let M := g.natDegree+1
    let L := N-g.natDegree
    let P := workCapacity M L
    let K := Nat.clog 2 (max M L)
    let C := B+2*Uq
    let wb := C+2*M+2*N
    ∃ steps final, execute (divisionProgram (NLAQuotientProductClientBackend.rootProgram k)) steps initial = some final ∧
      Halted (divisionProgram (NLAQuotientProductClientBackend.rootProgram k)) final ∧ final.pc = 783+4*(NLAQuotientProductClientBackend.rootProgram k).length ∧
      SavedInputs N Uq psrc qsrc B final ∧
      final.indices 1024 = P ∧ final.indices 1026 = wb ∧
      M ≤ Uq ∧ M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (p/q).coeff i) ∧
      (∀ i < N, readComplex final.memory (C+2*M) i = (p%q).coeff i) ∧
      (∀ addr, addr < B ∨ wb+10*P+(NLAQuotientProductClientBackend.scratchWords k) P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1065 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*(NLAQuotientProductClientBackend.rootClock k) P+48*P+102)+2*(NLAQuotientProductClientBackend.rootClock k) P+113*P+52*N+11*L+23*M+49*Uq+3*K+446 := by
  exact NLAFastPolynomialDivisionMachine.divisionProgram_correct (NLAQuotientProductClientBackend.rootProgram k)
    (NLAQuotientProductClientBackend.scratchWords k) (NLAQuotientProductClientBackend.rootClock k)
    (NLAQuotientProductClientBackend.productBackend k hk) N Uq psrc qsrc B hPBefore hQBefore
    p q hq hp hDegree initial hpc hN hUq hPBase hQBase hB hPWords hQWords

theorem divisionProgram_in_caller (before after : Program) (stop : Instruction)
    (k : ℕ) (hk : 32 ≤ k)
    (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hp : p.degree < (N : WithBot ℕ)) (hDegree : q.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hPBase : initial.indices 1040 = psrc) (hQBase : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = q.coeff i) :
    let g := scaledPolynomial q q.leadingCoeff
    let M := g.natDegree+1
    let L := N-g.natDegree
    let P := workCapacity M L
    let K := Nat.clog 2 (max M L)
    let C := B+2*Uq
    let wb := C+2*M+2*N
    ∃ steps final, execute (embedProgram before (divisionProgram (NLAQuotientProductClientBackend.rootProgram k)) after stop) steps initial = some final ∧
      (embedProgram before (divisionProgram (NLAQuotientProductClientBackend.rootProgram k)) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(783+4*(NLAQuotientProductClientBackend.rootProgram k).length) ∧ SavedInputs N Uq psrc qsrc B final ∧
      final.indices 1024 = P ∧ final.indices 1026 = wb ∧
      M ≤ Uq ∧ M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (p/q).coeff i) ∧
      (∀ i < N, readComplex final.memory (C+2*M) i = (p%q).coeff i) ∧
      (∀ addr, addr < B ∨ wb+10*P+(NLAQuotientProductClientBackend.scratchWords k) P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1065 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*(NLAQuotientProductClientBackend.rootClock k) P+48*P+102)+2*(NLAQuotientProductClientBackend.rootClock k) P+113*P+52*N+11*L+23*M+49*Uq+3*K+446 := by
  exact NLAFastPolynomialDivisionMachine.divisionProgram_in_caller before after stop (NLAQuotientProductClientBackend.rootProgram k)
    (NLAQuotientProductClientBackend.scratchWords k) (NLAQuotientProductClientBackend.rootClock k)
    (NLAQuotientProductClientBackend.productBackend k hk) N Uq psrc qsrc B hPBefore hQBefore
    p q hq hp hDegree initial hpc hN hUq hPBase hQBase hB hPWords hQWords

end NLAFFTClientPolynomialDivisionMachine

end
