module

/- Attributed source port of BatchedGeneralQRemainderCallerWork; original pinned source SHA256 f5aef438554e7ddd10cd6ba5f601d6bcfdc38a115d71fe93d6c8038d726d2529. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderCaller
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup
open NLAFFTClientBatchedGeneralQRemainderData NLAFFTClientBatchedGeneralQRemainderProductSource
open NLAFFTClientBatchedGeneralQRemainderExecution NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

theorem remainderProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (Q : Polynomial ℂ) (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (s : MachineState) (hp : s.pc=before.length) (hi : Inputs L s)
    (hQS : L.qsource+2*(L.n+1) ≤ L.base) (hUS : L.usource+2*(L.width*L.n) ≤ L.base)
    (hVS : L.vsource+2*(L.width*L.n) ≤ L.base) (hWS : L.wsource+2*(L.rhs*L.n) ≤ L.base)
    (hWords : ∀ k<L.n+1,NLAPolynomialDegree.readComplex s.memory L.qsource k=Q.coeff k) :
    ∃ ticks t,execute (embedProgram before (remainderProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (remainderProgram K scheme) after stop)[t.pc]?=some stop ∧
      ticks ≤ remainderClock K q R L ∧ t.indices 0=L.rhs ∧ t.indices 2=count L ∧
      t.indices 15=outputBase L ∧ t.indices 16=outputBase L+2*(L.rhs*count L) ∧
      (∀ row : Fin L.rhs,rowPolynomial t.memory (outputBase L) (count L) row.val=
        remainderPolynomial L Q s.memory row) ∧
      (∀ z,z<L.base → t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial:=
    ⟨hi.n_eq,hi.width_eq,hi.rhs_eq,hi.q_eq,hi.u_eq,hi.v_eq,hi.w_eq,hi.base_eq⟩
  obtain ⟨ticks,u,eu,hu,cu,u0,u2,u15,u16,uu,mu,iu,ru⟩:=remainderProgram_correct K scheme hK hq
    L Q hQ hDegree initial rfl hi0 hQS hUS hVS hWS hWords
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,u0,u2,u15,u16,uu,mu,iu,ru⟩
  · simpa only [hStart] using embedProgram_execute before (remainderProgram K scheme) after stop ticks initial u eu
  · exact embedProgram_halt_target before (remainderProgram K scheme) after stop u hu

end NLAFFTClientBatchedGeneralQRemainderCaller
