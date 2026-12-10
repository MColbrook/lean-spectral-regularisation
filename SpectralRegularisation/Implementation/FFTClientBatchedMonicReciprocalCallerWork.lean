module

/- Attributed source port of BatchedMonicReciprocalCallerWork; original pinned source SHA256 8b04e9eb60cdfa6ed4a584ae63fcde2556e03a5778d9f47a49b2ba6b115c65e3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedMonicReciprocalCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientBatchedMonicReciprocalData NLAFFTClientBatchedMonicReciprocalExecution

theorem monicProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (hK : 32 ≤ K) (n source arena : ℕ) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=n) (s : MachineState) (hpc : s.pc=before.length)
    (hn : s.indices 0=n) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hSeparate : source+2*(n+1) ≤ arena)
    (hWords : ∀ i<n+1,readComplex s.memory source i=Q.coeff i) :
    ∃ ticks t,execute (embedProgram before (monicProgram K) after stop) ticks s=some t ∧
      (embedProgram before (monicProgram K) after stop)[t.pc]?=some stop ∧
      ticks ≤ monicClock K n ∧ t.indices 17=arena ∧ t.indices 1026=workBase n arena ∧
      arena+2*(n-1) ≤ t.indices 1026 ∧
      (∀ i<n-1,readComplex t.memory (t.indices 17) i=
        (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) ∧
      (∀ z,z<arena ∨ endAddress K n arena ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,u,eu,hu,cu,p17,p1026,sep,values,memory,indices,reals⟩:=
    monicProgram_correct K hK n source arena Q hQ hDegree initial rfl hn hSource hArena hSeparate hWords
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,p17,p1026,sep,values,memory,indices,reals⟩
  · simpa only [hStart] using embedProgram_execute before (monicProgram K) after stop ticks initial u eu
  · exact embedProgram_halt_target before (monicProgram K) after stop u hu

end NLAFFTClientBatchedMonicReciprocalCaller
