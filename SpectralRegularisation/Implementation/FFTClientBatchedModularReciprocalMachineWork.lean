module

/- Attributed source port of BatchedModularReciprocalMachineWork; original pinned source SHA256 b1a96d964147881233f16d810eb7d77b0e41ffb55859c9c949955ed16957fd25. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.TruncatedReciprocalMachineWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork

@[expose] public section

/-! Concrete reciprocal leaf for the upcoming general-monic-modulus frontend.
The old scalar reciprocal/Newton/Toom execution proofs are reused with zero
repeated proof credit. The backend below is a proved concrete value, never
a runtime cost or execution input. This leaf alone does not construct Q.reverse
or a whole weighted modular sum. -/
noncomputable section
namespace NLAFFTClientBatchedModularReciprocalMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def capacity (M N : ℕ) : ℕ := NLATruncatedReciprocalMachine.workCapacity M N

def program (K : ℕ) : Program :=
  NLATruncatedReciprocalMachine.reciprocalProgram (NLAQuotientProductClientBackend.rootProgram K)

def clock (K M N : ℕ) : ℕ :=
  Nat.clog 2 (max M N)*
    (2*NLAQuotientProductClientBackend.rootClock K (capacity M N)+48*capacity M N+102)+
      38*capacity M N+3*Nat.clog 2 (max M N)+125

theorem program_correct (K : ℕ) (hK : 32 ≤ K) (M N source arena : ℕ)
    (f : Polynomial ℂ) (hDegree : f.degree < M) (hConstant : f.coeff 0≠0)
    (hSeparate : source+2*M ≤ arena) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 1041=M) (hN : s.indices 1042=N)
    (hSource : s.indices 1040=source) (hArena : s.indices 1026=arena)
    (hWords : ∀ i < M,readComplex s.memory source i=f.coeff i) :
    ∃ ticks t,execute (program K) ticks s=some t ∧ Halted (program K) t ∧
      ticks ≤ clock K M N ∧ t.indices 1024=capacity M N ∧ t.indices 1026=arena ∧
      (∀ i < N,readComplex t.memory (arena+2*capacity M N) i=
        (NLANewtonDivisionAlgebra.inverseAt f N).coeff i) ∧
      (∀ z,z < arena ∨ arena+10*capacity M N+
        NLAQuotientProductClientBackend.scratchWords K (capacity M N) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,1043 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,et,ht,_pc,_depth,hP,_count,hA,_hM,_hN,_positive,_upper,
    _source,_inverse,values,memory,indices,reals,cost⟩ :=
    NLATruncatedReciprocalMachine.reciprocalProgram_correct
      (NLAQuotientProductClientBackend.rootProgram K) (NLAQuotientProductClientBackend.scratchWords K)
      (NLAQuotientProductClientBackend.rootClock K) (NLAQuotientProductClientBackend.productBackend K hK)
      M N source arena (Or.inl hSeparate) f hDegree hConstant s hpc hM hN hSource hArena hWords
  exact ⟨ticks,t,et,ht,cost,hP,hA,values,memory,
    (fun i hi=>indices i (by omega)),reals⟩

theorem program_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (hK : 32 ≤ K) (M N source arena : ℕ)
    (f : Polynomial ℂ) (hDegree : f.degree < M) (hConstant : f.coeff 0≠0)
    (hSeparate : source+2*M ≤ arena) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 1041=M) (hN : s.indices 1042=N)
    (hSource : s.indices 1040=source) (hArena : s.indices 1026=arena)
    (hWords : ∀ i < M,readComplex s.memory source i=f.coeff i) :
    ∃ ticks t,execute (embedProgram before (program K) after stop) ticks s=some t ∧
      (embedProgram before (program K) after stop)[t.pc]?=some stop ∧
      ticks ≤ clock K M N ∧ t.indices 1024=capacity M N ∧ t.indices 1026=arena ∧
      (∀ i < N,readComplex t.memory (arena+2*capacity M N) i=
        (NLANewtonDivisionAlgebra.inverseAt f N).coeff i) ∧
      (∀ z,z < arena ∨ arena+10*capacity M N+
        NLAQuotientProductClientBackend.scratchWords K (capacity M N) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,1043 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,et,ht,_pc,_depth,hP,_count,hA,_hM,_hN,_positive,_upper,
    _source,_inverse,values,memory,indices,reals,cost⟩ :=
    NLATruncatedReciprocalMachine.reciprocalProgram_in_caller before after stop
      (NLAQuotientProductClientBackend.rootProgram K) (NLAQuotientProductClientBackend.scratchWords K)
      (NLAQuotientProductClientBackend.rootClock K) (NLAQuotientProductClientBackend.productBackend K hK)
      M N source arena (Or.inl hSeparate) f hDegree hConstant s hpc hM hN hSource hArena hWords
  exact ⟨ticks,t,et,ht,cost,hP,hA,values,memory,
    (fun i hi=>indices i (by omega)),reals⟩

end NLAFFTClientBatchedModularReciprocalMachine
