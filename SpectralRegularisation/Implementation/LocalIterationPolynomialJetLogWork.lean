module

public import SpectralRegularisation.Implementation.LocalIterationPolynomialJetExecutionWork
public import SpectralRegularisation.Implementation.FFTClientScalarRuntimeLogBoundsWork

@[expose] public section

/-! Literal logarithmic rate for the actual fixed32 polynomial jet code.
The multipoint logarithmic bounds are attributed to
FFTClientScalarRuntimeLogBoundsWork; no degree-epsilon absorption is used. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationPolynomialJetLog
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationPolynomialJetProgram NLALocalIterationPolynomialJetExecution
  NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds

def rateConstant : ℕ := 2*multipointConstant+13

theorem size_le_weight (N m : ℕ) : N+m+4 ≤ (N+m+4)*(logSize (N+m+4))^5 := by
  have h : 1 ≤ (logSize (N+m+4))^5 :=
    Nat.one_le_pow 5 _ ((by decide : 1 ≤ 8).trans (logSize_ge _))
  nlinarith only [h]

theorem clock_bound (N m : ℕ) :
    clock N m ≤ rateConstant*(N+m+4)*(logSize (N+m+4))^5 := by
  have hFirst:=multipoint_bound 32 N m
  have hSecondRaw:=multipoint_bound 32 (N-1) m
  have hMono:=polylog_mono (N-1+m+4) (N+m+4) 5 (by omega)
  have hSecondScaled : NLAFFTClientPolynomialMultipointExecution.multipointClock 32 (N-1) m ≤
      multipointConstant*((N-1+m+4)*(logSize (N-1+m+4))^5) := by
    simpa only [Nat.mul_assoc] using hSecondRaw
  have hSecond : NLAFFTClientPolynomialMultipointExecution.multipointClock 32 (N-1) m ≤
      multipointConstant*((N+m+4)*(logSize (N+m+4))^5) :=
    hSecondScaled.trans (Nat.mul_le_mul_left _ hMono)
  have hLinear : 13*(N-1)+52 ≤ 13*(N+m+4) := by omega
  have hSize:=size_le_weight N m
  unfold clock rateConstant
  nlinarith only [hFirst,hSecond,hLinear,hSize]

theorem jetProgram_with_logarithmic_clock (N m psrc qsrc B : ℕ)
    (p : Polynomial ℂ) (queries : ℕ → ℂ) (hDegree : p.degree < (N:WithBot ℕ))
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*m ≤ B)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=N) (hM : initial.indices 1=m)
    (hP : initial.indices 15=psrc) (hQ : initial.indices 16=qsrc)
    (hB : initial.indices 17=B)
    (hPWords : ∀ i<N,readComplex initial.memory psrc i=p.coeff i)
    (hQWords : ∀ j<m,readComplex initial.memory qsrc j=queries j) :
    ∃ ticks final,execute jetProgram ticks initial=some final ∧ Halted jetProgram final ∧
      final.pc=size ∧ ticks ≤ rateConstant*(N+m+4)*(logSize (N+m+4))^5 ∧
      Result N m B p queries initial final := by
  obtain ⟨ticks,final,he,hh,hpf,ht,hResult⟩:=jetProgram_correct N m psrc qsrc B p queries
    hDegree hPBefore hQBefore initial hpc hN hM hP hQ hB hPWords hQWords
  exact ⟨ticks,final,he,hh,hpf,ht.trans (clock_bound N m),hResult⟩

end NLALocalIterationPolynomialJetLog
end
