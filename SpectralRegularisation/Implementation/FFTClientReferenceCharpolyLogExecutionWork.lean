module

/- Actual charpoly execution with retained logarithmic degree bound.
Attributed port of the existing guarded ReferenceCauchyPencilCharpolyUniformWork,
source SHA256 63d04ee2602d33a77039b228059e5d6c6f71ed090901abd3a78b6b508f768d36.
The actual program uses quotient-FFT polynomial clients; original dimensions,
source spans, norm-two input and every Output/CallerOutput field are preserved.
This is no Main statement. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilCharpolyExecutionWork
public import SpectralRegularisation.Implementation.FFTClientReferencePencilLogWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilCharpolyLog
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem charpolyProgram_with_rate (radix n k lambda K L R B : ℕ) (hRadix : 32 ≤ radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤ B) (hKs : K+2*k*k≤ B)
    (hLs : L+2*k*n≤ B) (hRs : R+2*n*k≤ B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,NLAFFTClientReferenceCauchyPencilInterpolationRoot.Output radix n k lambda K L R B ticks s final ∧
      (∀i,i < samples n → readComplex final.memory B i=
        (representedMatrix n k lambda K L R s.memory).charpoly.coeff i) ∧
      (ticks:ℝ)≤ (NLAFFTClientReferencePencilLog.interpolationBound n k:ℝ) := by
  obtain ⟨ticks,final,h,hCoeffs⟩:=NLAFFTClientReferenceCauchyPencilCharpolyExecution.charpolyProgram_correct
    radix n k lambda K L R B
      hRadix
      s hp hn hk hlambda hK hL hR hB hLambda hKs hLs hRs hNorm
  refine ⟨ticks,final,h,hCoeffs,?_⟩
  have ht : (ticks:ℝ)≤
      (NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k:ℝ) := by
    exact_mod_cast h.clock
  exact ht.trans (by exact_mod_cast NLAFFTClientReferencePencilLog.interpolation_clock_bound radix n k)

theorem charpolyProgram_in_caller_with_rate (before after : Program) (stop : Instruction) (radix n k lambda K L R B : ℕ) (hRadix : 32 ≤ radix)
    (s : MachineState) (hp : s.pc=before.length)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤ B) (hKs : K+2*k*k≤ B)
    (hLs : L+2*k*n≤ B) (hRs : R+2*n*k≤ B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,NLAFFTClientReferenceCauchyPencilInterpolationCaller.CallerOutput before after stop radix n k lambda K L R B ticks s final ∧
      (∀i,i < samples n → readComplex final.memory B i=
        (representedMatrix n k lambda K L R s.memory).charpoly.coeff i) ∧
      (ticks:ℝ)≤ (NLAFFTClientReferencePencilLog.interpolationBound n k:ℝ) := by
  obtain ⟨ticks,final,h,hCoeffs⟩:=NLAFFTClientReferenceCauchyPencilCharpolyExecution.charpolyProgram_in_caller
    before after stop radix n k lambda K L R B
      hRadix
      s hp hn hk hlambda hK hL hR hB hLambda hKs hLs hRs hNorm
  refine ⟨ticks,final,h,hCoeffs,?_⟩
  have ht : (ticks:ℝ)≤
      (NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k:ℝ) := by
    exact_mod_cast h.clock
  exact ht.trans (by exact_mod_cast NLAFFTClientReferencePencilLog.interpolation_clock_bound radix n k)

end NLAFFTClientReferenceCauchyPencilCharpolyLog
