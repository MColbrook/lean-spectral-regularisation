module

/- Attributed higher-client port of ReferenceCauchyPencilCharpolyExecutionWork; original
guarded source SHA256 4f7b70bd3f728186b4fd3fce5497783d8a5b3f7e238595f5d2bc56c6db1b15b3.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilCharpolyValuesWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationCallerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilCharpolyExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilCharpolyValues
open NLAFFTClientReferenceCauchyPencilInterpolationCoefficients (resultPolynomial)
theorem charpolyProgram_correct (radix n k lambda K L R B : ℕ) (hRadix : 32≤ radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤ B) (hKs : K+2*k*k≤ B)
    (hLs : L+2*k*n≤ B) (hRs : R+2*n*k≤ B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,NLAFFTClientReferenceCauchyPencilInterpolationRoot.Output radix n k lambda K L R B ticks s final ∧
      ∀i,i < samples n → readComplex final.memory B i=
        (representedMatrix n k lambda K L R s.memory).charpoly.coeff i := by
  obtain ⟨ticks,final,h⟩:=NLAFFTClientReferenceCauchyPencilInterpolationRoot.interpolationProgram_correct
    radix n k lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB hLambda hKs hLs hRs hNorm
  refine ⟨ticks,final,h,?_⟩
  intro i hi
  rw [h.coefficients i hi]
  exact congrArg (fun p : Polynomial ℂ=>p.coeff i)
    (interpolant_eq_charpoly n k lambda K L R s.memory hNorm)

theorem charpolyProgram_in_caller (before after : Program) (stop : Instruction) (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=before.length)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,NLAFFTClientReferenceCauchyPencilInterpolationCaller.CallerOutput before after stop radix n k lambda K L R B ticks s final ∧
      ∀i,i < samples n → readComplex final.memory B i=
        (representedMatrix n k lambda K L R s.memory).charpoly.coeff i := by
  obtain ⟨ticks,final,h⟩:=NLAFFTClientReferenceCauchyPencilInterpolationCaller.interpolationProgram_in_caller
    before after stop radix n k lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB hLambda hKs hLs hRs hNorm
  refine ⟨ticks,final,h,?_⟩
  intro i hi
  rw [h.coefficients i hi]
  exact congrArg (fun p : Polynomial ℂ=>p.coeff i)
    (interpolant_eq_charpoly n k lambda K L R s.memory hNorm)

end NLAFFTClientReferenceCauchyPencilCharpolyExecution
