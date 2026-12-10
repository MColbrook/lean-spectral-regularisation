module

/- Attributed source port of PolynomialMatrixCoefficientInterpolationWork; original pinned source SHA256 856520705a9413f90e291d3162a969cf04e04f0f29760c92f7295b0aafe6280f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientLayoutWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientInterpolation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialMatrixCoefficientProgram NLAFFTClientPolynomialMatrixCoefficientData
open NLAFFTClientPolynomialMatrixCoefficientControl NLAFFTClientPolynomialMatrixCoefficientLayout
variable {q R : ℕ}

theorem interpolation_phase (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (k N a b B : ℕ) (hK : 32 ≤ K) (p : ℕ → Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address K scheme 7) (hc : Cached k N a b B s)
    (hd : ∀ entry<k*k, (p entry).degree<(samples N:WithBot ℕ))
    (hv : NLAFFTClientPolynomialArrayInterpolationReconstruct.Values s.memory (productBase B k N)
      (k*k) (samples N) p) :
    ∃ ticks t, execute (coefficientProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 9 ∧
      ticks ≤ (k*k)*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45)+25 ∧
      Cached k N a b B t ∧
      NLAFFTClientPolynomialArrayInterpolationReconstruct.Coefficients t.memory (coefficientBase B k N) (k*k) (samples N) p ∧
      (∀ z, z<coefficientBase B k N → t.memory z=s.memory z) ∧
      (∀ z, (z<coefficientBase B k N ∨
          NLAFFTClientPolynomialArrayInterpolationData.valuesEnd (coefficientBase B k N) (k*k) (samples N) ≤ z) →
        (z<NLAFFTClientPolynomialArrayInterpolationData.temporaryValues (coefficientBase B k N) (k*k) (samples N) ∨
          NLAFFTClientPolynomialArrayInterpolationData.endAddress K (coefficientBase B k N) (k*k) (samples N) ≤ z) →
        t.memory z=s.memory z) ∧
      (∀ i, 10000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hSetup,hpcReady,hcReady,hReadyEq,hReadyMem,hReadyReals,hReadyHigh⟩ :=
    assignments_execute K scheme 7 8 interpolationAssignments (by decide) rfl (by decide)
      k N a b B s hpc hc
  have hReadyRegs : ready.indices 0=k*k ∧ ready.indices 1=samples N ∧
      ready.indices 15=productBase B k N ∧ ready.indices 16=coefficientBase B k N := by
    rw [hReadyEq]
    exact interpolation_ready k N a b B s hc
  obtain ⟨hE,hN,hSource,hOutput⟩ := hReadyRegs
  have hBefore : NLAFFTClientPolynomialArrayInterpolationData.valuesEnd (productBase B k N) (k*k) (samples N) ≤
      coefficientBase B k N := by
    dsimp only [NLAFFTClientPolynomialArrayInterpolationData.valuesEnd,coefficientBase,tableWords]
    nlinarith
  obtain ⟨ti,final,he,hh,ht,hCompleted,hPrefix,hMem,hIdx,hReals⟩ :=
    NLAFFTClientPolynomialArrayInterpolationLoop.arrayProgram_correct K (k*k) (samples N)
      (productBase B k N) (coefficientBase B k N) hK {ready with pc:=0} hBefore rfl hE hN hSource hOutput
  have hFinalCoeffs := NLAFFTClientPolynomialArrayInterpolationReconstruct.completed_reconstruct final.memory ready.memory
    (productBase B k N) (coefficientBase B k N) (k*k) (samples N) p hd
    (by simpa only [hReadyMem] using hv) hCompleted
  have hCall := execute_call K scheme 8 9 (NLAFFTClientPolynomialArrayInterpolationProgram.arrayProgram K)
    (by decide) rfl ready final hpcReady ti he hh
  have hExec : execute (coefficientProgram K scheme) (interpolationAssignments.length+1+(ti+1)) s=
      some (callResult K scheme 8 9 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  have hHigh (i : ℕ) (hi : 10000 ≤ i) : (callResult K scheme 8 9 final).indices i=s.indices i :=
    (hIdx i (by omega)).trans (hReadyHigh i hi)
  refine ⟨interpolationAssignments.length+1+(ti+1),callResult K scheme 8 9 final,hExec,rfl,?_,
    cached_transfer k N a b B s _ hc hHigh,hFinalCoeffs,?_,?_,hHigh,?_⟩
  · simp only [interpolationAssignments,List.length_cons,List.length_nil]
    omega
  · intro z hz
    exact (hPrefix z hz).trans (congrFun hReadyMem z)
  · intro z hzo hzt
    exact (hMem z hzo hzt).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialMatrixCoefficientInterpolation
