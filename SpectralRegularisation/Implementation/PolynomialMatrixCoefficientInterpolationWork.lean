module

public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientControlWork
public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientLayoutWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixCoefficientInterpolation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialMatrixCoefficientProgram NLAPolynomialMatrixCoefficientData
open NLAPolynomialMatrixCoefficientControl NLAPolynomialMatrixCoefficientLayout
variable {q R : ℕ}

theorem interpolation_phase (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (k N a b B : ℕ) (hK : 2 ≤ K) (p : ℕ → Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address K scheme 7) (hc : Cached k N a b B s)
    (hd : ∀ entry<k*k, (p entry).degree<(samples N:WithBot ℕ))
    (hv : NLAPolynomialArrayInterpolationReconstruct.Values s.memory (productBase B k N)
      (k*k) (samples N) p) :
    ∃ ticks t, execute (coefficientProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 9 ∧
      ticks ≤ (k*k)*(NLAPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45)+25 ∧
      Cached k N a b B t ∧
      NLAPolynomialArrayInterpolationReconstruct.Coefficients t.memory (coefficientBase B k N) (k*k) (samples N) p ∧
      (∀ z, z<coefficientBase B k N → t.memory z=s.memory z) ∧
      (∀ z, (z<coefficientBase B k N ∨
          NLAPolynomialArrayInterpolationData.valuesEnd (coefficientBase B k N) (k*k) (samples N) ≤ z) →
        (z<NLAPolynomialArrayInterpolationData.temporaryValues (coefficientBase B k N) (k*k) (samples N) ∨
          NLAPolynomialArrayInterpolationData.endAddress K (coefficientBase B k N) (k*k) (samples N) ≤ z) →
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
  have hBefore : NLAPolynomialArrayInterpolationData.valuesEnd (productBase B k N) (k*k) (samples N) ≤
      coefficientBase B k N := by
    dsimp only [NLAPolynomialArrayInterpolationData.valuesEnd,coefficientBase,tableWords]
    nlinarith
  obtain ⟨ti,final,he,hh,ht,hCompleted,hPrefix,hMem,hIdx,hReals⟩ :=
    NLAPolynomialArrayInterpolationLoop.arrayProgram_correct K (k*k) (samples N)
      (productBase B k N) (coefficientBase B k N) hK {ready with pc:=0} hBefore rfl hE hN hSource hOutput
  have hFinalCoeffs := NLAPolynomialArrayInterpolationReconstruct.completed_reconstruct final.memory ready.memory
    (productBase B k N) (coefficientBase B k N) (k*k) (samples N) p hd
    (by simpa only [hReadyMem] using hv) hCompleted
  have hCall := execute_call K scheme 8 9 (NLAPolynomialArrayInterpolationProgram.arrayProgram K)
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

end NLAPolynomialMatrixCoefficientInterpolation
