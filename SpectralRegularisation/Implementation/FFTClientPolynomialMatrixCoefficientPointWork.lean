module

/- Attributed source port of PolynomialMatrixCoefficientPointWork; original pinned source SHA256 2aecff185dc0d0b3866c8fe4e46b145ca00e5e0adb262f01b51ee4b024b30aa4. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientLayoutWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientPoint
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialMatrixCoefficientProgram NLAFFTClientPolynomialMatrixCoefficientData
open NLAFFTClientPolynomialMatrixCoefficientControl NLAFFTClientPolynomialMatrixCoefficientLayout
open NLAFFTClientPolynomialMatrixCoefficientAlgebra
variable {q R : ℕ}

theorem point_phase (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (k N a b B : ℕ) (A C : ℕ → ℕ → Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address K scheme 5) (hc : Cached k N a b B s)
    (hA : NLAFFTClientPolynomialArrayEvaluationData.Values s.memory (leftBase B k N) (k*k) (samples N) (flatPolynomial A k))
    (hC : NLAFFTClientPolynomialArrayEvaluationData.Values s.memory (rightBase B k N) (k*k) (samples N) (flatPolynomial C k)) :
    ∃ ticks t, execute (coefficientProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 7 ∧
      ticks ≤ samples N*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+28 ∧
      Cached k N a b B t ∧
      NLAFFTClientPolynomialArrayInterpolationReconstruct.Values t.memory (productBase B k N) (k*k) (samples N)
        (flatPolynomial (productPolynomial A C k) k) ∧
      (∀ z, z<productBase B k N → t.memory z=s.memory z) ∧
      (∀ z, (z<productBase B k N ∨ NLAPolynomialMatrixPointLayout.valuesEnd (productBase B k N) k (samples N) ≤ z) →
        (z<NLAPolynomialMatrixPointLayout.temporaryA (productBase B k N) k (samples N) ∨
          NLAPolynomialMatrixPointLayout.endAddress q R (productBase B k N) k (samples N) ≤ z) →
        t.memory z=s.memory z) ∧
      (∀ i, 10000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hSetup,hpcReady,hcReady,hReadyEq,hReadyMem,hReadyReals,hReadyHigh⟩ :=
    assignments_execute K scheme 5 6 pointAssignments (by decide) rfl (by decide)
      k N a b B s hpc hc
  have hReadyRegs : ready.indices 0=k ∧ ready.indices 1=samples N ∧
      ready.indices 15=leftBase B k N ∧ ready.indices 16=rightBase B k N ∧
      ready.indices 17=productBase B k N := by
    rw [hReadyEq]
    exact point_ready k N a b B s hc
  obtain ⟨hk,hN,hLeft,hRight,hOutput⟩ := hReadyRegs
  have hLeftBefore : NLAPolynomialMatrixPointLayout.valuesEnd (leftBase B k N) k (samples N) ≤ productBase B k N := by
    dsimp only [NLAPolynomialMatrixPointLayout.valuesEnd,productBase,rightBase,tableWords]
    nlinarith
  have hRightBefore : NLAPolynomialMatrixPointLayout.valuesEnd (rightBase B k N) k (samples N) ≤ productBase B k N := by
    dsimp only [NLAPolynomialMatrixPointLayout.valuesEnd,productBase,tableWords]
    nlinarith
  obtain ⟨tp,final,he,hh,ht,hProducts,hMem,hIdx,hReals⟩ :=
    NLAPolynomialMatrixPointExecution.pointProgram_correct scheme hq k (samples N)
      (leftBase B k N) (rightBase B k N) (productBase B k N) {ready with pc:=0} rfl
      hk hN hLeft hRight hOutput hLeftBefore hRightBefore
  have hCall := execute_call K scheme 6 7 (NLAPolynomialMatrixPointProgram.pointProgram scheme)
    (by decide) rfl ready final hpcReady tp he hh
  have hExec : execute (coefficientProgram K scheme) (pointAssignments.length+1+(tp+1)) s=
      some (callResult K scheme 6 7 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  have hHigh (i : ℕ) (hi : 10000 ≤ i) : (callResult K scheme 6 7 final).indices i=s.indices i :=
    (hIdx i (by omega)).trans (hReadyHigh i hi)
  have hProductValues : NLAFFTClientPolynomialArrayInterpolationReconstruct.Values final.memory
      (productBase B k N) (k*k) (samples N) (flatPolynomial (productPolynomial A C k) k) := by
    apply product_values final.memory (productBase B k N) k (samples N) A C
    intro t ht
    have h := hProducts t ht
    change NLAMatrixMemoryRefinement.readMatrix final.memory
      (NLAPolynomialMatrixPointLayout.pointBase (productBase B k N) k t) k=
        NLAPolynomialMatrixPointLayout.pointMatrix ready.memory (leftBase B k N) k (samples N) t*
        NLAPolynomialMatrixPointLayout.pointMatrix ready.memory (rightBase B k N) k (samples N) t at h
    rw [hReadyMem,pointMatrix_eval s.memory (leftBase B k N) k (samples N) t A ht hA,
      pointMatrix_eval s.memory (rightBase B k N) k (samples N) t C ht hC] at h
    exact h
  refine ⟨pointAssignments.length+1+(tp+1),callResult K scheme 6 7 final,hExec,rfl,?_,
    cached_transfer k N a b B s _ hc hHigh,hProductValues,?_,?_,hHigh,?_⟩
  · simp only [pointAssignments,List.length_cons,List.length_nil]
    omega
  · intro z hz
    have hbases := table_bases_ge B k N
    have hTemp : productBase B k N ≤ NLAPolynomialMatrixPointLayout.temporaryA (productBase B k N) k (samples N) := by
      dsimp only [NLAPolynomialMatrixPointLayout.temporaryA,NLAPolynomialMatrixPointLayout.valuesEnd]
      omega
    exact (hMem z (Or.inl (by omega)) (Or.inl (by omega))).trans (congrFun hReadyMem z)
  · intro z hzo hzt
    exact (hMem z hzo hzt).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialMatrixCoefficientPoint
