module

/- Attributed source port of PolynomialMatrixCoefficientExecutionWork; original pinned source SHA256 ee3a31050925a4e92a88aca9b594862c8a5257891b56e0243e9dbe33acda7b8f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientExecution
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialMatrixCoefficientProgram NLAFFTClientPolynomialMatrixCoefficientData
open NLAFFTClientPolynomialMatrixCoefficientAlgebra NLAFFTClientPolynomialMatrixCoefficientControl
open NLAFFTClientPolynomialMatrixCoefficientEvaluation NLAFFTClientPolynomialMatrixCoefficientPoint
open NLAFFTClientPolynomialMatrixCoefficientInterpolation NLAFFTClientPolynomialMatrixCoefficientFrame
variable {q R : ℕ}

def coefficientClock (K q R k N : ℕ) : ℕ :=
  2*((k*k)*(NLAFFTClientPolynomialMultipointExecution.multipointClock K N (samples N)+19*samples N+34)+14)+
    (samples N*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21)+
    ((k*k)*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45)+19)+60

/-- A genuine coefficient-array matrix multiplication. Two executed array
evaluations, executed point products and executed coefficient interpolation
are joined into one fixed code, without intermediate tables as inputs. -/
theorem coefficientProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (k N a b B : ℕ)
    (A C : ℕ → ℕ → Polynomial ℂ)
    (hA : ∀ i<k, ∀ j<k, (A i j).degree<(N:WithBot ℕ))
    (hC : ∀ i<k, ∀ j<k, (C i j).degree<(N:WithBot ℕ))
    (hBeforeA : a+2*(k*k)*N ≤ B) (hBeforeC : b+2*(k*k)*N ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hk : s.indices 0=k) (hN : s.indices 1=N)
    (ha : s.indices 15=a) (hb : s.indices 16=b) (hB : s.indices 17=B)
    (hCoeffsA : NLAFFTClientPolynomialArrayEvaluationData.Coefficients s.memory a (k*k) N (flatPolynomial A k))
    (hCoeffsC : NLAFFTClientPolynomialArrayEvaluationData.Coefficients s.memory b (k*k) N (flatPolynomial C k)) :
    ∃ ticks t, execute (coefficientProgram K scheme) ticks s=some t ∧ Halted (coefficientProgram K scheme) t ∧
      ticks ≤ coefficientClock K q R k N ∧
      t.indices 0=k ∧ t.indices 1=samples N ∧ t.indices 16=coefficientBase B k N ∧
      NLAFFTClientPolynomialArrayInterpolationReconstruct.Coefficients t.memory (coefficientBase B k N) (k*k) (samples N)
        (flatPolynomial (productPolynomial A C k) k) ∧
      Frame B (endAddress K q R B k N) t.memory s.memory ∧
      (∀ i, 10080 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hStart : s.pc=address K scheme 0 := by simpa [address] using hpc
  obtain ⟨ready,hSetup,hpcReady,hcReady,hmSetup,hrSetup,hiSetup⟩ :=
    setup_execute K scheme k N a b B s hStart hk hN ha hb hB
  have hDA : ∀ entry<k*k, (flatPolynomial A k entry).degree<(N:WithBot ℕ) :=
    fun entry he => flat_degree A k N entry he hA
  have hDC : ∀ entry<k*k, (flatPolynomial C k entry).degree<(N:WithBot ℕ) :=
    fun entry he => flat_degree C k N entry he hC
  obtain ⟨ta,left,heA,hpcA,htA,hcA,hValuesA,hPrefixA,hmA,hiA,hrA⟩ :=
    evaluation_phase K scheme false k N a b B hK (flatPolynomial A k) ready hpcReady hcReady
      (by simpa [evaluationSource] using hBeforeA) hDA
      (by simpa [hmSetup,evaluationSource] using hCoeffsA)
  have hCoeffsCLeft : NLAFFTClientPolynomialArrayEvaluationData.Coefficients left.memory b (k*k) N (flatPolynomial C k) := by
    apply NLAFFTClientPolynomialArrayEvaluationInvariant.coefficients_congr ready.memory left.memory b (k*k) N
      (flatPolynomial C k) (by simpa only [hmSetup] using hCoeffsC)
    intro z hz0 hz1
    apply hPrefixA z
    change z<B
    omega
  obtain ⟨tc,right,heC,hpcC,htC,hcC,hValuesC,hPrefixC,hmC,hiC,hrC⟩ :=
    evaluation_phase K scheme true k N a b B hK (flatPolynomial C k) left hpcA hcA
      (by simpa [evaluationSource] using hBeforeC) hDC
      (by simpa [evaluationSource] using hCoeffsCLeft)
  have hValuesARight : NLAFFTClientPolynomialArrayEvaluationData.Values right.memory (leftBase B k N)
      (k*k) (samples N) (flatPolynomial A k) := by
    apply NLAFFTClientPolynomialArrayEvaluationInvariant.values_congr left.memory right.memory (leftBase B k N)
      (k*k) (samples N) (flatPolynomial A k) hValuesA
    intro z hz0 hz1
    apply hPrefixC z
    change z<rightBase B k N
    have h := (table_boundaries B k N).1
    omega
  obtain ⟨tp,products,heP,hpcP,htP,hcP,hProducts,hPrefixP,hmP,hiP,hrP⟩ :=
    point_phase K scheme hq k N a b B A C right hpcC hcC hValuesARight hValuesC
  have hDegreeProduct : ∀ entry<k*k,
      (flatPolynomial (productPolynomial A C k) k entry).degree<(samples N:WithBot ℕ) :=
    fun entry he => flat_product_degree A C k N entry he hA hC
  obtain ⟨ti,interpolated,heI,hpcI,htI,hcI,hCoeffs,hPrefixI,hmI,hiI,hrI⟩ :=
    interpolation_phase K scheme k N a b B hK (flatPolynomial (productPolynomial A C k) k)
      products hpcP hcP hDegreeProduct hProducts
  obtain ⟨t,hReturn,hpcFinal,hcFinal,hFinalEq,hmReturn,hrReturn,hiReturn⟩ :=
    assignments_execute K scheme 9 10 returnAssignments (by decide) rfl (by decide)
      k N a b B interpolated hpcI hcI
  have hReturnRegs : t.indices 0=k ∧ t.indices 1=samples N ∧ t.indices 16=coefficientBase B k N := by
    rw [hFinalEq]
    exact return_ready k N a b B interpolated hcI
  have hExec : execute (coefficientProgram K scheme) (22+ta+tc+tp+ti+4) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hSetup,Option.bind_some,
      heA,Option.bind_some,heC,Option.bind_some,heP,Option.bind_some,heI,Option.bind_some]
    simpa only [returnAssignments,List.length_cons,List.length_nil] using hReturn
  let top := endAddress K q R B k N
  have hFrameA : Frame B top left.memory ready.memory := by
    obtain ⟨ha,hb,hc,hae,hbe,hce⟩ := evaluation_regions K q R B k N false
    exact frame_of_three B top _ _ _ _ _ _ left.memory ready.memory ha hb hc hae hbe hce hmA
  have hFrameC : Frame B top right.memory left.memory := by
    obtain ⟨ha,hb,hc,hae,hbe,hce⟩ := evaluation_regions K q R B k N true
    exact frame_of_three B top _ _ _ _ _ _ right.memory left.memory ha hb hc hae hbe hce hmC
  have hFrameP : Frame B top products.memory right.memory := by
    obtain ⟨ha,hb,hae,hbe⟩ := point_regions K q R B k N
    exact frame_of_two B top _ _ _ _ products.memory right.memory ha hb hae hbe hmP
  have hFrameI : Frame B top interpolated.memory products.memory := by
    obtain ⟨ha,hb,hae,hbe⟩ := interpolation_regions K q R B k N
    exact frame_of_two B top _ _ _ _ interpolated.memory products.memory ha hb hae hbe hmI
  refine ⟨22+ta+tc+tp+ti+4,t,hExec,program_halted K scheme t hpcFinal,?_,
    hReturnRegs.1,hReturnRegs.2.1,hReturnRegs.2.2,?_,?_,?_,?_⟩
  · dsimp only [coefficientClock]
    omega
  · simpa only [hmReturn] using hCoeffs
  · intro z hz
    exact (congrFun hmReturn z).trans ((hFrameI z hz).trans ((hFrameP z hz).trans
      ((hFrameC z hz).trans ((hFrameA z hz).trans (congrFun hmSetup z)))))
  · intro i hi
    exact (hiReturn i (by omega)).trans ((hiI i (by omega)).trans ((hiP i (by omega)).trans
      ((hiC i (by omega)).trans ((hiA i (by omega)).trans (hiSetup i hi)))))
  · intro i hi
    exact (congrFun hrReturn i).trans ((hrI i hi).trans ((hrP i hi).trans
      ((hrC i hi).trans ((hrA i hi).trans (congrFun hrSetup i)))))

end NLAFFTClientPolynomialMatrixCoefficientExecution
