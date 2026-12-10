module

/- Attributed source port of PolynomialInterpolationDerivativePrefixWork; original pinned source SHA256 d4c218665d63dd15149379a29c93a5140e20366541287df74b3713e5cbf33ec0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationLayoutWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationDerivativePrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialInterpolationProgram NLAFFTClientPolynomialInterpolationSetup
open NLAFFTClientPolynomialInterpolationCalls NLAFFTClientPolynomialInterpolationLayout
open NLAPolynomialProductTreeLayout NLAFFTClientPolynomialMultipointLayout
open NLAPolynomialInterpolationAlgebra

theorem prefix_execution (k m source valuesSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hValuesSource : s.indices 16=valuesSource) (hB : s.indices 17=B)
    (hPoints : ∀ i<m, readComplex s.memory source i=points i)
    (hValues : ∀ i<m, readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 4 ∧
      ticks≤NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+13*(2^Nat.clog 2 m)+28 ∧
      PrefixData k m source valuesSource B final ∧
      (pointProduct m points).derivative.degree<((2^Nat.clog 2 m:ℕ):WithBot ℕ) ∧
      (∀ i<2^Nat.clog 2 m, readComplex final.memory (derivativeBase k m B) i=(pointProduct m points).derivative.coeff i) ∧
      (∀ i<m, readComplex final.memory source i=points i) ∧
      (∀ i<m, readComplex final.memory valuesSource i=values i) ∧
      (∀ z, z<B ∨ multipointBase k m B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4040≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let L := 2^Nat.clog 2 m
  let A := derivativeBase k m B
  let cached := prepared k 0 1 cacheAssignments s
  have heCache : execute (rootProgram k) 6 s=some cached :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  have hCacheV := cache_values {s with pc := 0}
  have hCacheMemory : cached.memory=s.memory := setup_memory k 0 1 cacheAssignments s
  have hCacheInput (r : ℕ) (hr : r=0 ∨ r=15 ∨ r=17) : cached.indices r=s.indices r := by
    apply setup_index
    rcases hr with rfl|rfl|rfl <;> simp [cacheAssignments,NLANaturalIndexCode.destination]
  obtain ⟨tp,product,heProduct,hpProduct,htProduct,hSize,hL,hK,hCapacity,hRoot,hDegree,hCoeffs,hPointProduct,
      hValueProduct,hmProduct,hiProduct,hrProduct⟩ :=
    product_execution k m source valuesSource B hk points values hPointBefore hValuesBefore cached rfl
      ((hCacheInput 0 (Or.inl rfl)).trans hM) ((hCacheInput 15 (Or.inr (Or.inl rfl))).trans hSource)
      ((hCacheInput 17 (Or.inr (Or.inr rfl))).trans hB)
      (by simpa only [hCacheMemory] using hPoints) (by simpa only [hCacheMemory] using hValues)
  let args := prepared k 2 3 (derivativeAssignments k) product
  have heArgs : execute (rootProgram k) 12 product=some args :=
    setup_execution k 2 3 (derivativeAssignments k) (by decide) rfl product hpProduct
  obtain ⟨hArgL,hArgK,hArgCapacity,hArgRoot,hArgD,hArgA,hArgN,hArgInput,hArgOutput⟩ :=
    derivative_values k {product with pc := 0}
  have hA : product.indices 2206+(67*k+4)*product.indices 2205=A := by
    rw [hRoot,hCapacity]
    exact (treeEnd_from_root B (67*k+4) (Nat.clog 2 m)).symm
  have hFixedProduct (r : ℕ) (hr : 4000≤r) : product.indices r=cached.indices r := hiProduct r (by omega)
  have hArgFixed : PrefixData k m source valuesSource B args := by
    refine {
      count := ?_
      points := ?_
      values := ?_
      base := ?_
      leaves := hArgL.trans hL
      depth := hArgK.trans hK
      capacity := hArgCapacity.trans hCapacity
      productPointer := hArgRoot.trans hRoot
      derivativePointer := hArgA.trans hA }
    · exact (setup_index k 2 3 4000 (derivativeAssignments k) product
        (by simp [derivativeAssignments,NLANaturalIndexCode.destination])).trans
        ((hFixedProduct 4000 (by decide)).trans (hCacheV.1.trans hM))
    · exact (setup_index k 2 3 4001 (derivativeAssignments k) product
        (by simp [derivativeAssignments,NLANaturalIndexCode.destination])).trans
        ((hFixedProduct 4001 (by decide)).trans (hCacheV.2.1.trans hSource))
    · exact (setup_index k 2 3 4002 (derivativeAssignments k) product
        (by simp [derivativeAssignments,NLANaturalIndexCode.destination])).trans
        ((hFixedProduct 4002 (by decide)).trans (hCacheV.2.2.1.trans hValuesSource))
    · exact (setup_index k 2 3 4003 (derivativeAssignments k) product
        (by simp [derivativeAssignments,NLANaturalIndexCode.destination])).trans
        ((hFixedProduct 4003 (by decide)).trans (hCacheV.2.2.2.trans hB))
  have hArgsMemory : args.memory=product.memory := setup_memory k 2 3 (derivativeAssignments k) product
  obtain ⟨hDerivativeDegree,td,final,heDerivative,hpFinal,htDerivative,hNFinal,hDerivative,hmDerivative,hiDerivative,hrDerivative⟩ :=
    derivative_execution k (L+1) (product.indices 2206) A (pointProduct m points) hDegree
      (by rw [hRoot];exact derivative_input_before k m B) args rfl (hArgN.trans hCapacity) hArgInput (hArgOutput.trans hA)
      (by intro c hc;rw [hArgsMemory];exact hCoeffs c hc)
  have hFixed : PrefixData k m source valuesSource B final :=
    PrefixData.transfer k m source valuesSource B args final hArgFixed
      (by intro r hr;exact hiDerivative r (by have hh := fixedSlots_high r hr;omega))
  have hABase : B≤A := derivativeBase_ge k m B
  have hLow : ∀ z, z<A → final.memory z=product.memory z := by
    intro z hz
    exact (hmDerivative z (Or.inl hz)).trans (congrFun hArgsMemory z)
  have hPointsFinal : ∀ i<m, readComplex final.memory source i=points i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame product.memory final.memory source m A hLow
      (hPointBefore.trans hABase) i hi).trans (hPointProduct i hi)
  have hValuesFinal : ∀ i<m, readComplex final.memory valuesSource i=values i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame product.memory final.memory valuesSource m A hLow
      (hValuesBefore.trans hABase) i hi).trans (hValueProduct i hi)
  have hTrace : execute (rootProgram k) (6+tp+12+td) s=some final := by
    rw [execute_add,execute_add,execute_add,heCache,Option.bind_some,heProduct,Option.bind_some,
      heArgs,Option.bind_some,heDerivative]
  refine ⟨6+tp+12+td,final,hTrace,hpFinal,by dsimp only [L] at *;omega,hFixed,
    by simpa only [Nat.add_sub_cancel_right] using hDerivativeDegree,
    ?_,hPointsFinal,hValuesFinal,?_,?_,?_⟩
  · intro i hi
    exact hDerivative i (by simpa only [Nat.add_sub_cancel_right] using hi)
  · intro z hz
    change z<B ∨ A+2*L≤z at hz
    have hOutsideD : z<A ∨ A+2*((L+1)-1)≤z := by omega
    have hOutsideP : z<B ∨ A≤z := by omega
    exact (hmDerivative z hOutsideD).trans ((congrFun hArgsMemory z).trans
      ((hmProduct z hOutsideP).trans (congrFun hCacheMemory z)))
  · intro r hr
    exact (hiDerivative r (by omega)).trans
      ((setup_high_frame k 2 3 (derivativeAssignments k) product (Or.inr (Or.inl rfl)) r hr).trans
        ((hiProduct r (by omega)).trans (setup_high_frame k 0 1 cacheAssignments s (Or.inl rfl) r hr)))
  · intro r hr
    exact (hrDerivative r (by omega)).trans ((congrFun (setup_registers k 2 3 (derivativeAssignments k) product) r).trans
      ((hrProduct r hr).trans (congrFun (setup_registers k 0 1 cacheAssignments s) r)))

end NLAFFTClientPolynomialInterpolationDerivativePrefix
