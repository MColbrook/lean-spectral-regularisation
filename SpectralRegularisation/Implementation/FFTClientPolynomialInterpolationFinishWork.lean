module

/- Attributed source port of PolynomialInterpolationFinishWork; original pinned source SHA256 9d889febd65679136295b6fb47d2cc6d91970dc90e4fd942c6d96a5342375b99. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationMultipointPrefixWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationFinish
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialInterpolationProgram NLAFFTClientPolynomialInterpolationSetup
open NLAFFTClientPolynomialInterpolationCalls NLAFFTClientPolynomialInterpolationLayout
open NLAPolynomialProductTreeLayout NLAPolynomialInterpolationAlgebra

theorem finish_execution (k m source valuesSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hDistinct : Set.InjOn points (Finset.range m))
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=address k 7) (hData : PrefixData k m source valuesSource B s)
    (hTwo : s.indices 4011=2) (hW : s.indices 4019=weightBase k m B)
    (hM : s.indices 0=m) (hValuesSource : s.indices 15=valuesSource)
    (hDen : s.indices 16=evaluationBase k m B) (hOutput : s.indices 17=weightBase k m B)
    (hDerivatives : ∀ i<m, readComplex s.memory (evaluationBase k m B) i=(pointProduct m points).derivative.eval (points i))
    (hPoints : ∀ i<m, readComplex s.memory source i=points i)
    (hValues : ∀ i<m, readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 10 ∧
      ticks≤NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+31*m+19 ∧
      final.indices 3114=2^Nat.clog 2 m+1 ∧
      final.indices 3116=levelBase
        (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase k (weightedTreeBase k m B) (Nat.clog 2 m))
        (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ c<final.indices 3114, readComplex final.memory (final.indices 3116) c=(interpolant m points values).coeff c) ∧
      (∀ z, z<weightBase k m B ∨ endAddress k m B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4040≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let W := weightBase k m B
  let T := weightedTreeBase k m B
  have hBW : B≤W := weightBase_ge k m B
  obtain ⟨tw,weights,heWeights,hpWeights,htWeights,hWeights,hmWeights,hiWeights,hrWeights⟩ :=
    weights_execution k m valuesSource (evaluationBase k m B) W points values hDistinct
      (hValuesBefore.trans hBW) (evaluation_words_before_weights k m B) s hpc hM hValuesSource hDen hOutput hValues hDerivatives
  have hWeightPtr : weights.indices 4019=W := (hiWeights 4019 (by decide)).trans hW
  have hWeightsTwo : weights.indices 4011=2 := (hiWeights 4011 (by decide)).trans hTwo
  have hWeightsCount : weights.indices 4000=m := (hiWeights 4000 (by decide)).trans hData.count
  have hWeightsPoints : weights.indices 4001=source := (hiWeights 4001 (by decide)).trans hData.points
  have hPointWords : ∀ i<m, readComplex weights.memory source i=points i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory weights.memory source m W
      (by intro z hz;exact hmWeights z (Or.inl hz)) (hPointBefore.trans hBW) i hi).trans (hPoints i hi)
  let args := prepared k 8 9 weightedAssignments weights
  have heArgs : execute (rootProgram k) 8 weights=some args :=
    setup_execution k 8 9 weightedAssignments (by decide) rfl weights hpWeights
  obtain ⟨hArgWords,hArgBase,hArgM,hArgPoints,hArgWeights,hArgB⟩ := weighted_values {weights with pc := 0}
  have hArgsMemory : args.memory=weights.memory := setup_memory k 8 9 weightedAssignments weights
  have hRootBase : args.indices 17=T :=
    hArgB.trans (congrArg₂ (fun x y : ℕ => x+y) hWeightPtr
      (congrArg₂ (fun x y : ℕ => x*y) hWeightsTwo hWeightsCount))
  obtain ⟨tr,final,heRoot,hpFinal,htRoot,hCapacity,hRoot,hCoeffs,hmRoot,hiRoot,hrRoot⟩ :=
    weighted_execution k m source W T hk points values
      (by have h := hPointBefore.trans hBW;dsimp only [T,weightedTreeBase,W];omega)
      (by rfl) args rfl (hArgM.trans hWeightsCount) (hArgPoints.trans hWeightsPoints)
      (hArgWeights.trans hWeightPtr) hRootBase
      (by rw [hArgsMemory];exact hPointWords) (by rw [hArgsMemory];exact hWeights)
  have hTrace : execute (rootProgram k) (tw+8+tr) s=some final := by
    rw [execute_add,execute_add,heWeights,Option.bind_some,heArgs,Option.bind_some,heRoot]
  refine ⟨tw+8+tr,final,hTrace,hpFinal,by omega,hCapacity,hRoot,hCoeffs,?_,?_,?_⟩
  · intro z hz
    have hEnd : T≤endAddress k m B := endAddress_ge k m B
    have hTW : W≤T := by dsimp only [T,weightedTreeBase,W];omega
    have hBeforeRoot : z<T ∨ endAddress k m B≤z := by omega
    have hBeforeWeights : z<W ∨ W+2*m≤z := by
      change z<W ∨ T≤z
      omega
    exact (hmRoot z hBeforeRoot).trans ((congrFun hArgsMemory z).trans (hmWeights z hBeforeWeights))
  · intro r hr
    exact (hiRoot r (by omega)).trans
      ((setup_high_frame k 8 9 weightedAssignments weights (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) r hr).trans
        (hiWeights r (by omega)))
  · intro r hr
    exact (hrRoot r hr).trans ((congrFun (setup_registers k 8 9 weightedAssignments weights) r).trans (hrWeights r (by omega)))

end NLAFFTClientPolynomialInterpolationFinish
