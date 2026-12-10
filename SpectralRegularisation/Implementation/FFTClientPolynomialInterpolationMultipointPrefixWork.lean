module

/- Attributed source port of PolynomialInterpolationMultipointPrefixWork; original pinned source SHA256 58d0b5260335ab186c8a229c0768d3eee3ea245b1c855f306834226f83e992e8. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationDerivativePrefixWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationMultipointPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialInterpolationProgram NLAFFTClientPolynomialInterpolationSetup
open NLAFFTClientPolynomialInterpolationCalls NLAFFTClientPolynomialInterpolationLayout
open NLAPolynomialInterpolationAlgebra

theorem multipoint_prefix_execution (k m source valuesSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=address k 4) (hData : PrefixData k m source valuesSource B s)
    (hDegree : (pointProduct m points).derivative.degree<((2^Nat.clog 2 m:ℕ):WithBot ℕ))
    (hDerivative : ∀ i<2^Nat.clog 2 m, readComplex s.memory (derivativeBase k m B) i=(pointProduct m points).derivative.coeff i)
    (hPoints : ∀ i<m, readComplex s.memory source i=points i)
    (hValues : ∀ i<m, readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 7 ∧
      ticks≤NLAFFTClientPolynomialMultipointExecution.multipointClock k (2^Nat.clog 2 m) m+23 ∧
      PrefixData k m source valuesSource B final ∧
      final.indices 4011=2 ∧ final.indices 4013=2*(2^Nat.clog 2 m) ∧ final.indices 4019=weightBase k m B ∧
      final.indices 0=m ∧ final.indices 15=valuesSource ∧ final.indices 16=evaluationBase k m B ∧
      final.indices 17=weightBase k m B ∧
      (∀ i<m, readComplex final.memory (evaluationBase k m B) i=(pointProduct m points).derivative.eval (points i)) ∧
      (∀ i<m, readComplex final.memory source i=points i) ∧
      (∀ i<m, readComplex final.memory valuesSource i=values i) ∧
      (∀ z, z<multipointBase k m B ∨ weightBase k m B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4040≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let L := 2^Nat.clog 2 m
  let args := prepared k 4 5 multipointAssignments s
  have heArgs : execute (rootProgram k) 10 s=some args :=
    setup_execution k 4 5 multipointAssignments (by decide) rfl s hpc
  obtain ⟨hArgTwo,hArgTwoL,hArgB,hArgN,hArgM,hArgP,hArgSource,hArgBInput⟩ := multipoint_values {s with pc := 0}
  have hArgsData : PrefixData k m source valuesSource B args :=
    PrefixData.transfer k m source valuesSource B s args hData
      (setup_fixed_frame k 4 5 multipointAssignments s (Or.inl rfl))
  have hArgsMemory : args.memory=s.memory := setup_memory k 4 5 multipointAssignments s
  have hPointBeforeMP : source+2*m≤multipointBase k m B := hPointBefore.trans (multipointBase_ge k m B)
  have hArgBase : args.indices 17=multipointBase k m B := by
    exact hArgBInput.trans (congrArg₂ (fun x y : ℕ => x+2*y) hData.derivativePointer hData.leaves)
  obtain ⟨tm,computed,heMP,hpMP,htMP,hEval,hEvaluations,hPointComputed,hmMP,hiMP,hrMP⟩ :=
    multipoint_execution k L m (derivativeBase k m B) source (multipointBase k m B) hk
      (pointProduct m points).derivative points hDegree (by rfl) hPointBeforeMP args rfl
      (hArgN.trans hData.leaves) (hArgM.trans hData.count) (hArgP.trans hData.derivativePointer)
      (hArgSource.trans hData.points) hArgBase (by rw [hArgsMemory];exact hDerivative)
      (by rw [hArgsMemory];exact hPoints)
  have hComputedData : PrefixData k m source valuesSource B computed :=
    PrefixData.transfer k m source valuesSource B args computed hArgsData
      (by intro r hr;exact hiMP r (by have hh := fixedSlots_high r hr;omega))
  have hTwo : computed.indices 4011=2 := (hiMP 4011 (by decide)).trans hArgTwo
  have hTwoL : computed.indices 4013=2*L :=
    (hiMP 4013 (by decide)).trans (hArgTwoL.trans (congrArg (fun x : ℕ => 2*x) hData.leaves))
  have hEval' : computed.indices 2636=evaluationBase k m B := hEval
  have hValuesComputed : ∀ i<m, readComplex computed.memory valuesSource i=values i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame args.memory computed.memory valuesSource m
      (multipointBase k m B) (by intro z hz;exact hmMP z (Or.inl hz))
      (hValuesBefore.trans (multipointBase_ge k m B)) i hi).trans
        (by rw [hArgsMemory];exact hValues i hi)
  let final := prepared k 6 7 (weightAssignments k) computed
  have heWeightArgs : execute (rootProgram k) 12 computed=some final :=
    setup_execution k 6 7 (weightAssignments k) (by decide) rfl computed hpMP
  obtain ⟨hFinalEval,hFinalWorkspace,hFinalGlobal,hFinalScale,hFinalWeight,hFinalM,hFinalValues,hFinalDen,hFinalOutput⟩ :=
    weight_values k {computed with pc := 0}
  have hWeightCalc : computed.indices 2636+computed.indices 4013+
      (134*k+24)*(computed.indices 4013+computed.indices 4011)=weightBase k m B := by
    rw [hEval',hTwoL,hTwo]
    exact (weightBase_from_evaluation k m B).symm
  have hFinalData : PrefixData k m source valuesSource B final :=
    PrefixData.transfer k m source valuesSource B computed final hComputedData
      (setup_fixed_frame k 6 7 (weightAssignments k) computed (Or.inr (Or.inl rfl)))
  have hFinalTwo : final.indices 4011=2 :=
    (setup_index k 6 7 4011 (weightAssignments k) computed
      (by simp [weightAssignments,NLANaturalIndexCode.destination])).trans hTwo
  have hFinalTwoL : final.indices 4013=2*L :=
    (setup_index k 6 7 4013 (weightAssignments k) computed
      (by simp [weightAssignments,NLANaturalIndexCode.destination])).trans hTwoL
  have hTrace : execute (rootProgram k) (10+tm+12) s=some final := by
    rw [execute_add,execute_add,heArgs,Option.bind_some,heMP,Option.bind_some,heWeightArgs]
  refine ⟨10+tm+12,final,hTrace,rfl,by dsimp only [L] at *;omega,hFinalData,hFinalTwo,hFinalTwoL,
    hFinalWeight.trans hWeightCalc,hFinalM.trans hComputedData.count,hFinalValues.trans hComputedData.values,
    hFinalDen.trans hEval',hFinalOutput.trans hWeightCalc,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [setup_memory]
    have hw := hEvaluations i hi
    simpa only [hEval'] using hw
  · intro i hi
    rw [setup_memory]
    exact hPointComputed i hi
  · intro i hi
    rw [setup_memory]
    exact hValuesComputed i hi
  · intro z hz
    rw [setup_memory]
    exact (hmMP z hz).trans (congrFun hArgsMemory z)
  · intro r hr
    exact (setup_high_frame k 6 7 (weightAssignments k) computed (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) r hr).trans
      ((hiMP r (by omega)).trans (setup_high_frame k 4 5 multipointAssignments s (Or.inr (Or.inr (Or.inl rfl))) r hr))
  · intro r hr
    exact (congrFun (setup_registers k 6 7 (weightAssignments k) computed) r).trans
      ((hrMP r hr).trans (congrFun (setup_registers k 4 5 multipointAssignments s) r))

end NLAFFTClientPolynomialInterpolationMultipointPrefix
