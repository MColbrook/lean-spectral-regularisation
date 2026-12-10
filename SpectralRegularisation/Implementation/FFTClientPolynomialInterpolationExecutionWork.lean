module

/- Attributed source port of PolynomialInterpolationExecutionWork; original pinned source SHA256 0f7924adc474d5fd016b3718fb8246ff034875514e0fc63dbb2af0d1c03ae736. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationFinishWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialInterpolationProgram NLAFFTClientPolynomialInterpolationLayout
open NLAPolynomialInterpolationAlgebra NLAPolynomialProductTreeLayout

def interpolationClock (k m : ℕ) : ℕ := NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+
  NLAFFTClientPolynomialMultipointExecution.multipointClock k (2^Nat.clog 2 m) m+
  NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+13*(2^Nat.clog 2 m)+31*m+70

theorem rootProgram_correct (k m source valuesSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hDistinct : Set.InjOn points (Finset.range m))
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hValuesSource : s.indices 16=valuesSource) (hB : s.indices 17=B)
    (hPoints : ∀ i<m, readComplex s.memory source i=points i)
    (hValues : ∀ i<m, readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ Halted (rootProgram k) final ∧
      final.pc=address k 10 ∧ ticks ≤ interpolationClock k m ∧
      final.indices 3114=2^Nat.clog 2 m+1 ∧
      final.indices 3116=levelBase
        (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase k (weightedTreeBase k m B) (Nat.clog 2 m))
        (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ c<final.indices 3114, readComplex final.memory (final.indices 3116) c=(interpolant m points values).coeff c) ∧
      (interpolant m points values).degree<(m:WithBot ℕ) ∧
      (∀ i<m, (interpolant m points values).eval (points i)=values i) ∧
      (∀ i<m, readComplex final.memory source i=points i) ∧
      (∀ i<m, readComplex final.memory valuesSource i=values i) ∧
      (∀ z, z<B ∨ endAddress k m B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4040≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨td,derived,heDerivative,hpDerivative,htDerivative,hData,hDegree,hDerivative,hPointsD,hValuesD,hmDerivative,hiDerivative,hrDerivative⟩ :=
    NLAFFTClientPolynomialInterpolationDerivativePrefix.prefix_execution k m source valuesSource B hk points values
      hPointBefore hValuesBefore s hpc hM hSource hValuesSource hB hPoints hValues
  obtain ⟨tm,evaluated,heMP,hpMP,htMP,hDataMP,hTwo,hTwoL,hW,hMMP,hValuesMP,hDen,hOutput,hEvaluations,hPointsMP,
      hValuesMPWords,hmMP,hiMP,hrMP⟩ :=
    NLAFFTClientPolynomialInterpolationMultipointPrefix.multipoint_prefix_execution k m source valuesSource B hk points values
      hPointBefore hValuesBefore derived hpDerivative hData hDegree hDerivative hPointsD hValuesD
  obtain ⟨tf,final,heFinish,hpFinal,htFinish,hCapacity,hRoot,hCoeffs,hmFinish,hiFinish,hrFinish⟩ :=
    NLAFFTClientPolynomialInterpolationFinish.finish_execution k m source valuesSource B hk points values hDistinct
      hPointBefore hValuesBefore evaluated hpMP hDataMP hTwo hW hMMP hValuesMP hDen hOutput
      hEvaluations hPointsMP hValuesMPWords
  have hTrace : execute (rootProgram k) (td+tm+tf) s=some final := by
    rw [execute_add,execute_add,heDerivative,Option.bind_some,heMP,Option.bind_some,heFinish]
  have hMPBase : B≤multipointBase k m B := multipointBase_ge k m B
  have hWeightBase : multipointBase k m B≤weightBase k m B := by
    simp only [weightBase,NLAFFTClientPolynomialMultipointLayout.workspaceEnd,NLAFFTClientPolynomialMultipointLayout.workspace,
      NLAFFTClientPolynomialMultipointLayout.remainderBase,NLAFFTClientPolynomialMultipointLayout.treeEnd,levelBase]
    omega
  have hEnd : weightBase k m B≤endAddress k m B :=
    (Nat.le_add_right (weightBase k m B) (2*m)).trans (endAddress_ge k m B)
  have hMemory : ∀ z, z<B ∨ endAddress k m B≤z → final.memory z=s.memory z := by
    intro z hz
    exact (hmFinish z (by omega)).trans ((hmMP z (by omega)).trans (hmDerivative z (by omega)))
  refine ⟨td+tm+tf,final,hTrace,root_halted k final hpFinal,hpFinal,
    by dsimp only [interpolationClock];omega,hCapacity,hRoot,hCoeffs,
    interpolant_degree m points values hDistinct,interpolant_eval m points values hDistinct,?_,?_,hMemory,?_,?_⟩
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory final.memory source m B
      (by intro z hz;exact hMemory z (Or.inl hz)) hPointBefore i hi).trans (hPoints i hi)
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory final.memory valuesSource m B
      (by intro z hz;exact hMemory z (Or.inl hz)) hValuesBefore i hi).trans (hValues i hi)
  · intro r hr
    exact (hiFinish r hr).trans ((hiMP r hr).trans (hiDerivative r hr))
  · intro r hr
    exact (hrFinish r hr).trans ((hrMP r hr).trans (hrDerivative r hr))

theorem rootProgram_length (k : ℕ) : (rootProgram k).length=address k 10+1 := by
  rw [root_split k 10 (by decide)]
  have hAfter : afterBlocks k 10=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length k 10 (by decide)]
  rfl

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source valuesSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hDistinct : Set.InjOn points (Finset.range m))
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hValuesSource : s.indices 16=valuesSource) (hB : s.indices 17=B)
    (hPoints : ∀ i<m, readComplex s.memory source i=points i)
    (hValues : ∀ i<m, readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, execute (embedProgram before (rootProgram k) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address k 10 ∧ ticks ≤ interpolationClock k m ∧
      final.indices 3114=2^Nat.clog 2 m+1 ∧
      (∀ c<final.indices 3114, readComplex final.memory (final.indices 3116) c=(interpolant m points values).coeff c) ∧
      (interpolant m points values).degree<(m:WithBot ℕ) ∧
      (∀ i<m, (interpolant m points values).eval (points i)=values i) ∧
      (∀ i<m, readComplex final.memory source i=points i) ∧
      (∀ i<m, readComplex final.memory valuesSource i=values i) ∧
      (∀ z, z<B ∨ endAddress k m B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4040≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hCapacity,hRoot,hCoeffs,hDegree,hEvals,hPointWords,hValueWords,hm,hi,hr⟩ :=
    rootProgram_correct k m source valuesSource B hk points values hDistinct hPointBefore hValuesBefore initial rfl
      hM hSource hValuesSource hB hPoints hValues
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (rootProgram k) after stop ticks initial result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,embedProgram_halt_target before (rootProgram k) after stop result hh,
    by change before.length+result.pc=_;rw [hp],ht,hCapacity,hCoeffs,hDegree,hEvals,hPointWords,hValueWords,hm,hi,hr⟩

end NLAFFTClientPolynomialInterpolationExecution
