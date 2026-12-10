module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionArgumentsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionSpansWork

@[expose] public section

/-! Actual rectangular row-copy calls. Arithmetic states and copy traces
are constructed from current scan/cache words, without selected-index data. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionCopyCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorCompactionProgram NLALocalIterationLowNumeratorCompactionData
open NLALocalIterationLowNumeratorCompactionArguments NLALocalIterationLowNumeratorCompactionSpans

structure Result (original : MachineState) (j q count source target : ℕ) (initial final : MachineState) : Prop where
  cache : Cache original j q final
  words : ∀ i,i < count → readComplex final.memory target i=readComplex initial.memory source i
  memory : ∀ a,a < target ∨ target+2*count <= a → final.memory a=initial.memory a
  indices : ∀ i,NLALocalIterationLowNumeratorCore.Outside i → final.indices i=initial.indices i
  registers : ∀ i,9 <= i → final.registers i=initial.registers i

theorem call_correct (original initial : MachineState) (j q count source target : ℕ)
    (xs : List Assignment) (hx : xs∈setups) (h : Cache original j q initial)
    (hValues : let a:=run xs {initial with pc:=0};a.indices 0=count ∧ a.indices 15=source ∧ a.indices 16=target)
    (hSeparate : source+2*count <= target) :
    ∃ ticks final,execute NLAComplexArrayCopy.copyProgram ticks {run xs {initial with pc:=0} with pc:=0}=some final ∧
      Halted NLAComplexArrayCopy.copyProgram final ∧ ticks <= 12*count+16 ∧ Result original j q count source target initial final := by
  let a:=run xs {initial with pc:=0}
  have h0 : Cache original j q {initial with pc:=0}:=by exact {h with}
  have ha : Cache original j q a:=setup_cache xs hx h0
  obtain ⟨t,z,he,hh,_,ht,_,_,_,hw,hm,hi,hr⟩:=NLAComplexArrayCopy.copyProgram_correct count source target
    (Or.inr hSeparate) {a with pc:=0} rfl hValues.1 hValues.2.1 hValues.2.2
  have hHigh : ∀ i,59700 <= i → z.indices i=a.indices i := by
    intro i hi0
    exact hi i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  have hz : Cache original j q z:=NLALocalIterationLowNumeratorCompactionCache.Cache.transfer ha
    (fun i hi0=>hHigh i (by
      unfold NLALocalIterationLowNumeratorCompactionCache.Protected NLALocalIterationLowNumeratorCore.Protected
        NLALocalIterationLowNumeratorInitializationData.SavedIndex NLALocalIterationLowNumeratorInitializationData.LayoutIndex at hi0
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi0
      omega))
  have hmA : a.memory=initial.memory:=run_memory xs {initial with pc:=0}
  refine ⟨t,z,he,hh,ht,⟨hz,?_,?_,?_,?_⟩⟩
  · intro i hi0
    exact (hw i hi0).trans (congrArg (fun mem=>readComplex mem source i) hmA)
  · intro x hx0
    exact (hm x hx0).trans (congrFun hmA x)
  · intro i hi0
    exact (hHigh i (by unfold NLALocalIterationLowNumeratorCore.Outside at hi0;omega)).trans
      (setup_outside xs hx {initial with pc:=0} i hi0)
  · intro i hi0
    exact (hr i hi0).trans (congrFun (run_reals xs {initial with pc:=0}) i)

theorem basis_correct (original initial : MachineState) (j q : ℕ) (h : Cache original j q initial)
    (hj : j < original.indices 1) :
    ∃ ticks final,execute NLAComplexArrayCopy.copyProgram ticks
      {run basisAssignments {initial with pc:=0} with pc:=0}=some final ∧ Halted NLAComplexArrayCopy.copyProgram final ∧
      ticks <= 12*original.indices 0+16 ∧ Result original j q (original.indices 0)
        (NLALocalIterationLowNumeratorLayout.basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0))
        (NLALocalIterationLowNumeratorLayout.compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 0)) initial final := by
  have h0 : Cache original j q {initial with pc:=0}:=by exact {h with}
  have hv:=basis_values h0
  exact call_correct original initial j q _ _ _ basisAssignments (by simp [setups]) h
    ⟨hv.2.1,hv.2.2.1,hv.2.2.2⟩ (basis_copy_separate _ _ _ j q hj)

theorem coefficient_correct (original initial : MachineState) (j q : ℕ) (h : Cache original j q initial)
    (hj : j < original.indices 1) :
    ∃ ticks final,execute NLAComplexArrayCopy.copyProgram ticks
      {run coefficientAssignments {initial with pc:=0} with pc:=0}=some final ∧ Halted NLAComplexArrayCopy.copyProgram final ∧
      ticks <= 12*original.indices 1+16 ∧ Result original j q (original.indices 1)
        (NLALocalIterationLowNumeratorLayout.coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1))
        (NLALocalIterationLowNumeratorLayout.compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)+2*(q*original.indices 1)) initial final := by
  have h0 : Cache original j q {initial with pc:=0}:=by exact {h with}
  have hv:=coefficient_values h0
  exact call_correct original initial j q _ _ _ coefficientAssignments (by simp [setups]) h
    ⟨hv.2.1,hv.2.2.1,hv.2.2.2⟩ (coefficient_copy_separate _ _ _ j q hj)

end NLALocalIterationLowNumeratorCompactionCopyCalls
end
