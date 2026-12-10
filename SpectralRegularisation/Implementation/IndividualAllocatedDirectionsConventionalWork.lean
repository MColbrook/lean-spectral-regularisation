module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork

@[expose] public section

/-! The marshaller's ordinary-array contract is built from actual copied
Y words, actual plain-transposed X words and actual scalar weight words.
This is an internal meaning lemma; allocation/execution constructs each input. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAMemoryBaseCompiler
  NLAIndividualPhysicalSigns NLAIndividualAllocatedDirectionsState

theorem conventional_from_arrays {n B : ℕ} (X Y : CMatrix n) (weights : Fin n → ℝ) (s : MachineState)
    (h0 : s.indices 0=n) (h12 : s.indices 12=n)
    (h24 : s.indices 24=virtualLeft n) (h25 : s.indices 25=virtualRight n)
    (h26 : s.indices 26=virtualWeights n)
    (hY : readMatrix s.memory (B+virtualLeft n) n=Y)
    (hX : readMatrix s.memory (B+virtualRight n) n=X.transpose)
    (hWeights : ∀ i : Fin n,s.memory (B+virtualWeights n+i.val)=weights i) :
    ConventionalSignInputs false weights (fun i j=>Y i j) (fun i j=>X j i)
      (virtualLeft n) (virtualRight n) (virtualWeights n) (logicalView B s) := by
  have hClear : scaledOutputBase n n+2*n ≤ virtualLeft n := (arena_layout n).1
  have hRight : virtualLeft n ≤ virtualRight n := by unfold virtualRight;omega
  have hWeight : virtualRight n ≤ virtualWeights n := by unfold virtualWeights;omega
  refine ⟨h0,h12,h24,h25,h26,hClear,hClear.trans hRight,
    fun _=>(hClear.trans hRight).trans hWeight,?_,?_,?_⟩
  · intro i
    simpa [marshalWeightValue,logicalView,Nat.add_assoc] using hWeights i
  · intro i j
    have hw:=congrArg (fun M : CMatrix n=>M i j) hY
    have hr:=congrArg Complex.re hw
    have hi:=congrArg Complex.im hw
    constructor
    · simpa only [readMatrix,NLAMatrixBlockGather.complexWord,logicalView,Nat.add_assoc] using hr
    · simpa only [readMatrix,NLAMatrixBlockGather.complexWord,logicalView,Nat.add_assoc] using hi
  · intro i j
    have hw:=congrArg (fun M : CMatrix n=>M i j) hX
    have hr:=congrArg Complex.re hw
    have hi:=congrArg Complex.im hw
    constructor
    · simpa only [readMatrix,NLAMatrixBlockGather.complexWord,Matrix.transpose_apply,logicalView,Nat.add_assoc] using hr
    · simpa only [readMatrix,NLAMatrixBlockGather.complexWord,Matrix.transpose_apply,logicalView,Nat.add_assoc] using hi

end NLAIndividualAllocatedDirectionsExecution
end
