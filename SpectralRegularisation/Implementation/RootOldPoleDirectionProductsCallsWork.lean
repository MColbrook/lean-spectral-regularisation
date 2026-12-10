module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsSSAWork
public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsGeometryWork

@[expose] public section

/-! Attributed actual transpose and matrix-vector calls. Every cache,
prefix/high/REAL8 frame and exact vector meaning is kept explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsCalls
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLARootOldPoleDirectionProductsCache NLARootOldPoleDirectionProductsState
open scoped Matrix

structure MatrixVectorResult (matrix vector output : ℕ) (original initial final : MachineState) : Prop where
  cache : Cache original final
  frame : Frame (original.indices 31)
    (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0) initial final
  memory : ∀ a,a < output ∨ output+2*original.indices 0 ≤ a → final.memory a=initial.memory a
  words : readVector (original.indices 0) final.memory output=
    readMatrix initial.memory matrix (original.indices 0) *ᵥ readVector (original.indices 0) initial.memory vector

theorem matrixVector_correct (matrix vector output : ℕ) (original initial : MachineState)
    (hCache : Cache original initial)
    (hN : initial.indices 47000=original.indices 0) (hOne : initial.indices 47001=1)
    (hM : initial.indices 47002=matrix) (hV : initial.indices 47003=vector) (hO : initial.indices 47004=output)
    (hMS : matrix+2*(original.indices 0*original.indices 0) ≤ output)
    (hVS : vector+2*original.indices 0 ≤ output) (hLower : original.indices 31 ≤ output)
    (hUpper : output+2*original.indices 0 ≤ original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0) :
    ∃ final,execute NLAOrdinaryRectangularProductProgram.matrixProgram
        (NLAOrdinaryRectangularProductProgram.clock 1 (original.indices 0)) {initial with pc:=0}=some final ∧
      Halted NLAOrdinaryRectangularProductProgram.matrixProgram final ∧
      MatrixVectorResult matrix vector output original initial final := by
  obtain ⟨final,he,hh,_,_,_,_,_,hWords,hMemory,hIndices,hReals⟩:=
    columnProgram_correct (original.indices 0) matrix vector output {initial with pc:=0}
      rfl hN hOne hM hV hO hMS hVS
  have hc : Cache original final:=hCache.transfer (by
    intro i hi;exact hIndices i (by have hb:=protected_bound i hi;omega))
  have hf : Frame (original.indices 31)
      (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0) initial final := by
    have h : Frame (original.indices 31)
        (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0)
        {initial with pc:=0} final := by
      apply Frame.of_kernel hLower hUpper hMemory
      · intro i hi;exact hIndices i (by unfold StableIndex at hi;omega)
      · exact hReals
    exact ⟨h.memory,h.indices,h.reals⟩
  exact ⟨final,he,hh,⟨hc,hf,hMemory,hWords⟩⟩

structure TransposeResult (original initial final : MachineState) : Prop where
  cache : Cache original final
  frame : Frame (original.indices 31)
    (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0) initial final
  memory : ∀ a,a < original.indices 31 ∨ original.indices 31+2*(original.indices 0*original.indices 0) ≤ a →
    final.memory a=initial.memory a
  matrix : readMatrix final.memory (original.indices 31) (original.indices 0)=
    (readMatrix initial.memory (original.indices 91089) (original.indices 0)).transpose

theorem transpose_correct (original initial : MachineState) (hn : 1 ≤ original.indices 0)
    (hCache : Cache original initial)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs (original.indices 0) (original.indices 0)
      (original.indices 91089) (original.indices 31) {initial with pc:=0})
    (hSpan : original.indices 91089+2*(original.indices 0*original.indices 0) ≤ original.indices 31) :
    ∃ ticks final,execute NLAOrdinaryRectangularTransposeProgram.transposeProgram ticks {initial with pc:=0}=some final ∧
      Halted NLAOrdinaryRectangularTransposeProgram.transposeProgram final ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (original.indices 0) (original.indices 0) ∧
      TransposeResult original initial final := by
  have hSeparate : NLARootSeedColumnTransposeExact.DisjointSpan (original.indices 0) (original.indices 0)
      (original.indices 91089) (original.indices 31) :=
    Or.inr ⟨by simpa only [Nat.mul_assoc] using hSpan,hn⟩
  obtain ⟨ticks,final,he,hh,_,ht,_,_,_,_,hWords,hMemory,hIndices,hReals⟩:=
    NLARootSeedColumnTransposeExact.transposeProgram_correct (original.indices 0) (original.indices 0)
      (original.indices 91089) (original.indices 31) hSeparate {initial with pc:=0} rfl hInput
  have hc : Cache original final:=hCache.transfer (by
    intro i hi;exact hIndices i (by have hb:=protected_bound i hi;omega))
  have hm : ∀ a,a < original.indices 31 ∨ original.indices 31+2*(original.indices 0*original.indices 0) ≤ a →
      final.memory a=initial.memory a := by
    intro a ha
    exact hMemory a (by simpa only [Nat.mul_assoc] using ha)
  have hf : Frame (original.indices 31)
      (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0) initial final := by
    apply Frame.of_kernel (le_refl _) (Nat.le_add_right _ (4*original.indices 0)) hm
    · intro i hi;exact hIndices i (by unfold StableIndex at hi;omega)
    · intro i hi;exact hReals i (by omega)
  exact ⟨ticks,final,he,hh,ht,⟨hc,hf,hm,
    NLARootOldPoleDirectionProductsGeometry.matrix_transpose _ _ _ _ _ hWords⟩⟩

end NLARootOldPoleDirectionProductsCalls
end
