module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateKernelFramesWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateMeaningWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateGeometryWork

@[expose] public section

/-! Ordinary input words and the actual computed buffer views. Input spans
are used only to transport the retained old prefix, never as value or
successful-execution oracles. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateData
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAPolynomialDegree NLAIndividualMatrixVector
  NLAIndividualComplexRankOneUpdateState NLAIndividualComplexRankOneUpdateCode
  NLAIndividualComplexRankOneUpdateMeaning NLAIndividualComplexRankOneUpdateGeometry

def inputB (initial : MachineState) : CMatrix (initial.indices 0) :=
  readMatrix initial.memory (initial.indices 111001) (initial.indices 0)
def inputU (initial : MachineState) : Fin (initial.indices 0)→ℂ :=
  readVector (initial.indices 0) initial.memory (initial.indices 111002)
def inputRow (initial : MachineState) : Fin (initial.indices 0)→ℂ :=
  readVector (initial.indices 0) initial.memory (initial.indices 111003)
def inputScalar (initial : MachineState) : ℂ :=
  readComplex initial.memory (initial.indices 111004) 0
def inputOuter (initial : MachineState) : CMatrix (initial.indices 0) :=
  Matrix.of (fun i j=>inputU initial i*inputRow initial j)

theorem end_eq_final (q R : ℕ) (initial : MachineState) :
    endPointer q R (initial.indices 0) (initial.indices 31)=finalBase q R initial :=
  (final_expanded q R initial).symm

theorem pointers_as_bases {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) :
    current.indices 111010=initial.indices 31 ∧ current.indices 111011=fillBase q R initial ∧
      current.indices 111012=scaledBase q R initial ∧ current.indices 111013=outputBase q R initial ∧
      current.indices 111016=finalBase q R initial := by
  obtain ⟨hP,hFill,hScaled,hOutput,hEnd,hNext⟩:=h.pointers
  exact ⟨hP,hFill,hScaled,hOutput,hEnd.trans (end_eq_final q R initial)⟩

theorem scalar_next {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) : current.indices 111040=current.indices 111004+1 := by
  rw [h.input 111004 (by simp)]
  exact h.pointers.2.2.2.2.2

theorem retained_matrix {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current)
    (hSpan : initial.indices 111001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix current.memory (current.indices 111001) (initial.indices 0)=inputB initial := by
  rw [h.parameters.input 111001 (by simp)]
  exact NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hSpan
    (fun a ha=>h.memory a (Or.inl ha))

theorem retained_u {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current)
    (hSpan : initial.indices 111002+2*initial.indices 0 ≤ initial.indices 31) :
    readVector (initial.indices 0) current.memory (current.indices 111002)=inputU initial := by
  rw [h.parameters.input 111002 (by simp)]
  exact NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ hSpan
    (fun a ha=>h.memory a (Or.inl ha))

theorem retained_row {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current)
    (hSpan : initial.indices 111003+2*initial.indices 0 ≤ initial.indices 31) :
    readVector (initial.indices 0) current.memory (current.indices 111003)=inputRow initial := by
  rw [h.parameters.input 111003 (by simp)]
  exact NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ hSpan
    (fun a ha=>h.memory a (Or.inl ha))

theorem retained_scalar {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current)
    (hSpan : initial.indices 111004+2 ≤ initial.indices 31) :
    readComplex current.memory (current.indices 111004) 0=inputScalar initial := by
  rw [h.parameters.input 111004 (by simp)]
  exact scalar_prefix _ _ _ _ hSpan (fun a ha=>h.memory a (Or.inl ha))

end NLAIndividualComplexRankOneUpdateData
end
