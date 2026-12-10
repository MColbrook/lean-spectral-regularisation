module

public import SpectralRegularisation.Implementation.RootSeedBasisLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem initialized_units {s i : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hI : NLARootSeedInitializedMachine.Output {run captureAssignments s with pc:=0} i pairs)
    (hDelta : 0 < s.registers 89) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory) ∧
      IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) i.memory) :=by
  have hUV : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory*
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory=1 :=
    hI.left_inverse
  have hVU : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory*
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory=1 :=
    hI.right_inverse
  constructor
  · exact ⟨⟨_,_,hVU,hUV⟩,rfl⟩
  · have hDelta' : 0 < ({run captureAssignments s with pc:=0}:MachineState).registers 89 :=by
      change 0 < (run captureAssignments s).registers 89
      rw [run_reals]
      exact hDelta
    exact hI.basis_isUnit hDelta'

theorem conjugated_unit {s i j : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hI : NLARootSeedInitializedMachine.Output {run captureAssignments s with pc:=0} i pairs)
    (hJ : NLARootSeedConjugationMachine.Output
      {conjugationState s {i with pc:=0} with pc:=0} j)
    (hDelta : 0 < s.registers 89) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) j.memory) :=by
  obtain ⟨hV,hK⟩:=initialized_units hI hDelta
  have hBasis : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) j.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) i.memory :=
    hJ.basis
  rw [hBasis]
  exact hV.mul hK

theorem vector_preserves_unit {s i j l : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s)
    (hI : NLARootSeedInitializedMachine.Output {run captureAssignments s with pc:=0} i pairs)
    (hJ : NLARootSeedConjugationMachine.Output
      {conjugationState s {i with pc:=0} with pc:=0} j)
    (hVec : NLARootSeedKrylovMachine.SpanFrame j l (s.indices 22) (s.indices 0))
    (hDelta : 0 < s.registers 89) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) l.memory) :=by
  have hEq:=NLARootSeedInitializedMachine.span_matrix (s.indices 0) (s.indices 22)
    (s.indices 0) (s.indices 20) j l hVec (hL.matrix_separate_y _ (by simp))
  rw [hEq]
  exact conjugated_unit hI hJ hDelta

end NLARootSeedBasisMachine
end
