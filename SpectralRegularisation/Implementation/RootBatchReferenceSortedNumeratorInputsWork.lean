module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralCandidate
  NLALocalIterationCandidateData NLAResolventTrueVectors
/-- Preserve the two actual factor pointers and independent ranks before a
sorted-label decoder uses its low working registers. -/
def saveNumeratorInputs : List Assignment := [.literal 181215 0,
  .add 181210 1 181215,.add 181211 2 181215,.add 181212 16 181215,.add 181213 18 181215]

/-- The persistent source ABI keeps both raw row-major rectangular factors.
The adjoint-left numerator uses S, before the cofactor product forms Sᴴ. -/
structure NumeratorInputs {n r l : ℕ} (D : SourceData n r l) (frozen : ℕ) (a : MachineState) : Prop where
  right_rank : a.indices 181210=r
  left_rank : a.indices 181211=l
  right_span : a.indices 181212+2*n*r≤frozen
  left_span : a.indices 181213+2*n*l≤frozen
  q : NLAFFTClientCauchyDenseCanonicalData.rawMatrix a.memory (a.indices 181212) n r=D.Q
  left : NLAFFTClientCauchyDenseCanonicalData.rawMatrix a.memory (a.indices 181213) n l=D.S

theorem save_numerator_inputs {n r l lambda qp fp sp query X W B : ℕ} (D : SourceData n r l)
    (a : MachineState) (pc : a.pc=0) (abi : Inputs n r l lambda qp fp sp query X W B a)
    (stored : Stored D lambda qp fp sp X W a) (live : Live n r l lambda qp fp sp query X W B) :
    ∃ f, execute (program saveNumeratorInputs) 5 a=some f ∧ Halted (program saveNumeratorInputs) f ∧
      NumeratorInputs D B f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ j, j∉[181215,181210,181211,181212,181213] → f.indices j=a.indices j) := by
  let f:=run saveNumeratorInputs a
  have ex:=program_correct saveNumeratorInputs a pc
  have q : f.indices 181212=qp := by simp [f,saveNumeratorInputs,run,applyAssignment,destination,value,abi.Q_eq]
  have lptr : f.indices 181213=sp := by simp [f,saveNumeratorInputs,run,applyAssignment,destination,value,abi.S_eq]
  have m:f.memory=a.memory:=run_memory _ _
  refine ⟨f,ex.1,ex.2.1,⟨?_,?_,by rw [q];exact live.q,by rw [lptr];exact live.leftFactor,
    by rw [q,m];exact stored.q,by rw [lptr,m];exact stored.leftFactor⟩,m,run_reals _ _,?_⟩
  · simp [f,saveNumeratorInputs,run,applyAssignment,destination,value,abi.r_eq]
  · simp [f,saveNumeratorInputs,run,applyAssignment,destination,value,abi.s_eq]
  · intro j hj
    apply run_index_outside
    intro assignment member eq
    exact hj (by simpa [saveNumeratorInputs,destination] using List.mem_map.mpr ⟨assignment,member,eq.symm⟩)
theorem NumeratorInputs.transport {n r l F : ℕ} {D : SourceData n r l} {s g : MachineState}
    (src : NumeratorInputs D F s) (mem : ∀ x, x<F → g.memory x=s.memory x)
    (ports : ∀ k,k∈[181210,181211,181212,181213] → g.indices k=s.indices k) :
    NumeratorInputs D F g := by
  have qp:=ports 181212 (by decide)
  have sp:=ports 181213 (by decide)
  refine ⟨(ports _ (by decide)).trans src.right_rank,(ports _ (by decide)).trans src.left_rank,
    by rw [qp];exact src.right_span,by rw [sp];exact src.left_span,?_,?_⟩
  · rw [qp];exact (NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem src.right_span).trans src.q
  · rw [sp];exact (NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem src.left_span).trans src.left
end NLARootBatch.ReferenceTransport
end
