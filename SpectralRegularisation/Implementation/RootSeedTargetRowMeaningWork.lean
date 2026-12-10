module

public import SpectralRegularisation.Implementation.RootSeedTargetRowAdvanceWork
public import SpectralRegularisation.Implementation.RootSeedTargetRowSharpWork

@[expose] public section

/-! Meaning after publication of the actual row-update frontier. This
abstract state transfer keeps matrix norm instances independent of the
concrete finite SSA implementation used by the final execution proof. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowMeaning
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootSeedTargetProductProgram
  NLARootSeedTargetRowRetained NLARootSeedPoleAssignment NLARootSeedRowInterpolation
open scoped Matrix.Norms.L2Operator

theorem assigned_dimension_transfer (m n input output : ℕ) (hmn : m=n)
    (memory : ℕ → ℝ) (hm : 0 < m) (hn : 0 < n) (target : ℂ[X])
    (h : matrixWords m output memory=assignedRowMatrix (matrixWords m input memory) hm
      (correctionRow (matrixWords m input memory) target)) :
    matrixWords n output memory=assignedRowMatrix (matrixWords n input memory) hn
      (correctionRow (matrixWords n input memory) target) := by
  cases hmn
  exact h

structure Result (initial final : MachineState) : Prop where
  target : NLARootSeedTargetPoleExecution.Result initial final
  h_end : final.indices 34+2*(final.indices 0*final.indices 0) ≤ final.indices 31
  f_end : final.indices 91050+2*(final.indices 0+1) ≤ final.indices 31
  frontier : final.indices 31=final.indices 35
  assigned : matrixWords (final.indices 0) (final.indices 34) final.memory=
    assignedRowMatrix (matrixWords (final.indices 0) (final.indices 16) final.memory)
      (lt_of_lt_of_le (by decide : 0 < 2) target.coefficient_data.dimension)
      (correctionRow (matrixWords (final.indices 0) (final.indices 16) final.memory) (targetPolynomial final))
  charpoly : (matrixWords (final.indices 0) (final.indices 34) final.memory).charpoly=targetPolynomial final
  row_error : ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-
      matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ initial.registers 89/512

theorem post_row_result {source current rowFinal final : MachineState}
    (hData : CoefficientData source) (h : NLARootSeedTargetPoleExecution.Result source current)
    (hRow : Output current rowFinal) (hf : Frame current final)
    (hm : final.memory=rowFinal.memory) (hu : final.indices 34=rowFinal.indices 34)
    (hSpan : final.indices 34+2*(final.indices 0*final.indices 0) ≤ final.indices 31)
    (hFrontier : final.indices 31=final.indices 35)
    (H : CMatrix (source.indices 0)) (hH : NLARootSeedKrylov.upperHessenberg H) (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords (source.indices 0) (source.indices 16) source.memory=
      NLARootSeedClipping.clippedH H (source.registers 89/128))
    (hd : 0 < source.registers 89) (hSmall : source.registers 89 ≤ 1) : Result source final := by
  have ht := target_result h hf
  have h0 : final.indices 0=current.indices 0 := hf.indices 0 (by left;rfl)
  have h16 : final.indices 16=current.indices 16 := hf.indices 16 (by unfold StableIndex;omega)
  have hNodes : current.indices 91051+2*current.indices 0 ≤ current.indices 31 := by
    rw [h.dimension]
    exact h.nodes_end
  have hPoly := target_polynomial hf hNodes
  have hTargetWords (j : ℕ) (hj : j ≤ current.indices 0) :
      readComplex current.memory (current.indices 91050) j=(targetPolynomial current).coeff j :=
    h.coefficients j (by rw [h.dimension] at hj;exact hj)
  have hAssigned := NLARootSeedTargetRowSharp.assigned_matrix hRow h.coefficient_data
    (targetPolynomial current) hTargetWords
  have hCharpoly := hRow.charpoly_meaning
    (matrixWords (current.indices 0) (current.indices 16) current.memory)
    (targetPolynomial current) (lt_of_lt_of_le (by decide : 0 < 2) h.coefficient_data.dimension) rfl
    (fun j hj => h.coefficient_data.meaning.1 j (le_of_lt hj))
    (fun j hj => hTargetWords j (le_of_lt hj)) h.coefficient_data.meaning.2.2.2
    h.coefficient_data.meaning.2.1 h.monic (h.degree.trans h.dimension.symm)
  have hBefore : matrixWords (current.indices 0) (current.indices 16) final.memory=
      matrixWords (current.indices 0) (current.indices 16) current.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ (current.indices 31) current final h.coefficient_data.h_end
      (fun x hx => hf.memory_prefix x (by unfold differenceBase;omega))
  have hOriginal : matrixWords (current.indices 0) (final.indices 16) final.memory=
      matrixWords (current.indices 0) (current.indices 16) current.memory := by
    rw [h16]
    exact hBefore
  have hSource : matrixWords (current.indices 0) (current.indices 16) current.memory=
      matrixWords (current.indices 0) (source.indices 16) source.memory := by
    rw [h.metadata 16 (by decide) (by decide)]
    apply NLARootSeedInverseMachine.matrix_below _ _ (source.indices 31) source current
    · simpa only [h.dimension] using hData.h_end
    · exact h.memory_prefix
  have hError := NLARootSeedTargetRowSharp.computed_error_512 hData h hRow H hH hNorm hStored hd hSmall
  have hBoundary : differenceBase current ≤ final.indices 31 := by
    have hs := hSpan
    rw [h0,hu,hRow.updated] at hs
    have hOrder := intermediate_order current
    omega
  have hFEnd : final.indices 91050+2*(final.indices 0+1) ≤ final.indices 31 := by
    rw [hf.indices 91050 (by unfold StableIndex;omega),h0]
    exact (h.coefficient_data.layout.sources_before_difference).2.2.2.trans hBoundary
  refine ⟨ht,hSpan,hFEnd,hFrontier,?_,?_,?_⟩
  · have ha : matrixWords (current.indices 0) (final.indices 34) final.memory=
        assignedRowMatrix (matrixWords (current.indices 0) (final.indices 16) final.memory)
          (lt_of_lt_of_le (by decide : 0 < 2) h.coefficient_data.dimension)
          (correctionRow (matrixWords (current.indices 0) (final.indices 16) final.memory) (targetPolynomial final)) := by
      rw [hOriginal,hu,hm,hPoly]
      exact hAssigned
    exact assigned_dimension_transfer _ _ _ _ h0.symm final.memory _ _ (targetPolynomial final) ha
  · rw [h0,hu,hm,hPoly]
    exact hCharpoly
  · rw [←h.dimension,hu,hm,←hSource]
    exact hError

theorem result_pc_transfer {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by
  refine ⟨NLARootSeedComputedTargetBudget.target_pc h.target pc,h.h_end,h.f_end,h.frontier,?_,h.charpoly,h.row_error⟩
  exact h.assigned

end NLARootSeedTargetRowMeaning
end
