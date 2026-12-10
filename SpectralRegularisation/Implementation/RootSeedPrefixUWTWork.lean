module

public import SpectralRegularisation.Implementation.RootSeedPrefixFWork

@[expose] public section

/-! Execute physical GS/U/W/T from the actual computed F and its derived
independence/eigenvector certificate. Every execution input is discharged
from the earlier coefficient/target/F stages. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixUWT
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLARootSeedPrefixTargetData NLARootSeedPhysicalGramVector NLAMatrixMemoryRefinement
  NLARootSeedTriangularCertificate NLARootSeedPrefixEigenvectors NLARootSeedKrylovWordBridge
open scoped Matrix.Norms.L2Operator

theorem real_norm_bound (a b delta : ℝ) (hu : delta ≤ 1)
    (hb : b ≤ 2+delta/512) (ha : a ≤ (100/99)*b) : a ≤ 3 := by nlinarith

structure Result (q R : ℕ) (initial coefficient final : MachineState) : Prop
    extends NLARootSeedPrefixCoefficientTarget.Result q R initial coefficient final where
  u_span : final.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31
  w_span : final.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31
  t_span : final.indices 91065+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31
  wu : W (initial.indices 0) final*U (initial.indices 0) final=1
  uw : U (initial.indices 0) final*W (initial.indices 0) final=1
  norm_u : ‖U (initial.indices 0) final‖ ≤ 1
  norm_w : ‖W (initial.indices 0) final‖ ≤ 128/127
  conjugation : readMatrix final.memory (final.indices 34) (initial.indices 0)=
    U (initial.indices 0) final*T (initial.indices 0) final*W (initial.indices 0) final
  norm_t : ‖T (initial.indices 0) final‖ ≤ 3
  upper : (T (initial.indices 0) final).IsUpperTriangular
  diagonal : ∀ j : Fin (initial.indices 0),T (initial.indices 0) final j j=
    readComplex final.memory (final.indices 91051) j

theorem frame_uwt (n source output : ℕ) (initial final : MachineState)
    (h : NLARootSeedTriangularRestore.Result n source output initial final)
    (hn : initial.indices 0=n) (hFront : initial.indices 31=output) : Frame initial final := by
  constructor
  · intro i hi
    rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
    · subst i
      exact h.dimension.trans hn.symm
    · subst i;exact h.metadata 34 (by decide) (by decide) (by decide)
    · subst i;exact h.precision
    · exact h.metadata i hi.1 (by omega) (by omega)
    all_goals subst i;exact h.frame.indices _ (by unfold NLARootSeedTriangularState.StableIndex;decide)
  · exact h.frame.reals 90000 (by decide)
  · intro a ha
    exact h.frame.memory a (Or.inl (by omega))
  · exact h.frontier_advance

theorem uwt_correct (q R : ℕ) (initial coefficient input : MachineState)
    (hu : initial.registers 89 ≤ 1) (h : NLARootSeedPrefixF.Result q R initial coefficient input) :
    ∃ ticks final,execute NLARootSeedTriangularProgram.triangularProgram ticks {input with pc:=0}=some final ∧
      Halted NLARootSeedTriangularProgram.triangularProgram final ∧
      ticks ≤ 1000*(initial.indices 0+1)^3 ∧ Result q R initial coefficient final := by
  let n := initial.indices 0
  have hCount : input.indices 0=n := h.target.dimension.trans h.coefficient_output.count
  have hHSpan : input.indices 34+2*(n*n) ≤ input.indices 91070 := by
    have hs := h.target.h_end
    simpa only [hCount,h.live_frontier] using hs
  obtain ⟨ticks,final,he,hh,_,hClock,hPhysical⟩ := NLARootSeedTriangularRoot.triangularProgram_correct
    n (input.indices 91060) (input.indices 91070) {input with pc:=0} rfl hCount rfl rfl
      h.f_span hHSpan (by rw [h.live_frontier]) h.independent
  have hFrame0 := frame_uwt n _ _ {input with pc:=0} final hPhysical hCount h.live_frontier
  have hFrame : Frame input final := ⟨hFrame0.indices,hFrame0.delta,hFrame0.memory_prefix,hFrame0.frontier⟩
  have hFinal := h.toResult.transfer hFrame
  have hCert := basis_certificate n _ _ {input with pc:=0} final hPhysical
  have hEigenCert := eigenvector_certificate n _ _ {input with pc:=0} final hPhysical
    (fun j : Fin n => readComplex input.memory (input.indices 91051) j) h.independent h.eigenvectors
  have hMatrix : readMatrix final.memory (input.indices 34) n=readMatrix input.memory (input.indices 34) n := by
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (input.indices 31) _ _
    · simpa only [h.live_frontier] using hHSpan
    · exact hFrame.memory_prefix
  have hError : ‖readMatrix input.memory (input.indices 34) n-
      matrixWords n (coefficient.indices 16) coefficient.memory‖ ≤ initial.registers 89/512 := by
    rw [readMatrix_eq_matrixWords]
    have hh := NLARootSeedPrefixTargetData.matrix_error_resize (coefficient.indices 0) n _ _
      h.coefficient_output.count input.memory coefficient.memory (coefficient.registers 89/512) h.target.row_error
    rw [h.coefficient_output.reals 89 (by decide)] at hh
    exact hh
  have hHNorm : ‖readMatrix input.memory (input.indices 34) n‖ ≤ 2+initial.registers 89/512 := by
    calc
      _=‖(readMatrix input.memory (input.indices 34) n-matrixWords n (coefficient.indices 16) coefficient.memory)+
          matrixWords n (coefficient.indices 16) coefficient.memory‖ := by congr 1;abel
      _≤‖readMatrix input.memory (input.indices 34) n-matrixWords n (coefficient.indices 16) coefficient.memory‖+
          ‖matrixWords n (coefficient.indices 16) coefficient.memory‖ := norm_add_le _ _
      _≤2+initial.registers 89/512 := by linarith only [hError,h.coefficient_norm]
  have hTNorm : ‖T n final‖ ≤ 3 := by
    have ht := hCert.2.2.2.2.2.2
    exact real_norm_bound _ _ _ hu hHNorm ht
  have hNode (j : Fin n) : readComplex final.memory (final.indices 91051) j=
      readComplex input.memory (input.indices 91051) j := by
    rw [hFrame.indices 91051 (by unfold StableIndex;omega)]
    apply word_prefix _ _ _ input.memory final.memory _ hFrame.memory_prefix j.val j.is_lt
    have hs := h.target.nodes_end
    simpa only [h.coefficient_output.count] using hs
  refine ⟨ticks,final,he,hh,hClock,⟨hFinal,?_,?_,?_,hCert.1,hCert.2.1,hCert.2.2.1,
    hCert.2.2.2.1,?_,hTNorm,hEigenCert.1,?_⟩⟩
  · rw [hPhysical.unitary_pointer,hPhysical.live_frontier];dsimp only [n];omega
  · rw [hPhysical.dual_pointer,hPhysical.live_frontier];dsimp only [n];omega
  · rw [hPhysical.triangular_pointer,hPhysical.live_frontier];dsimp only [n];omega
  · rw [hFrame.indices 34 (by unfold StableIndex;omega),hMatrix]
    exact hCert.2.2.2.2.2.1
  · intro j
    rw [hNode j]
    exact hEigenCert.2 j

end NLARootSeedPrefixUWT
end
