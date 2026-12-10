module

public import SpectralRegularisation.Implementation.RootSeedInitializedFinalWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem chain_output {s a r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s) (hA : ArrayData s a)
    (hR : NLARootSeedReductionMachine.Output (reductionEntryState s a) r pairs) :
    Output s (finalState s r) pairs :=by
  obtain ⟨hfMem,hfReal,h0,h15,h16,h17,h18,h19,h20,h21,h22⟩:=final_fields s r
  have hEta : (preparedState s a).registers 88=s.registers 89/128:=prepared_eta hA
  have hReduced : NLARootSeedReductionMachine.reducedH (reductionEntryState s a) pairs=
      reducedH s pairs :=by
    change NLARootSeedClipping.clippedH
      (NLARootSeedHessenbergPair.traceLeft pairs*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16)
          a.memory*
        NLARootSeedHessenbergPair.traceRight pairs) ((preparedState s a).registers 88)=_
    rw [hA.hmatrix,hEta]
    rfl
  have hU : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) r.memory=
      NLARootSeedHessenbergPair.traceLeft pairs :=by
    have h:=hR.umatrix
    change NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) r.memory=
      NLARootSeedHessenbergPair.traceLeft pairs*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17)
          a.memory at h
    rw [hA.umatrix,mul_one] at h
    exact h
  have hV : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) r.memory=
      NLARootSeedHessenbergPair.traceRight pairs :=by
    have h:=hR.vmatrix
    change NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) r.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18)
          a.memory*NLARootSeedHessenbergPair.traceRight pairs at h
    rw [hA.vmatrix,one_mul] at h
    exact h
  have hUF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17)
      (finalState s r).memory=NLARootSeedHessenbergPair.traceLeft pairs :=
    (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17)) hfMem).trans hU
  have hVF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18)
      (finalState s r).memory=NLARootSeedHessenbergPair.traceRight pairs :=
    (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18)) hfMem).trans hV
  have hBounds:=hR.seed_bounds hA.precision
  constructor
  · exact h0
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact hR.pair_count
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16)) hfMem).trans
      (hR.hmatrix.trans hReduced)
  · exact hUF
  · exact hVF
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19)) hfMem).trans
      (hR.basis.trans (congrArg NLARootSeedKrylov.krylovMatrix hReduced))
  · intro row
    exact (congrArg (fun m => NLAPolynomialDegree.readComplex m (s.indices 21) row.val) hfMem).trans
      ((hR.vector row).trans
        (congrArg (fun H => NLARootSeedKrylov.krylovVector H (s.indices 0) row) hReduced))
  · rw [hfMem]
    exact hR.hessenberg
  · intro hDelta
    have hPos : 0 < (preparedState s a).registers 88 :=by
      rw [hEta]
      exact div_pos hDelta (by norm_num)
    rw [hfMem]
    exact hR.basis_isUnit hPos
  · rw [hUF,hVF]
    exact hR.left_inverse
  · rw [hVF,hUF]
    exact hR.right_inverse
  · rw [hUF]
    exact hBounds.1
  · rw [hVF]
    exact hBounds.2
  · exact chain_input hL hA hR
  · exact (congrFun hfReal 88).trans ((hR.reals 88 (by decide)).trans hEta)
  · exact chain_outside hA hR
  · intro i hi
    exact (final_high s r i hi).trans ((hR.indices i (by omega)).trans
      ((prepared_high s a i hi).trans (hA.indices i hi)))
  · intro q hq
    exact (congrFun hfReal q).trans ((hR.reals q (by omega)).trans
      (((prepared_fields s a).2.2.2 q hq).trans (hA.reals q hq)))

theorem Output.clipping_error {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output s f pairs) (hDelta : 0 ≤ s.registers 89) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory-
      NLARootSeedHessenbergPair.traceLeft pairs*inputMatrix s*
        NLARootSeedHessenbergPair.traceRight pairs‖ ≤ s.registers 89/64 :=by
  rw [h.hmatrix]
  have hq:=NLARootSeedClipping.clippedH_correction_norm_le
    (NLARootSeedHessenbergPair.traceLeft pairs*inputMatrix s*
      NLARootSeedHessenbergPair.traceRight pairs) (s.registers 89/128)
    (div_nonneg hDelta (by norm_num))
  simpa only [reducedH,show 2*(s.registers 89/128)=s.registers 89/64 by ring] using hq

theorem Output.reduced_norm_lt_two {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output s f pairs) (hA : ‖inputMatrix s‖ ≤ 1)
    (hDelta : 0 < s.registers 89) (hSmall : s.registers 89 < 1/2) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory‖ < 2 :=by
  have hLeft : ‖NLARootSeedHessenbergPair.traceLeft pairs‖ ≤ 1 :=by
    rw [←h.umatrix];exact h.left_norm
  have hRight : ‖NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99 :=by
    rw [←h.vmatrix];exact h.right_norm
  have hNorm : ‖NLARootSeedHessenbergPair.traceLeft pairs*inputMatrix s*
      NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99 :=by
    calc
      _ ≤ (‖NLARootSeedHessenbergPair.traceLeft pairs‖*‖inputMatrix s‖)*
          ‖NLARootSeedHessenbergPair.traceRight pairs‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1:ℝ)*1*(100/99) :=by gcongr
      _=(100:ℝ)/99 :=by ring
  rw [h.hmatrix]
  exact NLARootSeedClipping.clippedH_norm_lt_two _ _
    (le_of_lt (div_pos hDelta (by norm_num))) (by linarith) hNorm

end NLARootSeedInitializedMachine
end
