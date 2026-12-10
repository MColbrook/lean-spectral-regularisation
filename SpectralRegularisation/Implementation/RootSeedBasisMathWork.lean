module

public import SpectralRegularisation.Implementation.RootSeedBasisFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem chain_output (inverseProgram : Program) {q R : ℕ} {s i j l r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s) (hD : ChainData q R s i j l r pairs) :
    Output q R s (finalState inverseProgram s r) pairs :=by
  let hI:=hD.initialized
  let hJ:=hD.conjugated
  obtain ⟨hfMem,hfReal,h0,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩:=
    final_fields inverseProgram s r
  have hHInit : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) i.memory=
      NLARootSeedInitializedMachine.reducedH s pairs :=
    hI.hmatrix.trans (captured_reducedH s pairs)
  have hUInit : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory=
      NLARootSeedHessenbergPair.traceLeft pairs:=hI.umatrix
  have hVInit : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory=
      NLARootSeedHessenbergPair.traceRight pairs:=hI.vmatrix
  have hKInit : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) i.memory=
      NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs) :=
    hI.basis.trans (congrArg NLARootSeedKrylov.krylovMatrix (captured_reducedH s pairs))
  have hHF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16)
      (finalState inverseProgram s r).memory=NLARootSeedInitializedMachine.reducedH s pairs :=
    (final_matrix inverseProgram hL hD _ (by simp)).trans (hJ.hmatrix.trans hHInit)
  have hUF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17)
      (finalState inverseProgram s r).memory=NLARootSeedHessenbergPair.traceLeft pairs :=
    (final_matrix inverseProgram hL hD _ (by simp)).trans (hJ.umatrix.trans hUInit)
  have hVF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18)
      (finalState inverseProgram s r).memory=NLARootSeedHessenbergPair.traceRight pairs :=
    (final_matrix inverseProgram hL hD _ (by simp)).trans (hJ.vmatrix.trans hVInit)
  have hKF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19)
      (finalState inverseProgram s r).memory=
      NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs) :=
    (final_matrix inverseProgram hL hD _ (by simp)).trans (hJ.kmatrix.trans hKInit)
  have hQF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20)
      (finalState inverseProgram s r).memory=NLARootSeedHessenbergPair.traceRight pairs*
      NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs) :=by
    apply (final_matrix inverseProgram hL hD _ (by simp)).trans
    have h : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) j.memory=
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory*
          NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) i.memory :=hJ.basis
    simpa only [hVInit,hKInit] using h
  have hBF : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23)
      (finalState inverseProgram s r).memory=NLARootSeedHessenbergPair.traceRight pairs*
      NLARootSeedInitializedMachine.reducedH s pairs*NLARootSeedHessenbergPair.traceLeft pairs :=by
    apply (final_matrix inverseProgram hL hD _ (by simp)).trans
    have h : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) j.memory=
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory*
          NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) i.memory*
          NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory :=hJ.perturbation
    simpa only [hVInit,hHInit,hUInit] using h
  have hInvL : NLARootSeedHessenbergPair.traceLeft pairs*
      NLARootSeedHessenbergPair.traceRight pairs=1 :=by
    have h : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory=1 :=
      hI.left_inverse
    simpa only [hUInit,hVInit] using h
  have hInvR : NLARootSeedHessenbergPair.traceRight pairs*
      NLARootSeedHessenbergPair.traceLeft pairs=1 :=by
    have h : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory=1 :=
      hI.right_inverse
    simpa only [hUInit,hVInit] using h
  have hNormL : ‖NLARootSeedHessenbergPair.traceLeft pairs‖ ≤ 1 :=by
    have h : ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) i.memory‖ ≤ 1 :=
      hI.left_norm
    simpa only [hUInit] using h
  have hNormR : ‖NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99 :=by
    have h : ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory‖ ≤ (100:ℝ)/99 :=
      hI.right_norm
    simpa only [hVInit] using h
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
  · exact h23
  · exact h24
  · exact hI.pair_count
  · exact hHF
  · exact hUF
  · exact hVF
  · exact hKF
  · exact hQF
  · exact hBF
  · rw [hfMem];exact hD.inverse_left
  · rw [hfMem];exact hD.inverse_right
  · rw [hfMem]
    apply (vector_below (s.indices 0) (s.indices 22) (s.indices 24) l r
      hL.vector_before_c.2 hD.lower).trans
    simpa only [hVInit,captured_reducedH] using hD.vector
  · rw [hHF,←hHInit]
    exact hI.hessenberg
  · exact hInvL
  · exact hInvR
  · exact hNormL
  · exact hNormR
  · exact chain_input inverseProgram hL hD
  · exact (congrFun hfReal 88).trans hD.eta
  · exact chain_outside inverseProgram hD
  · intro k hk
    exact (final_high inverseProgram s r k hk).trans (hD.indices k hk)
  · intro k hk
    exact (congrFun hfReal k).trans (hD.reals k hk)

end NLARootSeedBasisMachine
end
