module

public import SpectralRegularisation.Implementation.RootSeedReductionFinalStateWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem chain_output {s o k : MachineState} {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s) (ho : OuterData s o pairs) (hc : NLARootSeedClipKrylov.Output (clipEntryState s o) k) :
    Output s (finalState s k) pairs :=by
  obtain ⟨hfMem,hfReal,h0,h15,h16,h17,h18,h19,h20,h21,h22⟩:=final_fields s k
  have hL0:=clip_layout s {o with pc:=0} hL
  have hLC : NLARootSeedKrylovMachine.Layout (clipEntryState s o):=
    ⟨hL0.count,hL0.hk,hL0.kw,hL0.wx,hL0.xy⟩
  have hHV : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17 :=by
    have hH:=hL.hu
    have hU:=hL.uv
    omega
  have hUK : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 19 :=by
    have hU:=hL.uv
    have hV:=hL.vk
    omega
  have hH : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) k.memory=
      NLARootSeedClipping.clippedH
        (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) o.memory) (o.registers 88) :=hc.hmatrix
  have hB : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) k.memory=
      NLARootSeedKrylov.krylovMatrix (NLARootSeedClipping.clippedH
        (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) o.memory) (o.registers 88)) :=hc.basis
  have hVec : ∀row : Fin (s.indices 0), NLAPolynomialDegree.readComplex k.memory (s.indices 21) row.val=
      NLARootSeedKrylov.krylovVector (NLARootSeedClipping.clippedH
        (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) o.memory) (o.registers 88)) (s.indices 0) row :=hc.vector
  rw [ho.hmatrix,ho.reals 88 (by omega)] at hH hB hVec
  have hHFinal : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) (finalState s k).memory=
      reducedH s pairs :=(congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15)) hfMem).trans hH
  have hHess : NLARootSeedKrylov.upperHessenberg (transformedH s pairs) :=by
    rw [←ho.hmatrix]
    exact ho.hessenberg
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
  · exact ho.pair_count
  · exact hHFinal
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16)) hfMem).trans
      ((hc.middle_matrix hLC (s.indices 16) hL.hu hUK).trans ho.umatrix)
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17)) hfMem).trans
      ((hc.middle_matrix hLC (s.indices 17) hHV hL.vk).trans ho.vmatrix)
  · exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19)) hfMem).trans hB
  · intro row
    exact (congrArg (fun m => NLAPolynomialDegree.readComplex m (s.indices 21) row.val) hfMem).trans (hVec row)
  · rw [hHFinal]
    exact NLARootSeedClipping.clippedH_upperHessenberg _ _ hHess
  · intro heta
    have hEta : 0 < (clipEntryState s o).registers 88 :=by
      change 0 < o.registers 88
      rw [ho.reals 88 (by omega)]
      exact heta
    rw [hfMem]
    exact hc.basis_isUnit hEta ho.hessenberg
  · exact ho.quality
  · exact ho.left_inverse
  · exact ho.right_inverse
  · exact ho.seed_bounds
  · intro addr hH' hU' hV' hK hW hX hY
    exact (congrFun hfMem addr).trans ((hc.outside addr hH' hK hW hX hY).trans (ho.outside addr hH' hU' hV'))
  · intro i hi
    exact (final_high s k i hi).trans ((hc.indices i (by omega)).trans
      ((clip_entry_high s o i hi).trans (ho.indices i hi)))
  · intro r hr
    exact (congrFun hfReal r).trans ((hc.reals r (by omega)).trans (ho.reals r hr))

end NLARootSeedReductionMachine
end
