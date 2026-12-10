module

public import SpectralRegularisation.Implementation.RootSeedReductionChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator

theorem outer_stage (s : MachineState) (hL : Layout s) :
    ∃(t : ℕ) (o : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute NLARootSeedHessenbergPair.outerProgram t {run captureAssignments s with pc:=0}=some o ∧
      Halted NLARootSeedHessenbergPair.outerProgram o ∧
      t ≤ 6+s.indices 0*s.indices 0*(180*s.indices 0+7*s.indices 18+231) ∧ OuterData s o pairs :=by
  let c:=run captureAssignments s
  have hc0 : c.indices 0=s.indices 0:=capture_low s 0 (by omega)
  have hcH : c.indices 15=s.indices 15:=capture_low s 15 (by omega)
  have hcU : c.indices 16=s.indices 16:=capture_low s 16 (by omega)
  have hcV : c.indices 17=s.indices 17:=capture_low s 17 (by omega)
  have hcB : c.indices 18=s.indices 18:=capture_low s 18 (by omega)
  have hHV : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17:=by
    have hH:=hL.hu
    have hU:=hL.uv
    omega
  obtain ⟨t,o,pairs,he,hh,ht,hCount,hF,hPrefix,hQual,hInvL,hInvR,hH,hU,hV,hBounds⟩:=
    outer_correct_fixed {c with pc:=0} hc0 rfl hL.count
      (Or.inr (by simpa only [hcH,hcU] using hL.hu))
      (Or.inr (by simpa only [hcH,hcV] using hHV))
      (Or.inr (by simpa only [hcU,hcV] using hL.uv))
  have hBaseH : o.indices 15=s.indices 15:=hF.hbase.trans hcH
  have hBaseU : o.indices 16=s.indices 16:=hF.ubase.trans hcU
  have hBaseV : o.indices 17=s.indices 17:=hF.vbase.trans hcV
  rw [NLARootSeedClipKrylov.matrixWords_agree] at hPrefix
  have hHess:=prefix_upperHessenberg _ hPrefix
  rw [NLARootSeedClipKrylov.matrixWords_agree,NLARootSeedClipKrylov.matrixWords_agree] at hH hU hV
  refine ⟨t,o,pairs,he,hh,by simpa only [hcB] using ht,?_⟩
  constructor
  · exact ((capture_cache s).pc_transfer 0).preserved (fun i hi => hF.indices i (by unfold cacheIndex at hi;omega))
  · exact hCount
  · simpa only [hBaseH] using hHess
  · simpa only [transformedH,hBaseH,hcH,c,run_memory] using hH
  · simpa only [hBaseU,hcU,c,run_memory] using hU
  · simpa only [hBaseV,hcV,c,run_memory] using hV
  · simpa only [hcB] using hQual
  · exact hInvL
  · exact hInvR
  · simpa only [hcB] using hBounds
  · intro addr hH' hU' hV'
    exact (hF.outside addr (by simpa only [hcH] using hH')
      (by simpa only [hcU] using hU') (by simpa only [hcV] using hV')).trans
      (congrFun (run_memory captureAssignments s) addr)
  · intro i hi
    exact (hF.indices i (by omega)).trans (capture_high s i hi)
  · intro r hr
    exact (hF.reals r hr).trans (congrFun (run_reals captureAssignments s) r)

end NLARootSeedReductionMachine
end
