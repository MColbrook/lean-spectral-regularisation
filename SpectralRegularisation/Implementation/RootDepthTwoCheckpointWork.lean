module

public import SpectralRegularisation.Implementation.RootDepthTwoSeedWork
public import SpectralRegularisation.Implementation.RootRecursiveTerminalLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootIndividualReference
  NLARootLiteralFirstSelection NLARootRecurrentSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def seedProgram:=sequenceProgram compactSeed (sequenceProgram choose loopScanProgram)

theorem seed_checkpoint {p : Parameters} {s : MachineState} {A : CMatrix p.n} {δ : ℝ} {seedCode : Program}
    (history : Result p.n A δ seedCode p s) (normA : ‖A‖≤1) :
    ∃ (t : ℕ) (g : MachineState) (r : ℝ) (rad : RadiusAt p r) (base : CMatrix p.n),
      execute seedProgram t {s with pc:=0}=some g ∧ Halted seedProgram g ∧
      t≤seedInitCost p.n p.L+200*(p.L+1)+10 ∧ TerminalSeed (terminal p r rad) A base ∧
      PricedCheckpoint (terminal p r rad) base 0 {g with pc:=0} := by
  have cr : LoopControls p s:=⟨history.saved_delta.trans history.parameter_delta.symm,
    history.parameter_radius.symm,history.parameter_L.symm⟩
  obtain ⟨t,a,runa,ha,ca,lay,view,c⟩:=compact_seed history cr
  obtain ⟨h,z,runz,hz,cz,rad,frm⟩:=choose_correct p {a with pc:=0} rfl lay.dimension c.level c.delta
  let q:=terminal p (z.registers 106180) rad
  let base:=matrix p.n s 120001
  have fr : RadiusFrame a z := ⟨frm.memory,frm.indices,frm.delta,frm.depth,frm.m,frm.saved_m⟩
  obtain ⟨mat,sp,fit,se,lg,params⟩:=depth_two_seed history normA view lay c rad fr
  obtain ⟨u,raw,w,runw,hw,cw,growth,scan,cc⟩:=priced_loop_scan se lg mat sp fit params
  let g:=relocateState compactSeed.length (relocateState choose.length w)
  have inner:=execute_sequence _ _ _ _ _ _ _ runz hz runw
  have ih:=halted_sequence choose loopScanProgram _ hw
  have ex:=execute_sequence _ _ _ _ _ _ _ runa ha inner
  have done:=halted_sequence compactSeed (sequenceProgram choose loopScanProgram) _ ih
  have f : Frame z {g with pc:=0}:=⟨scan.frame.old_memory,scan.frame.grows,scan.frame.ports⟩
  have sc : LoopScan q z raw {g with pc:=0}:=⟨scan.dimension,scan.raw_dimension,scan.raw_bad,
    scan.threshold,scan.spans,scan.right_inverse,scan.left_inverse,scan.injective,
    scan.scores,scan.score_norm,scan.energies,f⟩
  have dim := (fr.layout lay).front
  rw [dim] at growth
  refine ⟨_,g,_,rad,base,ex,done,?_,se,⟨⟨z,raw,_,0,mat,lg,fit,sc,cc.delta,cc.radius,cc.level⟩,growth⟩⟩
  change u≤scanCostCap p.n p.L at cw
  unfold seedInitCost
  omega

#print axioms seed_checkpoint
end NLARootDepthTwo
end
