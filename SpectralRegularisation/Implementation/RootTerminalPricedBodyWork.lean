module

public import SpectralRegularisation.Implementation.RootTerminalCompactExecutionWork
public import SpectralRegularisation.Implementation.RootTerminalPricedScanWork
public import SpectralRegularisation.Implementation.RootTerminalLoopExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator

structure PricedCheckpoint (p : Parameters) (base : CMatrix p.n) (j : ℕ) (s : MachineState) : Prop extends LoopCheckpoint p base j s where
  frontier : s.indices 31≤scanFrontCap p.n p.L (compactEnd p.n)

theorem priced_checkpoint_ready {p : Parameters} {base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (cp : PricedCheckpoint p base j s) : PricedCheckpoint p base j (NLARootTerminalLoop.ready s) := by
  refine ⟨loop_checkpoint_ready cp.toLoopCheckpoint,?_⟩
  simpa only [NLARootTerminalLoop.ready,Function.update_of_ne (by decide : (31:ℕ)≠6)] using cp.frontier

def pricedBody (code : Program) := sequenceProgram (NLARootPenaltyParameters.guarded code) (sequenceProgram compact loopScanProgram)

def extraRoundCost (n L : ℕ) := 12*compactEnd n+110+scanCostCap n L

theorem priced_advance_and_scan {p : Parameters} {A base B E : CMatrix p.n} {j t : ℕ} {s f : MachineState} {code : Program}
    (seed : TerminalSeed p A base) (ex : execute code t {s with pc:=0}=some f) (halt : Halted code f)
    (params : LoopControls p s) (mat : Materialized p B E f) (spans : StoredSpans p.n f.indices)
    (fit : InstalledNorms p f) (ledger : TerminalLedger p base j ⟨physicalB p.n f,physicalE p.n f⟩) :
    ∃ (v : ℕ) (g : MachineState),execute (pricedBody code) v {s with pc:=0}=some g ∧ Halted (pricedBody code) g ∧
      v≤t+extraRoundCost p.n p.L ∧ PricedCheckpoint p base j g := by
  obtain ⟨a,ea,ha,mem,hd,hr,hl,_,ix⟩:=NLARootPenaltyParameters.guarded_run code s f t ex halt
  have ap : LoopControls p a:=⟨hd.trans params.delta,hr.trans params.radius,hl.trans params.level⟩
  obtain ⟨ma,la,fa,old⟩:=equal_reference_transport mat spans fit ledger (penalty_reference_equal mem ix)
  obtain ⟨k,b,eb,hb,ck,l,m,live,well,lg,bc⟩:=compact_execution ma la fa old ap
  obtain ⟨u,r,c,ec,hc,cu,growth,scan,cc⟩:=priced_loop_scan seed lg m live well bc
  let next:=relocateState compact.length c
  have stack:=execute_sequence _ _ _ _ _ _ _ eb hb ec
  have stackH:=halted_sequence compact loopScanProgram c hc
  let out:=relocateState (NLARootPenaltyParameters.guarded code).length next
  have all:=execute_sequence _ _ _ _ _ _ _ ea ha stack
  have hh:=halted_sequence (NLARootPenaltyParameters.guarded code) (sequenceProgram compact loopScanProgram) next stackH
  have fr : Frame b out:=⟨scan.frame.old_memory,scan.frame.grows,scan.frame.ports⟩
  have kept : LoopScan p b r out:=⟨scan.dimension,scan.raw_dimension,scan.raw_bad,scan.threshold,scan.spans,
    scan.right_inverse,scan.left_inverse,scan.injective,scan.scores,scan.score_norm,scan.energies,fr⟩
  have cp : LoopCheckpoint p base j out:=⟨b,r,B,E,m,lg,well,kept,cc.delta,cc.radius,cc.level⟩
  rw [l.front] at growth
  refine ⟨_,out,all,hh,?_,cp,growth⟩
  unfold extraRoundCost
  omega
#print axioms priced_advance_and_scan
end NLARootTerminalContinuation
end

