module

public import SpectralRegularisation.Implementation.RootTerminalRawScanResourcesWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSelectorDepthWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSettingsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootReferenceContinuation NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence NLALocalIterationCandidateStatisticsData
open scoped Matrix.Norms.L2Operator

def scanDepthCap (n L : ℕ) := 2048*n*L+2
def scanCostCap (n L : ℕ) := 25+1000*(n+1)^2+1000*((n+1)^2+(n+1)*(scanDepthCap n L+1))
def scanFrontCap (n L front : ℕ) := finalEnd n front+5*n+scanDepthCap n L

theorem priced_loop_scan {p : Parameters} {A base trial proxy : CMatrix p.n} {j : ℕ} {s : MachineState}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base j ⟨physicalB p.n s,physicalE p.n s⟩)
    (m : Materialized p trial proxy s) (spans : StoredSpans p.n s.indices) (fit : InstalledNorms p s)
    (params : LoopControls p s) :
    ∃ (t : ℕ) (r u : MachineState),execute loopScanProgram t {s with pc:=0}=some u ∧ Halted loopScanProgram u ∧
      t≤scanCostCap p.n p.L ∧ u.indices 31≤scanFrontCap p.n p.L (s.indices 31) ∧ LoopScan p s r u ∧ LoopControls p u := by
  let a:=loopSettingsState s
  obtain ⟨e,he,ctrl,th⟩:=loop_settings_execution params
  have ma : Materialized p trial proxy a:={m with}
  have fa : InstalledNorms p a:=⟨fit.columns,fit.inverse⟩
  have la : TerminalLedger p base j ⟨physicalB p.n a,physicalE p.n a⟩:=h
  have rad : a.registers 114000=p.radius:=by simpa [a,loopSettingsState,Function.update_apply] using params.radius
  obtain ⟨t,r,raw,run,halt,cost,radius,front,scan⟩:=loop_scan_resources ma spans th
  have dcap:=loop_selector_depth seed la ma fa scan (radius.trans rad)
  obtain ⟨b,eb,hb,mem,hd,hr,hl,_,ix⟩:=NLARootPenaltyParameters.guarded_run secondSelector a raw t run halt
  have sh:=loop_scan_protect scan mem ix
  have bc : LoopControls p b:=⟨hd.trans ctrl.delta,hr.trans ctrl.radius,hl.trans ctrl.level⟩
  have ex:=execute_sequence _ _ _ _ _ _ _ e he eb
  have hh:=halted_sequence loopSettings (NLARootPenaltyParameters.guarded secondSelector) b hb
  let v:=relocateState loopSettings.length b
  have fr : Frame s v:=⟨sh.frame.old_memory,sh.frame.grows,sh.frame.ports⟩
  have sr : LoopScan p s r v:=⟨sh.dimension,sh.raw_dimension,sh.raw_bad,sh.threshold,sh.spans,
    sh.right_inverse,sh.left_inverse,sh.injective,sh.scores,sh.score_norm,sh.energies,fr⟩
  refine ⟨_,r,v,ex,hh,?_,?_,sr,bc.delta,bc.radius,bc.level⟩
  · have hh:=Nat.mul_le_mul_left (p.n+1) (Nat.add_le_add_right dcap 1)
    have h':=Nat.mul_le_mul_left 1000 (Nat.add_le_add_left hh ((p.n+1)^2))
    unfold scanCostCap scanDepthCap
    omega
  · change b.indices 31≤_
    rw [ix 31 (by decide) (by decide) (by decide),front]
    exact Nat.add_le_add_left dcap _
#print axioms priced_loop_scan
end NLARootTerminalContinuation
end

