module

public import SpectralRegularisation.Implementation.RootTerminalZeroSeedViewsWork
public import SpectralRegularisation.Implementation.RootTerminalSeedColumnsWork
public import SpectralRegularisation.Implementation.RootTerminalPricedBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootLiteralFirstSelection NLARootReferenceContinuation NLARootTerminalCompact NLARootRecurrentSelector
  NLABalancedRecoveryStageSequence NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

theorem zero_seed_installation {p : Parameters} {s f : MachineState} {A : CMatrix p.n} {δ : ℝ} {programSeed : Program}
    (h : Result p.n A δ programSeed p s) (normA : ‖A‖≤1) (lay : Layout p.n f) (views : SeedViews p.n s f) :
    let b:=matrix p.n s 120001
    Materialized p b 0 f ∧ StoredSpans p.n f.indices ∧ InstalledNorms p f ∧ TerminalSeed p A b ∧
      TerminalLedger p b 0 ⟨physicalB p.n f,physicalE p.n f⟩ := by
  intro b
  obtain ⟨seed,ledger⟩:=selected_seed_ledger h normA
  have fin : f.indices 120001+squareWords p.n=f.indices 31:=by
    rw [lay.current,lay.front];unfold compactEnd;omega
  have sp : StoredSpans p.n f.indices:=by
    refine ⟨fin.le,?_,?_,?_,?_⟩
    · rw [lay.right,lay.front];change squareWords p.n+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
    · rw [lay.inverse,lay.front];change 2*squareWords p.n+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
    · rw [lay.nodes,lay.front];change 3*squareWords p.n+vectorWords p.n≤4*squareWords p.n+vectorWords p.n;omega
    · rw [lay.proxy,lay.front];change 0+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
  have bb : physicalB p.n f=b:=views.current
  have nn : ‖physicalW p.n f‖≤2*(H p)^(32*p.n):=by
    rw [views.inverse]
    have one : (1:ℝ)≤H p:=by linarith only [h.reference.envelope.1]
    have exponent : 1≤32*p.n:=by have:=p.order;omega
    have hh : H p≤(H p)^(32*p.n):=by simpa only [pow_one] using pow_le_pow_right₀ one exponent
    have pos:=one_le_pow₀ (n:=32*p.n) one
    linarith only [h.reference.individual.2,hh,pos]
  refine ⟨⟨lay.dimension,fin,views.proxy,?_,?_,?_,?_,?_,?_,?_,?_⟩,sp,⟨?_,nn⟩,seed,?_⟩
  · rw [views.inverse,views.right];exact h.reference.inverse.2
  · rw [views.right,views.inverse];exact h.reference.inverse.1
  · rw [views.current,views.right,views.nodes,views.inverse];exact h.reference.diagonalization
  · rw [views.nodes];exact h.reference.injective
  · rw [views.current];exact h.reference.simple
  · rw [bb,sub_self];simp
  · rw [bb,sub_self];simpa [frob,frobeniusSquared] using (eta_positive p).le
  · rw [bb];linarith only [norm_nonneg b.charpoly.discr]
  · rw [views.right];exact selected_seed_columns h
  · rw [bb,views.proxy];exact ledger

def originalPricedInit:=sequenceProgram compactSeed loopScanProgram
def seedInitCost (n L : ℕ) := 4*squareWords n+12*compactEnd n+113+scanCostCap n L

theorem literal_zero_priced_checkpoint {p : Parameters} {s : MachineState} {A : CMatrix p.n} {δ : ℝ} {programSeed : Program}
    (h : Result p.n A δ programSeed p s) (normA : ‖A‖≤1) :
    ∃ (t : ℕ) (g : MachineState) (b : CMatrix p.n),
      execute originalPricedInit t {s with pc:=0}=some g ∧ Halted originalPricedInit g ∧
      t≤seedInitCost p.n p.L ∧ TerminalSeed p A b ∧ PricedCheckpoint p b 0 {g with pc:=0} := by
  have c : LoopControls p s:=⟨h.saved_delta.trans h.parameter_delta.symm,h.parameter_radius.symm,h.parameter_L.symm⟩
  obtain ⟨t,a,ea,ha,ct,lay,views,ac⟩:=compact_seed h c
  obtain ⟨m,sp,fit,seed,ledger⟩:=zero_seed_installation h normA lay views
  obtain ⟨u,r,w,ew,hw,cu,growth,scan,cc⟩:=priced_loop_scan seed ledger m sp fit ac
  let g:=relocateState compactSeed.length w
  have ex:=execute_sequence _ _ _ _ _ _ _ ea ha ew
  have halt:=halted_sequence compactSeed loopScanProgram w hw
  have fr : Frame a {g with pc:=0}:=⟨scan.frame.old_memory,scan.frame.grows,scan.frame.ports⟩
  have hs : LoopScan p a r {g with pc:=0}:=⟨scan.dimension,scan.raw_dimension,scan.raw_bad,scan.threshold,scan.spans,
    scan.right_inverse,scan.left_inverse,scan.injective,scan.scores,scan.score_norm,scan.energies,fr⟩
  rw [lay.front] at growth
  refine ⟨_,g,_,ex,halt,?_,seed,⟨⟨a,r,_,0,m,ledger,fit,hs,cc.delta,cc.radius,cc.level⟩,growth⟩⟩
  unfold seedInitCost;omega
#print axioms zero_seed_installation
#print axioms literal_zero_priced_checkpoint
end NLARootTerminalContinuation
end
