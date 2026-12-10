module

public import SpectralRegularisation.Implementation.RootRecursiveTerminalLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyGapPackingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1350000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector NLARootReferenceContinuation
  NLARootInstalledReturnAnalysis NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator BigOperators

/-- The quantities consumed by the next actual parent. The terminal ledger
also proves the stronger third-tolerance perturbation estimate. -/
structure TerminalFactors (p:Parameters) (A:CMatrix p.n) (o:Output p.n):Prop where
  perturbation_lt_third:‖o.perturbation‖<p.delta/3
  projector_sum:(∑ i,‖basisProjector o.eigenbasis o.inverseEigenbasis i‖)≤8*Qterm p*Real.sqrt p.n
  inverse_pair_gap:∀ i j:Fin p.n,i≠j → 1/‖o.eigenvalues i-o.eigenvalues j‖≤Qterm p
  inverse_spectral_gap:1/spectralGap (A+o.perturbation)≤Qterm p

theorem terminal_factors_from_zero {p:Parameters} (A B X W:CMatrix p.n) (v:Fin p.n→ℂ) {r:MachineState}
    (dimension:r.indices 0=p.n) (threshold:r.registers 114001=Qterm p)
    (close:‖B-A‖<p.delta/3) (bounded:‖B‖≤2) (wx:W*X=1) (diag:B=X*diagonal v*W) (inj:Function.Injective v)
    (score:∀ i:Fin p.n,NLAIndividualReferenceSelector.score r i=(‖basisProjector X W i‖/NLASpectralBounds.nearestGap v i)^2)
    (zero:NLAIndividualReferenceSelector.badCount r=0):TerminalFactors p A ⟨B-A,v,X,W⟩:=by
  let q:=Qterm p
  let σ:=NLASpectralBounds.nearestGap v
  have hr:=p.radius_positive
  have hq:0≤q:=by dsimp [q,Qterm];positivity
  have nodes (i:Fin p.n):‖v i‖≤2:=by
    have root:=(isRoot_of_diagonalization_iff B X W v wx diag _).mpr ⟨i,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ root).trans bounded
  have gem (i:Fin p.n):=NLASpectralBounds.nearestGap_positive_attained_minimum v inj i (NLASpectralBounds.fin_has_other_index p.order i)
  have cap (i:Fin p.n):‖basisProjector X W i‖≤q*σ i:=by
    have pass:=bad_zero_all r zero i (by rw [dimension];exact i.isLt)
    rw [score i,threshold] at pass
    exact (div_le_iff₀ (gem i).1).mp ((sq_le_sq₀ (div_nonneg (norm_nonneg _) (gem i).1.le) hq).mp pass)
  have four (i:Fin p.n):σ i≤4:=by
    obtain ⟨k,_,hit⟩:=(gem i).2.1
    change NLASpectralBounds.nearestGap v i≤4
    rw [hit]
    exact (norm_sub_le _ _).trans (by linarith only [nodes i,nodes k])
  have pair (i j:Fin p.n) (ne:i≠j):σ i≤dist (v i) (v j):=by
    rw [dist_eq_norm];exact (gem i).2.2 j ne.symm
  have packing:=NLARootAssemblyGapPacking.gap_packing (n:=p.n) le_rfl v σ (fun i=>(gem i).1.le) four nodes pair
  have mass:(∑ i,‖basisProjector X W i‖)≤8*q*Real.sqrt p.n:=calc
    _ ≤ ∑ i,q*σ i:=Finset.sum_le_sum (fun i _=>cap i)
    _ = q*∑ i,σ i:=by rw [Finset.mul_sum]
    _ ≤ _:=by linarith only [mul_le_mul_of_nonneg_left packing.2.1 hq]
  have sep (i j:Fin p.n) (ne:i≠j):1/‖v i-v j‖≤q:=by
    apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))).mpr
    exact (one_le_basisProjector_norm X W wx i).trans ((cap i).trans (mul_le_mul_of_nonneg_left ((gem i).2.2 j ne.symm) hq))
  obtain ⟨_,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum p.order B X W v wx diag inj
  refine ⟨close,mass,sep,?_⟩
  change 1/spectralGap (A+(B-A))≤q
  rw [show A+(B-A)=B by abel,eq]
  exact sep i j ne

theorem loop_terminal_factors {p:Parameters} {A base trial proxy:CMatrix p.n} {j:ℕ} {b r s:MachineState}
    (seed:TerminalSeed p A base) (ledger:TerminalLedger p base j ⟨physicalB p.n b,physicalE p.n b⟩)
    (m:Materialized p trial proxy b) (h:LoopScan p b r s) (zero:s.indices 114013=0):
    TerminalFactors p A (referenceOutput p.n A s):=by
  obtain ⟨_,close,bounded,_,_⟩:=terminal_ledger_window seed ledger
  have good:=terminal_factors_from_zero A (physicalB p.n b) (physicalX p.n b) (physicalW p.n b)
    (physicalValues p.n b) h.raw_dimension h.threshold close bounded.le m.left_inverse m.diagonalization m.injective h.scores (h.raw_bad.symm.trans zero)
  obtain ⟨bb,_,xx,ww,vv⟩:=read_after_selector h.frame h.spans
  simpa only [referenceOutput,bb,xx,ww,vv] using good

theorem checkpoint_terminal_factors {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s:MachineState} (body:Program)
    (seed:TerminalSeed p A base) (h:LoopCheckpoint p base k s) (zero:s.indices 114013=0):
    TerminalFactors p A (referenceOutput p.n A (NLARootTerminalLoop.exitState body s)):=by
  obtain ⟨b,r,B,E,m,ledger,fit,scan,c⟩:=(loop_checkpoint_ready h).witness
  have zr:(NLARootTerminalLoop.ready s).indices 114013=0:=by simpa [NLARootTerminalLoop.ready,Function.update_apply] using zero
  have good:=loop_terminal_factors seed ledger m scan zr
  exact good

/-- Same fixed recursive terminal loop and measured clock as recursive_terminal_loop,
with both quantitative recursive postconditions attached to the genuine output. -/
theorem recursive_terminal_loop_factors {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    {p:Parameters} {A base:CMatrix p.n} (seed:TerminalSeed p A base) (trm:¬accelerated p)
    (j:ℕ) (s:MachineState) (cp:PricedCheckpoint p base j s) (pc:s.pc=0):
    ∃ (t:ℕ) (f:MachineState),execute (NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))) t s=some f ∧
      Halted (NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))) f ∧
      (CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) ∧ TerminalFactors p A (referenceOutput p.n A f)) ∧
      t≤(T p-j)*(recursiveTerminalBudget q R be C p.n p.L+3)+2:=by
  let body:=pricedBody (loopAdvance sch be)
  have lt:=loop_checkpoint_bound seed cp.toLoopCheckpoint
  exact NLARootTerminalLoop.bounded_execution body (T p) (recursiveTerminalBudget q R be C p.n p.L) (PricedCheckpoint p base)
    (fun v=>CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A v) ∧ TerminalFactors p A (referenceOutput p.n A v))
    (fun k u h=>loop_checkpoint_bound seed h.toLoopCheckpoint)
    (fun k u h z=>⟨loop_checkpoint_done_terminal body seed h.toLoopCheckpoint z,checkpoint_terminal_factors body seed h.toLoopCheckpoint z⟩)
    (recursive_terminal_body sch hq be adopt seed trm) (T p-j) j s (by omega) pc cp
end NLARootTerminalContinuation
end
