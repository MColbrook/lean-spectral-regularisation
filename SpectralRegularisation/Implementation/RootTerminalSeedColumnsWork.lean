module

public import SpectralRegularisation.Implementation.RootTerminalCompactGeometryWork
public import SpectralRegularisation.Implementation.RootTerminalInitialLoopLedgerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootLiteralFirstSelection NLARootReferenceContinuation NLARootTerminalCompact NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

theorem selected_seed_columns {p : Parameters} {A : CMatrix p.n} {δ : ℝ} {programSeed : Program} {s : MachineState}
    (h : Result p.n A δ programSeed p s) : ∀ i : Fin p.n,
    (8/9:ℝ)≤‖columnMatrix (matrix p.n s 120002) i‖ ∧ ‖columnMatrix (matrix p.n s 120002) i‖≤1 := by
  obtain ⟨tn,total,hh⟩:=h.history
  obtain ⟨old,v,phase,rad,thr,stats,sel0,sel,a,tp,tr,ts,tq,td,
    _,_,_,c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mem,_,_,xp,wp,_⟩:=hh
  have nr:=(NLARootSeedLiteralPrefix.literal_input_fields p.n A δ).2.1
  have nn : v.indices 0=p.n:=c.normalized.original.dimension.trans nr
  have sn : old.indices 0=p.n:=c.seed_certificate.dimension.trans nr
  have xspan:=c.normalized.normalized_spans 91088 (Or.inl rfl)
  rw [nn] at xspan
  have oldX:=NLASeedEigenvectorDirectMeaning.matrix_prefix p.n _ _ _ _ xspan mem
  have window:=c.normalization.column_window
  rw [sn] at window
  intro i
  unfold matrix
  rw [xp,oldX]
  rw [column_operator_norm_eq_euclidean]
  simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,columnMatrix] using window i

theorem selected_seed_ledger {p : Parameters} {A : CMatrix p.n} {δ : ℝ} {programSeed : Program} {s : MachineState}
    (h : Result p.n A δ programSeed p s) (normA : ‖A‖≤1) :
    let b:=matrix p.n s 120001
    TerminalSeed p A b ∧ TerminalLedger p b 0 ⟨b,0⟩ := by
  intro b
  have gap:=h.reference.node_gap
  rw [←h.parameter_delta] at gap
  have low:=NLARootOldPoleSeedDiscriminant.charpoly_discr_lower (by have:=p.order;omega : 1≤p.n)
    b _ _ _ h.reference.inverse.2 h.reference.diagonalization (p.delta/(8*(p.n:ℝ))) (by have:=p.delta_positive;positivity) gap
  have dist : ‖b-A‖<p.delta/4:=h.parameter_delta ▸ h.reference.error
  refine ⟨⟨normA,dist,low⟩,⟨?_,?_,h.reference.simple,h.reference.norm⟩⟩
  · simp [proxyError,frob,frobeniusSquared]
  · simp [potential,frobeniusSquared]
#print axioms selected_seed_columns
#print axioms selected_seed_ledger
end NLARootTerminalContinuation
end
