module

public import SpectralRegularisation.Implementation.RootLiteralDepthOneEntryWork
public import SpectralRegularisation.Implementation.RootTerminalZeroSeedInstallWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 13000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator

theorem original_controls {p:Parameters} {A:CMatrix p.n} {δ:ℝ} {seed:Program} {s:MachineState}
    (r:Result p.n A δ seed p s):RoundControls p s:=by
  refine ⟨r.parameter_L.symm,r.parameter_radius.symm,r.saved_delta.trans r.parameter_delta.symm,
    r.selector_radius,r.threshold,?_⟩
  rw [r.allowed_bad,r.m_value,r.parameter_depth]

/-- All ordinary root inputs, independently of the first selector's flag,
reach a compact zero-ledger round. The guarded compaction restores all six
actual selector controls and costs precisely 22 extra instructions. -/
theorem literal_depth_zero_entry :
    ∃ (code:Program) (K:ℝ),0<K ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (t:ℕ) (f:MachineState),
        p.depth=0 ∧ p.delta=δ ∧ execute code t (initialState n A δ)=some f ∧ Halted code f ∧
        StoredRound p (cast (congrArg CMatrix dim.symm) A) base 0 f ∧ RoundControls p f ∧
        Layout p.n f ∧ (t:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+(4*squareWords n+12*compactEnd n+135:ℕ):=by
  obtain ⟨seed,first,K,_,hK,all⟩:=exists_verified_literal_first_selection
  let body:=keepRoundControls compactSeed
  refine ⟨sequenceProgram first body,K,hK,?_⟩
  intro n A δ ord normA pos half
  obtain ⟨st,_,s,p,ef,hf,res,_,_,cost⟩:=all n A δ ord pos half normA
  have dim:=res.parameter_n
  subst n
  have cc:=original_controls res
  have lc:LoopControls p s:=⟨cc.delta,cc.radius,cc.level⟩
  obtain ⟨u,a,ea,ha,cu,lay,view,_⟩:=compact_seed res lc
  obtain ⟨mat,sp,fit,se,lg⟩:=zero_seed_installation res normA lay view
  let base:=matrix p.n s 120001
  have stored:StoredRound p A base 0 a:=⟨se,lg,⟨base,0,mat⟩,sp,fit⟩
  obtain ⟨out,eo,ho,ctrl,mem,idx⟩:=keep_round_controls compactSeed s a u cc ea ha
  have so:StoredRound p A base 0 out:=stored_round_frame stored mem idx
  have lo:Layout p.n out:=⟨(idx _ (by decide)).trans lay.dimension,(idx _ (by decide)).trans lay.proxy,
    (idx _ (by decide)).trans lay.right,(idx _ (by decide)).trans lay.inverse,(idx _ (by decide)).trans lay.nodes,
    (idx _ (by decide)).trans lay.current,(idx _ (by decide)).trans lay.front⟩
  let f:=relocateState first.length out
  have storeF:StoredRound p A base 0 f:=stored_round_frame so rfl (fun _ _=>rfl)
  have controlsF:RoundControls p f:={ctrl with}
  have layoutF:Layout p.n f:={lo with}
  have ex:=execute_sequence first body (initialState p.n A δ) s out st (u+22) ef hf eo
  have hl:=halted_sequence first body out ho
  refine ⟨p,rfl,base,_,f,res.parameter_depth,res.parameter_delta,ex,hl,storeF,controlsF,layoutF,?_⟩
  have cap:u+23≤4*squareWords p.n+12*compactEnd p.n+135:=by omega
  have realCap:=(Nat.cast_le (α:=ℝ)).mpr cap
  push_cast at realCap ⊢
  linarith only [realCap,cost]
end NLARootDepthZero
end
