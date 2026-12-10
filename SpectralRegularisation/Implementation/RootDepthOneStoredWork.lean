module

public import SpectralRegularisation.Implementation.RootDepthOneRadiusWork
public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork
public import SpectralRegularisation.Implementation.RootDepthTwoSeedWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootIndividualReference
  NLARootLiteralFirstSelection NLARootRecurrentSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def seedProgram:=sequenceProgram compactSeed (sequenceProgram choose thresholdProgram)

theorem retarget_seed {p : Parameters} {r : ℝ} (a : RadiusAt p r) {s : MachineState}
    {A base : CMatrix p.n} (mat : Materialized p base 0 s) (sp : StoredSpans p.n s.indices)
    (fit : InstalledNorms p s) (seed : TerminalSeed p A base)
    (ledger : TerminalLedger p base 0 ⟨physicalB p.n s,physicalE p.n s⟩) :
    StoredRound (retarget p r a) A base 0 s := by
  refine ⟨?_,?_,⟨base,0,?_⟩,sp,?_⟩
  · cases seed;constructor <;> assumption
  · cases ledger;constructor <;> assumption
  · cases mat;constructor <;> assumption
  · cases fit;constructor <;> assumption

theorem seed_stored {p : Parameters} {s : MachineState} {A : CMatrix p.n} {δ : ℝ} {seedCode : Program}
    (history : Result p.n A δ seedCode p s) (normA : ‖A‖≤1) (large : 2^20≤p.n) :
    ∃ (t : ℕ) (g : MachineState) (r : ℝ) (rad : RadiusAt p r) (base : CMatrix p.n),
      execute seedProgram t {s with pc:=0}=some g ∧ Halted seedProgram g ∧
      t≤4*squareWords p.n+12*compactEnd p.n+10000*(p.n+1)+200*(p.L+1)+129 ∧
      StoredRound (retarget p r rad) A base 0 g ∧ RoundControls (retarget p r rad) g ∧
      Layout p.n g ∧ g.indices 107800=1 := by
  have cr : LoopControls p s:=⟨history.saved_delta.trans history.parameter_delta.symm,
    history.parameter_radius.symm,history.parameter_L.symm⟩
  obtain ⟨t,a,runa,ha,ca,lay,view,c⟩:=compact_seed history cr
  obtain ⟨h,z,runz,hz,cz,rad,frm⟩:=choose_correct p {a with pc:=0} rfl lay.dimension c.level c.delta large
  let q:=retarget p (z.registers 106180) rad
  let base:=matrix p.n s 120001
  obtain ⟨mat,sp,fit,se,lg⟩:=zero_seed_installation history normA lay view
  have st : StoredRound q A base 0 a:=retarget_seed rad mat sp fit se lg
  obtain ⟨f,ef,hf,mem,radius,threshold0,allowance,idx,realregs⟩:=
    threshold_correct {z with pc:=0} rfl rad.positive frm.zero frm.two
  let g:=relocateState compactSeed.length (relocateState choose.length f)
  have frozen (i : ℕ) (hi : i∈[0,31,91010,118000,120001,120002,120003,120004]) : g.indices i=a.indices i := by
    change f.indices i=a.indices i
    exact (idx i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)).trans (frm.port i hi)
  have old : g.memory=a.memory:=mem.trans frm.memory
  have located : Layout p.n g:=
    ⟨(frozen _ (by decide)).trans lay.dimension,(frozen _ (by decide)).trans lay.proxy,
    (frozen _ (by decide)).trans lay.right,(frozen _ (by decide)).trans lay.inverse,
    (frozen _ (by decide)).trans lay.nodes,(frozen _ (by decide)).trans lay.current,
    (frozen _ (by decide)).trans lay.front⟩
  have finalStored : StoredRound q A base 0 g:=by
    apply stored_round_frame st old
    intro i hi
    apply frozen i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    omega
  have qCap : ¬p.n<1048576:=by omega
  have zn : z.indices 0=p.n:=(frm.port _ (by decide)).trans lay.dimension
  have th : f.registers 114001=Q q:=by
    change f.registers 114001=(if z.indices 107800<2 then (2:ℝ)^25*(z.indices 0:ℝ)/z.registers 106180 else (2:ℝ)^12/z.registers 106180) at threshold0
    rw [threshold0,frm.depth,if_pos (by decide),zn]
    change (2:ℝ)^25*(p.n:ℝ)/z.registers 106180=32*((2:ℝ)^20*(p.n:ℝ)/z.registers 106180)
    ring
  have aa : f.indices 114004=paperM p.n 1:=by
    change f.indices 114004=(if z.indices 107800<2 then z.indices 107700 else 0) at allowance
    rw [allowance,frm.depth,if_pos (by decide),frm.m]
  have ctrl : RoundControls q g:=by
    refine ⟨(frozen _ (by decide)).trans c.level,realregs 106180 (by decide) (by decide) (Or.inl (by decide)),
      (realregs 90000 (by decide) (by decide) (Or.inl (by decide))).trans (frm.delta.trans c.delta),radius,?_,?_⟩
    · change f.registers 114001=if p.n<1048576 then Qterm q else Q q
      simpa [qCap] using th
    · change f.indices 114004=if p.n<1048576 then 0 else paperM p.n 1
      simpa [qCap] using aa
  have inner:=execute_sequence _ _ _ _ _ _ _ runz hz ef
  have ih:=halted_sequence choose thresholdProgram _ hf
  have ex:=execute_sequence _ _ _ _ _ _ _ runa ha inner
  have done:=halted_sequence compactSeed (sequenceProgram choose thresholdProgram) _ ih
  refine ⟨_,g,_,rad,base,ex,done,by omega,finalStored,ctrl,located,?_⟩
  exact (idx 107800 (by decide)).trans frm.depth

#print axioms retarget_seed
#print axioms seed_stored
end NLARootDepthOne
end
