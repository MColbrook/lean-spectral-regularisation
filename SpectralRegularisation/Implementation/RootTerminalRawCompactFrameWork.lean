module

public import SpectralRegularisation.Implementation.RootTerminalCompactExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootTerminalCompact
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootIndividualReference NLARootTerminalContinuation NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem compact_raw_frame {p : Parameters} {s : MachineState}
    (dim : s.indices 0=p.n) (sp : StoredSpans p.n s.indices) (c : LoopControls p s) :
    ∃ (t : ℕ) (f : MachineState),execute compact t {s with pc:=0}=some f ∧ Halted compact f ∧
      t≤12*compactEnd p.n+96 ∧ Layout p.n f ∧
      CopiedArrays p.n s.indices s.memory f.memory ∧ LoopControls p f ∧
      (∀ i : ℕ,9 ≤ i → f.registers i=s.registers i) ∧
      (∀ i : ℕ,32 ≤ i → i<118000 → f.indices i=s.indices i) := by
  let a:=run preparePlan {s with pc:=0}
  have ea:=program_correct preparePlan {s with pc:=0} rfl
  have pw : PlanWords p.n (s.indices 31) a.indices:=by
    have hl:=prepare_plan_words {s with pc:=0}
    change PlanWords (s.indices 0) (s.indices 31) a.indices at hl
    rwa [dim] at hl
  have high (k : ℕ) (hk : k<149000) : a.indices k=s.indices k:=prepare_keeps _ _ hk
  have sameMem : a.memory=s.memory:=run_memory _ _
  have re : a.registers=s.registers:=run_reals _ _
  have f31:=high 31 (by decide)
  have fB:=high 120001 (by decide)
  have fX:=high 120002 (by decide)
  have fW:=high 120003 (by decide)
  have fV:=high 120004 (by decide)
  have fE:=high 118000 (by decide)
  have spl : StoredSpans p.n a.indices:=by
    constructor <;> simp only [f31,fB,fX,fW,fV,fE] <;>
      first | exact sp.current | exact sp.right | exact sp.inverse | exact sp.nodes | exact sp.proxy
  have sep:=plan_conditions a.indices pw spl (high 31 (by decide))
  obtain ⟨u,b,eb,hb,cu,mem,idx,regs⟩:=copies_correct plan a a.indices (fun _ _=>rfl) sep
  have pp:=plan_words_kept pw idx
  let v:=run publishPlan {b with pc:=0}
  have ep:=program_correct publishPlan {b with pc:=0} rfl
  have ih:=execute_sequence _ _ _ _ _ _ _ eb hb ep.1
  have ih':=halted_sequence (copies plan) (program publishPlan) v ep.2.1
  have whole:=execute_sequence _ _ _ _ _ _ _ ea.1 ea.2.1 ih
  have fin:=halted_sequence (program preparePlan) (sequenceProgram (copies plan) (program publishPlan)) _ ih'
  let out:=relocateState (program preparePlan).length (relocateState (copies plan).length v)
  obtain ⟨nd,pr,x,w,la,bb,fr⟩:=publish_plan_words {b with pc:=0} p.n (s.indices 31) pp
  have layout : Layout p.n out:=⟨nd,pr,x,w,la,bb,fr⟩
  have om : out.memory=b.memory:=run_memory _ _
  have copied:=plan_contents a.indices pw spl (high 31 (by decide)) a.memory
  have data : CopiedArrays p.n s.indices s.memory out.memory:=by
    rw [om,mem,←sameMem]
    rcases copied with ⟨de,dx,dw,dv,db⟩
    simp only [fE,fX,fW,fV,fB] at de dx dw dv db
    exact ⟨de,dx,dw,dv,db⟩
  have real (k : ℕ) (hk : 9≤k) : out.registers k=s.registers k:=
    (congrFun (run_reals publishPlan {b with pc:=0}) k).trans ((regs k hk).trans (congrFun re k))
  have lvl : out.indices 91010=p.L:=by
    have keep : v.indices 91010=b.indices 91010:=by
      apply run_index_outside publishPlan {b with pc:=0} 91010
      simp [publishPlan,destination]
    exact keep.trans ((idx 91010 (by decide)).trans ((high 91010 (by decide)).trans c.level))
  have frame (i : ℕ) (lo : 32 ≤ i) (hi : i<118000) : out.indices i=s.indices i:=by
    have untouched : v.indices i=b.indices i:=by
      apply run_index_outside publishPlan {b with pc:=0} i
      simp [publishPlan,destination];omega
    exact untouched.trans ((idx i lo).trans (high i (by omega)))
  refine ⟨_,out,whole,fin,?_,layout,data,⟨(real _ (by decide)).trans c.delta,(real _ (by decide)).trans c.radius,lvl⟩,real,frame⟩
  have bound:=cu.trans (clock_plan pw)
  change 14+1+(u+1+7)≤_
  omega
#print axioms compact_raw_frame
end NLARootTerminalCompact
end
