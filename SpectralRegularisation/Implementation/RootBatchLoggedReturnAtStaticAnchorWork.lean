module

public import SpectralRegularisation.Implementation.RootBatchRecurrentCommittedHeaderWork
public import SpectralRegularisation.Implementation.RootBatchSingleRankWorkspaceResetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Log
open NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem LoggedReference.after_anchor_reset {p:Parameters}{k bank:ℕ}{X W:CMatrix p.n}{v:Fin p.n→ℂ}{s b:MachineState}
    (h:LoggedReference p k bank X W v s)(mem:b.memory=s.memory)(ports:∀i∈growingReferencePorts,b.indices i=s.indices i)
    (space:recordBase p.n bank (k+1)≤b.indices 31)(nl:s.indices 131141+2*p.n≤b.indices 31)
    (xl:s.indices 130803+2*p.n≤b.indices 31)(yl:s.indices 130804+2*p.n≤b.indices 31)
    (xx:s.indices 120002+2*p.n*p.n≤b.indices 31)(ww:s.indices 120003+2*p.n*p.n≤b.indices 31):
    LoggedReference p k bank X W v b:=by
  have px:=ports 120002 (by decide)
  have pw:=ports 120003 (by decide)
  have pn:=ports 131141 (by decide)
  refine ⟨(ports _ (by decide)).trans h.dim,(ports _ (by decide)).trans h.n0,(ports _ (by decide)).trans h.count,
    (ports _ (by decide)).trans h.records,(ports _ (by decide)).trans h.precision,space,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pn];exact nl
  · rw [ports 130803 (by decide)];exact xl
  · rw [ports 130804 (by decide)];exact yl
  · rw [px];exact xx
  · rw [pw];exact ww
  · rw [mem,px];exact h.xview
  · rw [mem,pw];exact h.wview
  · rw [mem,pn];exact h.nodes
  · rw [ports 120004 (by decide),pn];exact h.original
theorem logged_run_at_batch_anchor {p:Parameters}{k bank:ℕ}{X W:CMatrix p.n}{v:Fin p.n→ℂ}
    {a b:MachineState}{body:Program}{t:ℕ}(run:execute body t {a with pc:=0}=some b)(done:Halted body b)
    (old:LoggedReference p k bank X W v b)(bases:BasesBeforeLog p.n bank b)
    (room:recordBase p.n bank (k+1)≤a.indices 194050)(x:b.indices 130803+2*p.n≤a.indices 194050)(y:b.indices 130804+2*p.n≤a.indices 194050):
    ∃f,execute (resetAfterAccepted body) (t+10) {a with pc:=0}=some f ∧ Halted (resetAfterAccepted body) f ∧
      f.indices 194050=a.indices 194050 ∧ f.indices 31=a.indices 194050 ∧ f.memory=b.memory ∧
      LoggedReference p k bank X W v f ∧ BasesBeforeLog p.n bank f:=by
  obtain ⟨f,ex,hf,end0,anchor,mem,idx,_⟩:=reset_after_accepted_run run done
  have keep(i:ℕ)(hi:i∈growingReferencePorts):f.indices i=b.indices i:=by
    simp only [growingReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hi
    apply idx <;> omega
  have bl:bank≤a.indices 194050:=by unfold recordBase at room;omega
  have nxt:=old.after_anchor_reset mem keep (end0.symm ▸ room) (end0.symm ▸ bases.nodes.trans bl)
    (end0.symm ▸ x) (end0.symm ▸ y) (end0.symm ▸ bases.right.trans bl) (end0.symm ▸ bases.left.trans bl)
  refine ⟨f,ex,hf,anchor,end0,mem,nxt,⟨?_,?_,?_⟩⟩
  · rw [keep 120002 (by decide)];exact bases.right
  · rw [keep 120003 (by decide)];exact bases.left
  · rw [keep 131141 (by decide)];exact bases.nodes
end NLARootBatch.Log.Pack
end
