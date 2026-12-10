module


public import SpectralRegularisation.Implementation.RootAssemblySpectrumRetainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLARootAssemblyGridOrigin NLARootAssemblyGridCompact NLARootAssemblyFirstStop NLARootLiteralFirstSelection NLARootLocalStagePotential
open NLARootAssemblyRetainedCollection

structure Matched (n:ℕ) (selected g:MachineState):Prop where
  dimension:g.indices 0=n
  cutoff:g.registers 114001=selected.registers 114001
  scores:∀ k:Fin n,g.memory (g.indices 114011+2*k.val)=scoreWord selected k
  nodes:∀ k:Fin n,old g k.val=NLARootLiteralFirstSelection.nodes n selected k

theorem match_transported {n:ℕ} (a:ℕ) (sel f finish:MachineState) (c:Carried n sel (viewpoint a f))
    (span:sel.indices 120004+2*n≤sel.indices 31) (h:Transport a f finish) (q:(viewpoint a finish).registers 114001=(viewpoint a f).registers 114001) :
    Matched n sel (configured (viewpoint a finish)):=by
  let s:=viewpoint a finish
  let g:=configured s
  obtain ⟨ds,_,_,hi,mem,_,_,real⟩:=configured_data s
  have nword:s.indices 150082=n:=(h.indices _ (by decide) (by decide)).trans c.saved
  have nd:g.indices 120004=sel.indices 120004:=(hi _ (by decide)).trans ((h.indices _ (by decide) (by decide)).trans c.nodes)
  have sc:g.indices 114011=sel.indices 114011:=(hi _ (by decide)).trans ((h.indices _ (by decide) (by decide)).trans c.scores)
  have low (j:ℕ) (hj:j<protectedEnd n sel):g.memory j=sel.memory j:=by
    rw [mem];exact (h.memory j (lt_of_lt_of_le hj c.frontier)).trans (c.protectedMemory j hj)
  have nodesEnd:sel.indices 120004+2*n≤protectedEnd n sel:=by unfold protectedEnd destBase;omega
  have scoresEnd:sel.indices 114011+2*n≤protectedEnd n sel:=by unfold protectedEnd destBase;omega
  refine ⟨ds.trans nword,real.trans (q.trans c.cutoff),?_,?_⟩
  · intro j
    rw [sc];unfold scoreWord NLAPolynomialDegree.readComplex
    exact low _ (by have lt:=j.isLt;omega)
  · intro j
    unfold old NLARootLiteralFirstSelection.nodes readComplex NLAPolynomialDegree.readComplex
    rw [nd]
    exact congrArg₂ Complex.mk (low _ (by have lt:=j.isLt;omega)) (low _ (by have lt:=j.isLt;omega))

theorem matched_count {n:ℕ} {sel g:MachineState} {A:CMatrix n} {δ:ℝ} {seed:Program} {p:Parameters}
    (res:NLARootLiteralFirstSelection.Result n A δ seed p sel) (h:Matched n sel g) :
    (kept g (g.indices 0)).length+sel.indices 114013=n:=by
  have dim:=h.dimension
  subst n
  have sc:score g=values (g.indices 0) (sel.indices 114011) sel:=funext (fun j=>h.scores j)
  unfold kept
  rw [sc,h.cutoff]
  exact NLARootAssemblySelectorCount.count res

theorem match_source_room {n d:ℕ} (a:ℕ) (sel f finish:MachineState) (c:Carried n sel (viewpoint a f))
    (span:sel.indices 120004+2*n≤sel.indices 31) (h:Transport a f finish) (cursor:(viewpoint a f).indices 31=(viewpoint a f).indices 150100+words d)
    (dword:(viewpoint a f).indices 114013=d):
    let s:=viewpoint a finish
    let dest:=base (s.indices 150082) (s.indices 114013) (s.indices 150100)
    s.indices 120004+2*s.indices 150082≤dest ∧ s.indices 114011+2*s.indices 150082≤dest ∧ (viewpoint a f).indices 31≤dest:=by
  intro s dest
  have nn:s.indices 150082=n:=(h.indices _ (by decide) (by decide)).trans c.saved
  have dd:s.indices 114013=d:=(h.indices _ (by decide) (by decide)).trans dword
  have ptr:s.indices 150100=(viewpoint a f).indices 150100:=h.indices _ (by decide) (by decide)
  have node:s.indices 120004=sel.indices 120004:=(h.indices _ (by decide) (by decide)).trans c.nodes
  have scores:s.indices 114011=sel.indices 114011:=(h.indices _ (by decide) (by decide)).trans c.scores
  have room:(viewpoint a f).indices 31≤dest:=by dsimp only [dest,base];rw [ptr,nn,dd,cursor];omega
  have endroom:protectedEnd n sel≤dest:=c.frontier.trans room
  unfold protectedEnd destBase at endroom
  rw [node,scores,nn]
  exact ⟨by omega,by omega,room⟩

end NLARootAssemblySpectrumWrite
end
