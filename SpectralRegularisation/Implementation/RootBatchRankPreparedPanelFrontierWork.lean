module

public import SpectralRegularisation.Implementation.RootBatchConfiguredSelectedPanelStartupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLABalancedRecoveryStageSequence NLARootBatch.Gather
open NLARootBatch.ReferenceTransport
open scoped Matrix.Norms.L2Operator
theorem configured_panel_frontier {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n}
    {orig a:MachineState} (pc:a.pc=0) (book:StoredCofactorBook D z pick ids a) (dim:a.indices 177003=n)
    (data:∀ x,x<orig.indices 31 → a.memory x=orig.memory x) (src:orig.indices 31≤a.indices 177011)
    (cap:a.indices 177011+2≤a.indices 31) (queries:a.indices 177010+2*m≤a.indices 177011)
    (read:∀ i:Fin m,NLAPolynomialDegree.readComplex a.memory (a.indices 177010) i.val=z (ids i))
    (left:a.indices 177019+2*(m*s)≤a.indices 177011) (right:a.indices 177018+2*(m*r)≤a.indices 177011)
    (dirs:∀ k,k∈groupAndCachePorts → a.indices k=orig.indices k):
    ∃ f,execute configureSelectedScenes 29 a=some f ∧ Halted configureSelectedScenes f ∧ f.indices 177027=a.indices 31+rightBase n m+2*n*m ∧ SelectedPanelStartup D z pick ids orig f:=by
  obtain ⟨f,go,hf,mem,arena,ix⟩:=configure_selected_scenes a pc
  rw [dim,book.amount] at arena
  have newBook:StoredCofactorBook D z pick ids f:=book.transport mem (arena.count.trans book.amount.symm) (fun k hk=>by
    apply ix;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)
  have temp:f.indices 177011=a.indices 177011:=ix _ (by decide)
  obtain ⟨safe,room,ordered⟩:=true_direction_allocations arena cap temp
  refine ⟨f,go,hf,arena.savedTop.trans arena.frontier,⟨newBook,arena.dim,fun x hx=>(congrFun mem x).trans (data x hx),temp.symm ▸ src,safe,room,?_,?_,?_,?_,?_,arena.lo,arena.ro,?_,?_,
    arena.slot,arena.one,arena.leftPanel,ordered,?_⟩⟩
  · rw [ix 177010 (by decide),temp];exact queries
  · intro i;rw [mem,ix 177010 (by decide)];exact read i
  · intro side;cases side
    · exact arena.rdir.trans (dirs _ (by decide))
    · exact arena.ldir.trans (dirs _ (by decide))
  · intro side;cases side
    · exact arena.rn.trans (dirs _ (by decide))
    · exact arena.ln.trans (dirs _ (by decide))
  · intro side;cases side
    · change f.indices 177018+2*(m*r)≤f.indices 177011;rw [temp,ix 177018 (by decide)];exact right
    · change f.indices 177019+2*(m*s)≤f.indices 177011;rw [temp,ix 177019 (by decide)];exact left
  · rw [arena.base];exact arena.left
  · rw [arena.base];exact arena.right
  · rw [temp,arena.base];omega
end NLARootBatch.Packed
end
