module

public import SpectralRegularisation.Implementation.RootAssemblyRRowsFromDenseBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

theorem prepared_r_order_word {n:ℕ} {levels:Fin n→ℕ} {R:Bool→CMatrix n} {a f:MachineState} {t:ℕ}
    (pre:BeforeObservedR levels R a) (pc:a.pc=0)
    (ex:execute prepareObservedR t a=some f) (hh:Halted prepareObservedR f):
    f.indices 178100=n := by
  obtain ⟨setup,done,_⟩:=program_correct routeObservedR a pc
  let c:MachineState:={run routeObservedR a with pc:=0}
  have nword:c.indices 178100=n:=by simpa [c,run,routeObservedR,freezeDescriptorFloor,applyAssignment,destination,value] using pre.dim
  have ix(k:ℕ)(hne:k∉[178100,183042,183049]):c.indices k=a.indices k:=by
    change (run routeObservedR a).indices k=a.indices k
    apply run_index_outside
    intro v hv
    simp only [routeObservedR,freezeDescriptorFloor,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> simp_all [destination]
  obtain ⟨u,g,copy,hg,_,_,_,_,_,_,_,ports,_⟩:=both_r_to_row_major c rfl n nword
    (by rw [ix 178241 (by decide),ix 31 (by decide)];exact pre.sourceLive false)
    (by rw [ix 178111 (by decide),ix 31 (by decide)];exact pre.sourceLive true)
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ex (execute_sequence _ _ _ _ _ _ _ setup done copy) hh (halted_sequence _ _ _ hg)).2
  rw [same]
  exact (ports 178100 (by decide) (by decide)).trans nword
end NLARootBatch.TriangularPreparation
end
