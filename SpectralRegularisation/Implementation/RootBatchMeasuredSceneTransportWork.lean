module

public import SpectralRegularisation.Implementation.RootBatchConfiguredSelectedPanelStartupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
def sceneOutputPorts:List ℕ:=[130858,143010,176997,177000,177001,177002,177003,177004,177005,177006,177010,177011,177012,177013,177014,177015,177016,177017,177018,177019,177027,184209,184210]
theorem SelectedPanelStartup.transport_final {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n} {a b f:MachineState}
    (h:SelectedPanelStartup D z pick ids a b) (mem:f.memory=b.memory) (ix:∀ j,j∈sceneOutputPorts → f.indices j=b.indices j):
    SelectedPanelStartup D z pick ids a f:=by
  have rebook:=h.book.transport mem (ix 177004 (by decide)) (fun k hk=>ix k (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h <;> subst k <;> decide))
  refine ⟨rebook,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ix 177003 (by decide)];exact h.dim
  · intro x low;rw [mem];exact h.old x low
  · rw [ix 177011 (by decide)];exact h.src
  · intro side;cases side
    · simpa only [directionPanel,ite_true,ite_false,Bool.false_eq_true,ix 177011 (by decide),ix 177000 (by decide),ix 177001 (by decide)] using h.safe false
    · simpa only [directionPanel,ite_true,ite_false,Bool.false_eq_true,ix 177011 (by decide),ix 177000 (by decide),ix 177001 (by decide)] using h.safe true
  · intro side;cases side
    · simpa only [directionPanel,ite_true,ite_false,Bool.false_eq_true,ix 177000 (by decide),ix 177001 (by decide),ix 177027 (by decide)] using h.room false
    · simpa only [directionPanel,ite_true,ite_false,Bool.false_eq_true,ix 177000 (by decide),ix 177001 (by decide),ix 177027 (by decide)] using h.room true
  · rw [ix 177010 (by decide),ix 177011 (by decide)];exact h.queries
  · intro i;rw [ix 177010 (by decide),mem];exact h.node i
  · intro side;cases side
    · simpa only [sourcePort,ite_true,ite_false,Bool.false_eq_true,ix 177012 (by decide),ix 177013 (by decide)] using h.dir false
    · simpa only [sourcePort,ite_true,ite_false,Bool.false_eq_true,ix 177012 (by decide),ix 177013 (by decide)] using h.dir true
  · intro side;cases side
    · simpa only [sourcePort,ite_true,ite_false,Bool.false_eq_true,ix 177014 (by decide),ix 177015 (by decide)] using h.count false
    · simpa only [sourcePort,ite_true,ite_false,Bool.false_eq_true,ix 177014 (by decide),ix 177015 (by decide)] using h.count true
  · intro side;cases side
    · simpa only [sourcePort,ite_true,ite_false,Bool.false_eq_true,ix 177018 (by decide),ix 177019 (by decide),ix 177011 (by decide)] using h.cap false
    · simpa only [sourcePort,ite_true,ite_false,Bool.false_eq_true,ix 177018 (by decide),ix 177019 (by decide),ix 177011 (by decide)] using h.cap true
  · rw [ix 177005 (by decide)];exact h.leftOffset
  · rw [ix 177006 (by decide)];exact h.rightOffset
  · rw [ix 177001 (by decide),ix 177002 (by decide)];exact h.leftPanel
  · rw [ix 177000 (by decide),ix 177002 (by decide)];exact h.rightPanel
  · rw [ix 143010 (by decide)];exact h.ordinal
  · rw [ix 176997 (by decide)];exact h.one
  · change f.indices 130858=f.indices 177019
    rw [ix 130858 (by decide),ix 177019 (by decide)];exact h.source
  · change panelOffset (f.indices 177001) n m≤f.indices 177000
    rw [ix 177001 (by decide),ix 177000 (by decide)];exact h.order
  · rw [ix 177011 (by decide),ix 177002 (by decide)];exact h.before
end NLARootBatch.Packed
end
