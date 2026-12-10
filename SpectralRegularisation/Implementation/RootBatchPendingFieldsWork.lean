module

public import SpectralRegularisation.Implementation.RootBatchPendingLayoutWork
public import SpectralRegularisation.Implementation.RootBatchCopyMeaningWork

@[expose] public section

/-! Word-level meaning of the five fields of a pending update.  The two
source coordinates are ordinary complex vectors; the two nominal output
directions are real vectors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation

structure SourcesAway (n T : ℕ) (a : MachineState) : Prop where
  actualA : a.indices 130803+2*n≤T ∨ T+6*n+2≤a.indices 130803
  actualB : a.indices 130804+2*n≤T ∨ T+6*n+2≤a.indices 130804
  nominalU : a.indices 130805+n≤T ∨ T+6*n+2≤a.indices 130805
  nominalV : a.indices 130806+n≤T ∨ T+6*n+2≤a.indices 130806

structure Packet (n T : ℕ) (a : MachineState) (mem : ℕ→ℝ) : Prop where
  scalarRe : mem T=a.registers 4
  scalarIm : mem (T+1)=a.registers 5
  actualA : ∀ j,j<2*n→mem (T+2+j)=a.memory (a.indices 130803+j)
  actualB : ∀ j,j<2*n→mem (T+2+2*n+j)=a.memory (a.indices 130804+j)
  nominalU : ∀ j,j<n→mem (T+2+4*n+j)=a.memory (a.indices 130805+j)
  nominalV : ∀ j,j<n→mem (T+2+5*n+j)=a.memory (a.indices 130806+j)
  memory : ∀ x,x<T ∨ T+6*n+2≤x→mem x=a.memory x

theorem field_bounds {n B k : ℕ} {a b : MachineState} (h : Layout n B k a b)
    (p : Copy.Ports) (hp : p∈fields) :
    recordBase n B k+2≤b.indices p.dst ∧ b.indices p.dst+b.indices p.len≤recordBase n B k+6*n+2 := by
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;>
    simp only [aPort,bPort,uPort,vPort,h.actualA,h.actualB,h.nominalU,h.nominalV,h.double,h.nword] <;> omega

theorem apart_fields {n B k : ℕ} {a b : MachineState} (h : Layout n B k a b)
    (p q : Copy.Ports) (hp : p∈fields) (hq : q∈fields) (ne : p≠q) :
    b.indices p.dst+b.indices p.len≤b.indices q.dst ∨ b.indices q.dst+b.indices q.len≤b.indices p.dst := by
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> try exact (ne rfl).elim
  all_goals simp only [aPort,bPort,uPort,vPort,h.actualA,h.actualB,h.nominalU,h.nominalV,h.double,h.nword] <;> omega

theorem sources_away {n B k : ℕ} {a b : MachineState} (h : Layout n B k a b)
    (away : SourcesAway n (recordBase n B k) a) (p : Copy.Ports) (hp : p∈fields) :
    b.indices p.src+b.indices p.len≤recordBase n B k ∨ recordBase n B k+6*n+2≤b.indices p.src := by
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · simpa only [aPort,h.double,h.src _ (by decide : 130803≤130803) (by decide : 130803≤130806)] using away.actualA
  · simpa only [bPort,h.double,h.src _ (by decide : 130803≤130804) (by decide : 130804≤130806)] using away.actualB
  · simpa only [uPort,h.nword,h.src _ (by decide : 130803≤130805) (by decide : 130805≤130806)] using away.nominalU
  · simpa only [vPort,h.nword,h.src _ (by decide : 130803≤130806) (by decide : 130806≤130806)] using away.nominalV

theorem packet_field {n B k : ℕ} {a b : MachineState}
    (h : Layout n B k a b) (away : SourcesAway n (recordBase n B k) a)
    (mem : ℕ→ℝ) (prior : ∀ x,x<recordBase n B k ∨ recordBase n B k+6*n+2≤x→mem x=a.memory x)
    (p : Copy.Ports) (pre post : List Copy.Ports) (partition : fields=pre++p::post)
    (fresh : p∉post) (j : ℕ) (jr : j<b.indices p.len) :
    Copy.images b fields mem (b.indices p.dst+j)=a.memory (b.indices p.src+j) := by
  have hp : p∈fields:=by simp [partition]
  have ad:=sources_away h away p hp
  have so : b.indices p.src+j<recordBase n B k ∨ recordBase n B k+6*n+2≤b.indices p.src+j:=by omega
  rw [partition]
  apply Eq.trans (Copy.images_field b pre post p mem j jr ?_ ?_) (prior _ so)
  · intro q hq
    have bound:=field_bounds h q (by simp [partition,hq])
    unfold Copy.outside
    omega
  · intro q hq
    have ne : p≠q:=fun eq=>fresh (eq ▸ hq)
    have dis:=apart_fields h p q hp (by simp [partition,hq]) ne
    unfold Copy.outside
    omega

end NLARootBatch.Log
end
