module

public import SpectralRegularisation.Implementation.AdjugateVectorStageWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorStage
open NLAStridedRowCopyData NLAStridedRowCopyExecution

theorem configured_copy (b next finish k output row col flag rows cols ss ds source target : ℕ)
 (xs : List Assignment) (hx : xs∈[columnAssignments,rowAssignments,returnAssignments])
 (hb : b<11) (hn : next<11)
 (hBlock : block b=call b next (program xs))
 (hCopyBlock : block next=call next finish rowCopyKernel)
 (s : MachineState) (hp : s.pc=address b) (hc : Cached k output row col flag s)
 (hReady : let a:=run xs {s with pc:=0}
  a.indices 0=rows ∧ a.indices 1=cols ∧ a.indices 2=ss ∧ a.indices 3=ds ∧
  a.indices 15=source ∧ a.indices 16=target)
 (hs : cols≤ss) (hd : cols≤ds)
 (hSep : source+rows*(2*ss)≤target ∨ target+rows*(2*ds)≤source) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ t.pc=address finish ∧
 ticks≤xs.length+rows*(12*cols+16)+27 ∧
 Copied s.memory t.memory ss ds source target rows cols ∧
 Cached k output row col flag t ∧
 (∀ z,z<target ∨ target+rows*(2*ds)≤z → t.memory z=s.memory z) ∧
 (∀ i,55100 ≤ i → t.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let a:=assignmentResult b next xs s
 have hA:=assignments_execute b next xs hb hBlock s hp
 change execute vectorProgram (xs.length+1) s=some a at hA
 have hca : Cached k output row col flag a:=assignment_cached b next k output row col flag xs hx s hc
 have hr0 : a.indices 0=rows:=hReady.1
 have hr1 : a.indices 1=cols:=hReady.2.1
 have hr2 : a.indices 2=ss:=hReady.2.2.1
 have hr3 : a.indices 3=ds:=hReady.2.2.2.1
 have hr15 : a.indices 15=source:=hReady.2.2.2.2.1
 have hr16 : a.indices 16=target:=hReady.2.2.2.2.2
 obtain ⟨tt,u,he,hh,hpc,ht,hcop,h0,h1,h15,h16,hm,hi,hr⟩:=
  rowCopyProgram_correct rows cols ss ds source target {a with pc:=0} rfl hr0 hr1 hr2 hr3 hr15 hr16 hs hd hSep
 have hCall:=execute_call next finish rowCopyKernel hn hCopyBlock a u rfl tt he hh
 have hAM : a.memory=s.memory:=assignment_memory b next xs s
 have hAR : a.registers=s.registers:=assignment_reals b next xs s
 have hx' : xs∈[cacheAssignments,columnAssignments,rowAssignments,returnAssignments] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  tauto
 refine ⟨xs.length+1+(tt+1),callResult next finish u,?_,rfl,?_,?_,?_,?_,?_,?_⟩
 · rw [execute_add,hA,Option.bind_some]
   exact hCall
 · omega
 · change Copied a.memory u.memory ss ds source target rows cols at hcop
   rw [hAM] at hcop
   exact hcop
 · apply cached_transfer k output row col flag a _ hca
   intro i hi'
   exact hi i (by omega)
 · intro z hz
   change u.memory z=s.memory z
   exact (hm z hz).trans (congrArg (fun f=>f z) hAM)
 · intro i hi'
   change u.indices i=s.indices i
   exact (hi i (by omega)).trans (assignment_high b next xs hx' s i hi')
 · intro i hi'
   change u.registers i=s.registers i
   exact (hr i hi').trans (congrArg (fun f=>f i) hAR)

end NLAAdjugateVectorCopy
end
