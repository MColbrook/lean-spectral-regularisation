module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapProbeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def initHeapCursor:List Assignment:=[.literal 190360 1]
def finishHeapCursor:List Assignment:=[.sub 190360 190360 190365]
def seekCellKey:Program:=sequenceProgram (program initHeapCursor) (sequenceProgram (countedGroups heapProbe) (program finishHeapCursor))

theorem lookup_cell_key (a:MachineState) (pc:a.pc=0) (H:ℕ) (keys:ℕ→ℝ)
    (depth:a.indices 180012=H) (width:a.indices 190365=2^H)
    (table:HeapKeys H (a.indices 190362) keys a.memory) (order:Monotone keys):
    ∃ t f,execute seekCellKey t a=some f ∧ Halted seekCellKey f ∧ t≤8*H+8 ∧ f.memory=a.memory ∧
      f.indices 190360=lowerPosition keys (a.registers 190361) H 0 ∧ f.indices 190360<2^H ∧
      (∀ j,j<f.indices 190360 → keys j<a.registers 190361) ∧
      ((∃ j,j<2^H ∧ keys j=a.registers 190361) → keys (f.indices 190360)=a.registers 190361) ∧
      (∀ k,k∉heapChanges → f.indices k=a.indices k) ∧
      ∀ k,k≠190363 → f.registers k=a.registers k:=by
  obtain ⟨init,hinit,_⟩:=program_correct initHeapCursor a pc
  let s:={run initHeapCursor a with pc:=0}
  let b:=groupStart s
  have initial:HeapCursor H (a.indices 190362) keys (a.registers 190361) a 0 b:=by
    refine ⟨⟨0,by decide,?_,by simp⟩,(run_memory groupSetup s).trans (run_memory initHeapCursor a),?_,?_⟩
    · simp [b,s,groupStart,groupSetup,initHeapCursor,run,applyAssignment,destination,value]
    · intro k out
      have aa:k≠181220:=by intro eq;subst k;exact out (by decide)
      have bb:k≠183048:=by intro eq;subst k;exact out (by decide)
      have cc:k≠190360:=by intro eq;subst k;exact out (by decide)
      simp [b,s,groupStart,groupSetup,initHeapCursor,run,applyAssignment,destination,value,Function.update_apply,aa,bb,cc]
    · intro k _;exact (congrFun (run_reals groupSetup s) k).trans (congrFun (run_reals initHeapCursor a) k)
  have sd:s.indices 180012=H:=by simpa [s,initHeapCursor,run,applyAssignment,destination,value] using depth
  obtain ⟨times,last,len,hist,atEnd,data,ex,hh,charge⟩:=execute_counted_groups _ H _ _ (heap_cursor_step H keys a table) s rfl sd initial
  obtain ⟨j,jlt,node,position⟩:=data.node
  simp only [Nat.sub_self,pow_zero,mul_one,lowerPosition] at position
  let c:={countedExit heapProbe last with pc:=0}
  obtain ⟨fin,hf,_⟩:=program_correct finishHeapCursor c rfl
  let f:=run finishHeapCursor c
  have w:c.indices 190365=2^H:=(data.indexFrame _ (by decide)).trans width
  have val:f.indices 190360=j:=by
    change last.indices 190360-c.indices 190365=j
    rw [node,w];omega
  have index:f.indices 190360=lowerPosition keys (a.registers 190361) H 0:=val.trans position.symm
  have mx:=lower_position_correct keys (a.registers 190361) H 0 order
  have second:=execute_sequence _ _ _ _ _ _ _ ex hh fin
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init hinit second,halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    ?_,(run_memory finishHeapCursor c).trans data.memory,index,?_,?_,?_,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at charge
    change 1+1+(times.sum+2*H+4+1+1)≤_;omega
  · change f.indices 190360<_;rw [val];exact jlt
  · intro v hv;exact mx.1 v (Nat.zero_le _) (by rw [←index];exact hv)
  · rintro ⟨v,hv,hit⟩
    change keys (f.indices 190360)=_
    rw [index];exact (lower_position_match keys _ H 0 order ⟨v,Nat.zero_le _,by simpa using hv,hit⟩).1
  · intro k no
    have ne:k≠190360:=by intro eq;subst k;exact no (by decide)
    exact (run_index_outside finishHeapCursor c k (by intro a h eq;simp [finishHeapCursor] at h;subst a;exact ne eq)).trans (data.indexFrame _ no)
  · intro k no;exact (congrFun (run_reals finishHeapCursor c) k).trans (data.realFrame _ no)
end NLARootBatch.MomentGeometry
end
