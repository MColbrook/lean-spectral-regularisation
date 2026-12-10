module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadListedOrdinalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentConstruction
def fieldReadArgs(b off:ℕ):List Assignment:=[.literal 192304 off,.add 185240 b 192304]
def fieldReadEnd(dst:ℕ):List Assignment:=[.literal 192304 0,.add dst 185241 192304]
def readNaturalField (b off dst:ℕ):Program:=sequenceProgram (program (fieldReadArgs b off))
  (sequenceProgram momentReadNatural (program (fieldReadEnd dst)))
theorem read_natural_field (b off dst v:ℕ) (port:b≠192304) (a:MachineState) (pc:a.pc=0) (word:a.memory (a.indices b+off)=(v:ℝ)):
    ∃ t f,execute (readNaturalField b off dst) t a=some f ∧ Halted (readNaturalField b off dst) f ∧
      t≤20+11*Nat.clog 2 (v+1) ∧ f.indices dst=v ∧ f.memory=a.memory ∧
      (∀ j,5≤j → j∉[185240,185241,185242,192304,dst] → f.indices j=a.indices j) ∧ ∀ j,4≤j → f.registers j=a.registers j:=by
  obtain ⟨pre,hp,_⟩:=program_correct (fieldReadArgs b off) a pc
  let c:={run (fieldReadArgs b off) a with pc:=0}
  have ad:c.indices 185240=a.indices b+off:=by simp [c,fieldReadArgs,run,applyAssignment,destination,value,Function.update_apply,port]
  have cm:c.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,rd,hf,tc,val,fm,fi,fr⟩:=moment_read_natural c rfl v (by rw [ad,cm];exact word)
  let e:={f with pc:=0}
  obtain ⟨final,ht,_⟩:=program_correct (fieldReadEnd dst) e rfl
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp (execute_sequence _ _ _ _ _ _ _ rd hf final),
    halted_sequence _ _ _ (halted_sequence _ _ _ ht),?_,?_,(run_memory _ _).trans (fm.trans cm),?_,?_⟩
  · change 2+1+(t+1+2)≤_;omega
  · change (run (fieldReadEnd dst) e).indices dst=v
    simpa [fieldReadEnd,run,applyAssignment,destination,value,e] using val
  · intro j low ok;simp at ok
    have fr0:(run (fieldReadEnd dst) e).indices j=f.indices j:=by simp [e,fieldReadEnd,run,applyAssignment,destination,value,Function.update_apply,ok]
    refine fr0.trans ((fi j low (by tauto) (by tauto)).trans ?_)
    simp [c,fieldReadArgs,run,applyAssignment,destination,value,Function.update_apply,ok]
  · intro j lo;exact (congrFun (run_reals (fieldReadEnd dst) e) j).trans ((fr j lo).trans (congrFun (run_reals (fieldReadArgs b off) a) j))
end NLARootBatch.MomentGeometry
end
