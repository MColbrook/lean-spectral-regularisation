module

public import SpectralRegularisation.Implementation.RootTerminalCompactExecutionWork
public import SpectralRegularisation.Implementation.MemoryZeroWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootTerminalCompact
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootIndividualReference NLARootTerminalContinuation NLARootReferenceContinuation

def zeroPrepare : List Assignment := [
  .literal 149100 0,.add 149101 0 149100,.add 118000 31 149100,.add 16 31 149100,
  .add 149102 0 0,.mul 0 149102 149101]
def zeroFinish : List Assignment := [.add 31 118000 0,.add 0 149101 149100]
def seedZero := sequenceProgram (program zeroPrepare) (sequenceProgram NLAMemoryZero.zeroProgram (program zeroFinish))

structure Zeroed (n : ℕ) (s f : MachineState) : Prop where
  dimension : f.indices 0=n
  proxy : f.indices 118000=s.indices 31
  front : f.indices 31=s.indices 31+squareWords n
  memory_before : ∀ i,i<s.indices 31 → f.memory i=s.memory i
  zero : ∀ i,i<squareWords n → f.memory (s.indices 31+i)=0
  indices : ∀ i,119000 ≤ i → i<149000 → f.indices i=s.indices i

theorem seed_zero {p : Parameters} {s : MachineState} (dim : s.indices 0=p.n) (c : LoopControls p s) :
    ∃ (t : ℕ) (f : MachineState),execute seedZero t {s with pc:=0}=some f ∧ Halted seedZero f ∧
      t≤4*squareWords p.n+15 ∧ Zeroed p.n s f ∧ LoopControls p f := by
  let a:=run zeroPrepare {s with pc:=0}
  have ea:=program_correct zeroPrepare {s with pc:=0} rfl
  have aa : a.indices 0=squareWords p.n ∧ a.indices 16=s.indices 31 ∧ a.indices 118000=s.indices 31 ∧
      a.indices 149101=p.n ∧ a.indices 149100=0:=by
    simp [a,zeroPrepare,run,applyAssignment,destination,value,squareWords,dim] <;> ring_nf <;> simp
  have keepA (i : ℕ) (hn : i≠0) (h16 : i≠16) (he : i≠118000) (hi : i<149000) : a.indices i=s.indices i:=by
    apply run_index_outside zeroPrepare {s with pc:=0} i
    simp [zeroPrepare,destination];omega
  obtain ⟨k,b,eb,hb,pc,ck,zero,outside,count,ptr,idx,regs⟩:=NLAMemoryZero.zeroProgram_correct (squareWords p.n)
    (s.indices 31) {a with pc:=0} rfl aa.1 aa.2.1
  let v:=run zeroFinish {b with pc:=0}
  have ev:=program_correct zeroFinish {b with pc:=0} rfl
  have e:=execute_sequence _ _ _ _ _ _ _ eb hb ev.1
  have eh:=halted_sequence NLAMemoryZero.zeroProgram (program zeroFinish) v ev.2.1
  have all:=execute_sequence _ _ _ _ _ _ _ ea.1 ea.2.1 e
  have stop:=halted_sequence (program zeroPrepare) (sequenceProgram NLAMemoryZero.zeroProgram (program zeroFinish)) _ eh
  let f:=relocateState (program zeroPrepare).length (relocateState NLAMemoryZero.zeroProgram.length v)
  have base : b.indices 118000=s.indices 31:=(idx 118000 (by decide)).trans aa.2.2.1
  have nd : b.indices 149101=p.n:=(idx 149101 (by decide)).trans aa.2.2.2.1
  have zz : b.indices 149100=0:=(idx 149100 (by decide)).trans aa.2.2.2.2
  have fs : f.indices 0=p.n ∧ f.indices 31=s.indices 31+squareWords p.n ∧ f.indices 118000=s.indices 31:=by
    change v.indices 0=_ ∧ v.indices 31=_ ∧ v.indices 118000=_
    simp [v,zeroFinish,run,applyAssignment,destination,value,base,nd,zz,count]
  have ix (i : ℕ) (hn : i≠0) (h16 : i≠16) (he : i≠118000) (hi : i<149000) (h4 : 4 ≤ i) (h31 : i≠31) :
      f.indices i=s.indices i:=by
    have same : v.indices i=b.indices i:=by
      apply run_index_outside zeroFinish {b with pc:=0} i
      simp [zeroFinish,destination];omega
    exact same.trans ((idx i h4).trans (keepA i hn h16 he hi))
  have ma : a.memory=s.memory:=run_memory _ _
  have mf : f.memory=b.memory:=run_memory _ _
  have ra : a.registers=s.registers:=run_reals _ _
  have rf : f.registers=b.registers:=run_reals _ _
  have real (i : ℕ) (hi : 1 ≤ i) : f.registers i=s.registers i:=
    (congrFun rf i).trans ((regs i hi).trans (congrFun ra i))
  refine ⟨_,f,all,stop,?_,⟨fs.1,fs.2.2,fs.2.1,?_,?_,?_⟩,(real _ (by decide)).trans c.delta,
    (real _ (by decide)).trans c.radius,(ix 91010 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans c.level⟩
  · change 6+1+(k+1+2)≤_;omega
  · intro j hj;rw [mf];exact (outside j (Or.inl hj)).trans (congrFun ma j)
  · intro j hj;rw [mf];exact zero j hj
  · intro j lo hi;exact ix j (by omega) (by omega) (by omega) hi (by omega) (by omega)
#print axioms seed_zero
end NLARootTerminalCompact
end
