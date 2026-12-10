module


public import SpectralRegularisation.Implementation.RootAssemblyGridTallyWork
public import SpectralRegularisation.Implementation.RootAssemblyGridPickWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyGridTest

def measured (col : Bool) (s : MachineState) :=
  scorePrefix col s.memory (s.indices 16) (s.registers 8) (s.registers 9) (s.indices 11)

def roundProgram (col : Bool) := sequenceProgram (sequenceProgram initCode (tally col)) (pickCode col)

structure Round (col : Bool) (s f : MachineState) : Prop where
  best : f.registers 13=if measured col s<s.registers 12 then s.registers (candidate col) else s.registers 13
  next : f.registers (candidate col)=s.registers (candidate col)+s.registers 14
  reals : ∀ j,6≤j → j≠13 → j≠candidate col → f.registers j=s.registers j
  count : f.indices 20=s.indices 20+1
  indices : ∀ j,j≠10 → j≠15 → j≠20 → f.indices j=s.indices j
  mem : f.memory=s.memory

theorem round_run (col : Bool) (s : MachineState) (one : s.indices 14=1) :
    ∃ t f,execute (roundProgram col) t {s with pc:=0}=some f ∧ Halted (roundProgram col) f ∧
      t≤19*s.indices 11+10 ∧ Round col s f := by
  let z:=initState s
  have ez:=init_run s
  obtain ⟨t,f,et,ht,ct,c⟩:=tally_run col z (s.indices 16) (s.indices 11)
    (by simp [z,initState]) (by simp [z,initState]) (by simp [z,initState,one]) (by simp [z,initState])
  have e1:=execute_sequence initCode (tally col) {s with pc:=0} z f 3 t ez.1 ez.2 et
  have h1:=halted_sequence initCode (tally col) f ht
  obtain ⟨u,ep,hp,cu⟩:=pick_run col f
  have e2:=execute_sequence (sequenceProgram initCode (tally col)) (pickCode col) {s with pc:=0} _
    (pickState col f) (3+1+t) u e1 h1 ep
  have r (j : ℕ) (hj : 6≤j) : f.registers j=s.registers j := by
    rw [c.reals _ hj];simp [z,initState,show j≠0 by omega]
  have ix (j : ℕ) (a : j≠10) (b : j≠15) : f.indices j=s.indices j := by
    rw [c.indices _ a b];simp [z,initState,a,b]
  have v : f.registers 0=measured col s := by simpa [measured,z,initState] using c.value
  have ca : 6≤candidate col := by cases col <;> decide
  obtain ⟨best,nxt,reals,idx,idxs,mem⟩:=pick_values col f
  refine ⟨3+1+t+1+u,_,e2,halted_sequence _ _ _ hp,by omega,?_,?_,?_,?_,?_,?_⟩
  · change (pickState col f).registers 13=_
    rw [best,v,r 12 (by decide),r _ ca,r 13 (by decide)]
  · exact nxt.trans (by rw [r _ ca,r 14 (by decide)])
  · intro j h a b;exact (reals j a b).trans (r j h)
  · exact idx.trans (by rw [ix 20 (by decide) (by decide),ix 14 (by decide) (by decide),one])
  · intro j a b d;exact (idxs j d).trans (ix j a b)
  · exact mem.trans c.mem

end NLARootAssemblyGridSelect
end
