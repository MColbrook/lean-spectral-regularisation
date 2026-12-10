module

public import SpectralRegularisation.Implementation.RootBatchQRSingleDigitWork
public import SpectralRegularisation.Implementation.RootBatchQRPrefixMemoryWork
public import SpectralRegularisation.Implementation.RootBatchGroupScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
def qrDigitScan (adj : Bool):=code 178010 178000 178001 (qrSingleDigit adj)
def rawShift (a : MachineState) (i : ℕ):=a.memory (a.indices 178002+i)+a.registers 178010
def qrTerm (a : MachineState) (adj : Bool) (i : ℕ) :=rawShift a i*(if adj then a.registers 178010 else a.registers 178018*a.registers 178011^i)
def qrChange (a : MachineState) (adj : Bool) (i : ℕ):=rawShift a i*a.registers (updateWeight adj)
structure DigitProgress (a s : MachineState) (adj : Bool) (j : ℕ) : Prop where
  ports : ∀ k,k<178020 → k≠178010 → s.indices k=a.indices k
  constants : ∀ k,k<178016 → s.registers k=a.registers k
  words : s.memory=addBlockPrefix a.memory (a.indices 178004) j (qrChange a adj)
  sum : s.registers 178016=a.registers 178016+∑ i∈Finset.range j,qrTerm a adj i
  place : s.registers 178018=a.registers 178018*a.registers 178011^j

theorem next_qr_digit {a s : MachineState} {adj : Bool} {j N : ℕ} (lt : j<N)
    (ix : s.indices 178010=j) (dim : s.indices 178000=N) (one : s.indices 178001=1) (cur : DigitProgress a s adj j)
    (apart : a.indices 178002+N≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178002) :
    ∃ t f,execute (qrDigitScan adj) t {s with pc:=1}=some f ∧ t≤11 ∧
      (qrDigitScan adj)[f.pc]?=some (.indexAdd 178010 178010 178001 0) ∧ f.indices 178010=j ∧
      f.indices 178000=N ∧ f.indices 178001=1 ∧ DigitProgress a (countedLoopBump f 178010 178001 0) adj (j+1) :=by
  let c:={s with pc:=0}
  obtain ⟨g,run,hg,mem,acc,pow,indices,regs⟩:=qr_single_digit adj c rfl
  obtain ⟨go,stop⟩:=kernel_execute 178010 178000 178001 (qrSingleDigit adj) {s with pc:=1} g rfl 11 run hg
  have src:=cur.ports 178002 (by decide) (by decide)
  have dst:=cur.ports 178004 (by decide) (by decide)
  have dest : qrDest c=a.indices 178004+j:=by change s.indices 178004+s.indices 178010=_;rw [dst,ix]
  have hword : c.memory (qrDest c)=a.memory (a.indices 178004+j):=by
    rw [dest];change s.memory _=_;rw [cur.words];apply add_block_before;right;rfl
  have get : qrRead c=rawShift a j:=by
    change s.memory (s.indices 178002+s.indices 178010)+s.registers 178010=_
    rw [ix,src,cur.constants _ (by decide),cur.words,add_block_before _ _ _ _ _ (by rcases apart with l|r <;> omega)];rfl
  have cw : c.registers (updateWeight adj)=a.registers (updateWeight adj):=cur.constants _ (by cases adj <;> decide)
  have mul : qrRead c*c.registers (appendWeight adj)=qrTerm a adj j:=by
    rw [get];unfold qrTerm;congr 1
    cases adj
    · exact cur.place
    · exact cur.constants _ (by decide)
  have target : g.memory=addBlockPrefix a.memory (a.indices 178004) (j+1) (qrChange a adj):=by
    rw [mem,hword,dest,get,cw];change Function.update s.memory _ _=_;rw [cur.words];exact add_block_step _ _ _ _
  refine ⟨_,_,go,le_rfl,stop,(indices _ (by decide)).trans ix,(indices _ (by decide)).trans dim,(indices _ (by decide)).trans one,⟨?_,?_,target,?_,?_⟩⟩
  · intro k hk kn;simpa [countedLoopBump,relocateState,Function.update_of_ne kn] using (indices k hk).trans (cur.ports k hk kn)
  · intro k hk;exact (regs k hk).trans (cur.constants k hk)
  · change g.registers 178016=_;rw [acc,mul,show c.registers 178016=_ from cur.sum,Finset.sum_range_succ];ring
  · change g.registers 178018=_;rw [pow,show c.registers 178018=_ from cur.place,show c.registers 178011=_ from cur.constants _ (by decide),pow_succ];ring
end NLARootBatch.Packed
end
