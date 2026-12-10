module

public import SpectralRegularisation.Implementation.RootBatchWidenGramHeaderWork
public import SpectralRegularisation.Implementation.RootBatchWidenShiftedRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
local instance(k:ℕ):Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance(c k:ℕ):Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
def gramOneTarget:=sequenceProgram startGram gramTailRows
def gramTargetPrice (m:ℕ):ℕ:=(m+1)*(19*m+62)+2
theorem widen_gram_target (a:MachineState)(pc:a.pc=0)(n m i:ℕ)(width:a.indices 187500=m)
    (target:a.indices 187516=i)(hi:i<n)(unit:a.indices 187518=1)
    (room:a.indices 187511+2*(n*(m*m))≤a.indices 187514):
    let B:=gramTargetBase (a.indices 187514) m i
    let V:=packedValue (m+1) (expandedGram a.memory (a.indices 187511) (a.indices 187512) m i)
    ∃ t f,execute gramOneTarget t a=some f ∧ Halted gramOneTarget f ∧ t≤gramTargetPrice m ∧
      RowFrame (sweepRegs 187517) realKeeps a f ∧ WordBlock a.memory f.memory B ((m+1)*(m+1)) V:=by
  intro B V
  obtain ⟨t,b,head,hh,price,zero,keep,first⟩:=start_gram a pc m i width target
  let c:={b with pc:=0}
  have src:c.indices 187511=a.indices 187511:=keep.ix _ (by decide)
  have hp:c.indices 187512=a.indices 187512:=keep.ix _ (by decide)
  have dst:c.indices 187514=a.indices 187514:=keep.ix _ (by decide)
  obtain ⟨v,f,tail,done,time,regs,words⟩:=widen_gram_tail c rfl n m i ((keep.ix _ (by decide)).trans width)
    ((keep.ix _ (by decide)).trans target) hi zero ((keep.ix _ (by decide)).trans unit) (by rw [src,dst];exact room)
  rw [dst,src,hp] at words
  have firstV:WordBlock a.memory b.memory B (m+1) V:=first.changeValues (fun k hk=>(packed_first _ _ hk _).symm)
  have above:a.indices 187514≤B:=by dsimp [B,gramTargetBase];omega
  have ren (r col:ℕ)(rs:r<m)(cs:col<m+1):
      expandedGram c.memory (a.indices 187511) (a.indices 187512) m i (r+1) col=
      expandedGram a.memory (a.indices 187511) (a.indices 187512) m i (r+1) col:=by
    cases col with
    | zero=>rfl
    | succ j=>
      have h0:i*m+r<n*m:=by have:=last_row_within (m:=m) hi;omega
      have h1:=last_row_within (m:=m) h0
      have h2:(i*m+r)*m+j<n*(m*m):=by rw [Nat.mul_assoc] at h1;omega
      apply read_before (fun x hx=>first.away x (Or.inl hx))
      omega
  have Vtail:WordBlock b.memory f.memory (B+2*(m+1)) (m*(m+1)) (fun q=>V ((m+1)+q)):=by
    apply words.changeValues;intro q ql
    change packedValue (m+1) _ q=packedValue (m+1) _ ((m+1)+q)
    rw [←packed_advance (m+1) q (by omega)]
    unfold packedValue
    apply ren
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ql
    · exact Nat.mod_lt _ (by omega)
  have all:=firstV.append Vtail
  rw [show m+1+m*(m+1)=(m+1)*(m+1) by ring] at all
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ head hh tail,halted_sequence _ _ _ done,?_,
    ⟨fun k h=>(regs.ix k h).trans (keep.ix k h),fun k h=>(regs.re k h).trans (keep.re k h)⟩,all⟩
  · change t+1+v≤_
    unfold gramTargetPrice;rw [Nat.add_mul,one_mul];omega
end NLARootBatch.MomentEmbed
end
