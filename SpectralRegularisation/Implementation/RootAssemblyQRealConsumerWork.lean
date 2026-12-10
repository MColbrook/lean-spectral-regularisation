module

public import SpectralRegularisation.Implementation.RootAssemblyQRecordTransportWork
public import SpectralRegularisation.Implementation.RootBatchWholeSelectedTargetWork
public import SpectralRegularisation.Implementation.RootBatchScheduledClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAToomStridedGather
theorem FinalQRecord.within_prefix {n b addr cap : ℕ} {mem mem' : ℕ→ℝ} {q:ℕ→ℕ} {Q:Bool→ℕ→ℕ→ℝ}
    (r:FinalQRecord n b addr cap mem q Q) (live:addr+21≤cap) (old:∀ z,z<cap → mem' z=mem z) :
    FinalQRecord n b addr cap mem' q Q := by
  apply r.transport le_rfl
  · intro o ho;exact old _ (by omega)
  · intro p j hj;exact old _ (by have :=r.columns p;omega)
  · intro p i hi;exact old _ (by have :=r.biases p;omega)

theorem final_q_word_price {n b addr cap : ℕ} {mem : ℕ→ℝ} {q:ℕ→ℕ} {Q:Bool→ℕ→ℕ→ℝ}
    (r:FinalQRecord n b addr cap mem q Q) (unused:∀ k,7≤k → q k=0) :
    (groupNaturalFields.map (fieldClock q)).sum≤15*(11*Nat.clog 2 (max cap (max n (26*b))+1)+17) := by
  apply directory_clock_le;intro x _
  have c₀:=r.columns false;have c₁:=r.columns true
  have b₀:=r.biases false;have b₁:=r.biases true
  change q 3+n≤cap at c₀;change q 4+n≤cap at c₁;change q 5+n≤cap at b₀;change q 6+n≤cap at b₁
  have w0:=r.width;have w1:=r.height;have w2:=r.bits
  by_cases deep:7≤x.1
  · rw [unused _ deep];omega
  · have ix:x.1=0 ∨ x.1=1 ∨ x.1=2 ∨ x.1=3 ∨ x.1=4 ∨ x.1=5 ∨ x.1=6:=by omega
    rcases ix with h|h|h|h|h|h|h <;> rw [h] <;> omega

theorem evaluate_using_actual_tail (a : MachineState) (pc : a.pc=0) (N count b limit : ℕ) (n2 : 2≤N) (le : count≤N)
    (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (book : FrozenTargetGroups a N count left gs q)
    (zero : a.indices 133000=0) (num : a.indices 133002=count) (one : a.indices 133003=1)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ)
    (r:FinalQRecord N b (a.indices 133001+21*count) limit a.memory qb basis)
    (address:a.indices 133001+21*count+21≤limit) (before:limit≤a.indices 132797) (unused:∀ k,7≤k → qb k=0)
    (amp:∀ i<N,‖targetReference a left gs q count i‖≤3) :
    ∃ t f,execute (evaluateTarget left) t a=some f ∧ Halted (evaluateTarget left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+15*(11*Nat.clog 2 (max limit (max N (26*b))+1)+17)+basisProductCost N b+59 ∧
      f.indices 133016=a.indices 133011+4*(N+N) ∧ f.indices 31=f.indices 133016+2*N ∧
      (∀ i<N,‖NLANodewiseQuotient.complexWord f.memory (f.indices 133016+2*i)-referenceDot basis (targetReference a left gs q count) N i‖≤1/(10000*(N:ℝ)^8)) ∧
      ∀ x,x<a.indices 133011 → (x<a.indices 132797 ∨ a.indices 132797+2*N≤x) → f.memory x=a.memory x := by
  have room:=book.room
  obtain ⟨table,cols,bias⟩:=pending_of_record a count N b limit qb basis r (by omega)
  obtain ⟨t,f,go,hh,time,out,top,acc,old⟩:=evaluate_target_tables a pc N count b n2 le left gs q book zero num one qb basis
    (address.trans before) r.words table (fun p=>(cols p).trans before) (fun p=>(bias p).trans before) amp
  refine ⟨t,f,go,hh,?_,out,top,acc,old⟩
  have price:=final_q_word_price r unused;omega
end NLARootBatch.FinalQ
end
