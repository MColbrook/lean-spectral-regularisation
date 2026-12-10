module

public import SpectralRegularisation.Implementation.RootBatchReferenceInspectFineOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAppendPairTicketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def visitPairRow:=sequenceProgram inspectFineOrdinal appendPairTicket
def ticketIndexKept(q:ℕ):Prop:=fineIndexKept q ∧ q∉[31,190575,191500,191501,191502]
def ticketRealKept(q:ℕ):Prop:=fineRealKept q ∧ q≠191501 ∧ q≠191502
instance(q:ℕ):Decidable (ticketIndexKept q):=inferInstanceAs (Decidable (_ ∧ _))
instance(q:ℕ):Decidable (ticketRealKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def PairTicket {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (i:Fin n) (B:ℕ) (mem:ℕ→ℝ):Prop:=
  ∃ l u,LocatedRange x h (sourceKey (cellWidth h) (x i)) l u ∧ l<u ∧ mem (B+1)=(l:ℝ) ∧
    mem B=(if ((spatialPermutation x h).symm i).val=l then 1 else 0)

theorem visit_pair_row {n h T B:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (a:MachineState)
    (pc:a.pc=0) (rdy:SpatialLevelReady x h B a) (dep:a.indices 190302=T) (hT:h≤T) (rad:∀ i,‖x i‖≤2)
    (words:StoredOrdinals rows (a.indices 190480) a.memory) (fit:a.indices 190575<rows.length)
    (ord:∀ y,y≤n → a.memory (a.indices 190544+y)=(y:ℝ))
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    ∃ t f,execute visitPairRow t a=some f ∧ Halted visitPairRow f ∧ t≤38*Nat.clog 2 (n+1)+131 ∧
      f.indices 31=a.indices 31+2 ∧ f.indices 190575=a.indices 190575+1 ∧
      PairTicket x h rows[a.indices 190575] (a.indices 31) f.memory ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+2≤z → f.memory z=a.memory z) ∧
      (∀ q,ticketIndexKept q → f.indices q=a.indices q) ∧ ∀ q,ticketRealKept q → f.registers q=a.registers q:=by
  classical
  let i:=rows[a.indices 190575]
  obtain ⟨t,b,go,hb,cost,result,nonempty,flag,binary,bm,bi,br⟩:=inspect_fine_ordinal x rows a pc rdy dep hT rad words fit paths
  let e:MachineState:={b with pc:=0}
  have bo:e.indices 190544=a.indices 190544:=bi _ (by decide)
  have word:∀ y,y≤n → e.memory (e.indices 190544+y)=(y:ℝ):=by
    intro y cap;change b.memory (_+_)=_;rw [bo,bm];exact ord y cap
  have pos:0<n:=lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have bit:e.indices 190571≤n:=by rcases binary with zero|one <;> change b.indices _≤n <;> omega
  obtain ⟨step,hf,incr,fr,marked,first,mem,idx,reals⟩:=append_pair_ticket e rfl word bit (result.ordered.trans result.cap)
  have begin:e.indices 31=a.indices 31:=bi _ (by decide)
  have old:e.indices 190575=a.indices 190575:=bi _ (by decide)
  rw [begin] at fr marked first mem
  rw [old] at incr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb step,halted_sequence _ _ _ hf,by omega,fr,incr,?_,
    fun z out=>(mem z out).trans (congrFun bm z),fun q kept=>(idx q kept.2).trans (bi q kept.1),
    fun q kept=>(reals q kept.2.1 kept.2.2).trans (br q kept.1)⟩
  refine ⟨_,_,result,nonempty,first,?_⟩
  rw [show (relocateState inspectFineOrdinal.length (ticketResult e)).memory (a.indices 31)=(b.indices 190571:ℝ) from marked]
  by_cases test:((spatialPermutation x h).symm rows[a.indices 190575]).val=b.indices 190436
  · rw [if_pos test,flag.mpr test];norm_num
  · have zero:=binary.resolve_right (mt flag.mp test)
    rw [if_neg test,zero];norm_num
end NLARootBatch.MomentGeometry
end
