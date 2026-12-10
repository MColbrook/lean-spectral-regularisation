module

public import SpectralRegularisation.Implementation.RootBatchWidenCompleteGramArrayWork
public import SpectralRegularisation.Implementation.RootBatchWidenCoefficientArrayWork
public import SpectralRegularisation.Implementation.RootBatchWidenSideAllocationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
local instance configuredTablesLocalRowkeeps (k:ℕ):Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance configuredTablesLocalSweepregs (c k:ℕ):Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
local instance configuredTablesLocalBankkeeps (k:ℕ):Decidable (bankKeeps k):=by unfold bankKeeps;infer_instance
def resetTarget:List Assignment:=[.literal 187516 0]
def configuredTables:=sequenceProgram coefficientRows (sequenceProgram (program resetTarget) gramAllTargets)
def configuredPrice (n m:ℕ):ℕ:=n*(19*m+62)+n*(gramTargetPrice m+2)+5
structure EmbeddedTables (n m C G H outC outG:ℕ)(old new:ℕ→ℝ):Prop where
  coeff:∀ i k,i<n → k<m+1 → memWord new outC (i*(m+1)+k)=expandedCoeff old C m i k
  gram:∀ i r c,i<n → r<m+1 → c<m+1 → memWord new outG (i*((m+1)*(m+1))+r*(m+1)+c)=expandedGram old G H m i r c
theorem configured_tables (a:MachineState)(pc:a.pc=0)(n m:ℕ)(width:a.indices 187500=m)(size:a.indices 187515=n)
    (start:a.indices 187516=0)(unit:a.indices 187518=1)(C:a.indices 187510+2*(n*m)≤a.indices 187513)
    (G:a.indices 187511+2*(n*(m*m))≤a.indices 187513)(H:a.indices 187512+n≤a.indices 187513)
    (sep:a.indices 187513+2*(n*(m+1))≤a.indices 187514):
    ∃t f,execute configuredTables t a=some f ∧ Halted configuredTables f ∧ t≤configuredPrice n m ∧
      RowFrame bankKeeps realKeeps a f ∧ (∀x,x<a.indices 187513 ∨ a.indices 187514+2*(n*((m+1)*(m+1)))≤x → f.memory x=a.memory x) ∧
      EmbeddedTables n m (a.indices 187510) (a.indices 187511) (a.indices 187512) (a.indices 187513) (a.indices 187514) a.memory f.memory:=by
  obtain ⟨t,b,ex,hh,price,breg,coeff⟩:=widen_coefficients a pc n m width size start unit C
  let c:={b with pc:=0}
  let d:=run resetTarget c
  let e:={d with pc:=0}
  obtain ⟨reset,stop,_⟩:=program_correct resetTarget c rfl
  have em:e.memory=b.memory:=run_memory _ _
  have er:e.registers=b.registers:=run_reals _ _
  have ki(k:ℕ)(ok:sweepRegs 187516 k):e.indices k=a.indices k:=by
    change (run resetTarget c).indices k=_
    simp [resetTarget,run,applyAssignment,destination,Function.update_of_ne ok.2,c];exact breg.ix k ok
  have zero:e.indices 187516=0:=by simp [e,d,resetTarget,run,applyAssignment,destination,value]
  have ed:e.indices 187514=a.indices 187514:=ki _ (by decide)
  have eg:e.indices 187511=a.indices 187511:=ki _ (by decide)
  have eh:e.indices 187512=a.indices 187512:=ki _ (by decide)
  obtain ⟨v,f,go,done,time,frame,gram⟩:=widen_gram_array e rfl n m ((ki _ (by decide)).trans width) ((ki _ (by decide)).trans size)
    zero ((ki _ (by decide)).trans unit) (by rw [eg,ed];omega) (by rw [eh,ed];omega)
  rw [ed,eg,eh,em] at gram
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hh (execute_sequence _ _ _ _ _ _ _ reset stop go),halted_sequence _ _ _ (halted_sequence _ _ _ done),?_,
    ⟨fun k h=>(frame.ix k h).trans (ki k ⟨h.1.1,h.2⟩),fun k h=>(frame.re k h).trans ((congrFun er k).trans (breg.re k h))⟩,?_,⟨?_,?_⟩⟩
  · change t+1+(1+1+v)≤_;unfold configuredPrice;omega
  · intro x hx;exact (gram.away _ (by omega)).trans (coeff.away _ (by omega))
  · intro i k hi hk
    have bound:i*(m+1)+k<n*(m+1):=by have:=last_row_within (m:=m+1) hi;omega
    exact (read_before (fun x hx=>gram.away x (Or.inl hx)) (by omega)).trans ((coeff.cells _ bound).trans (packed_at _ _ _ hk _))
  · intro i r j hi hr hj
    let w:=m+1
    have inner:r*w+j<w*w:=by have:=last_row_within (m:=w) hr;dsimp [w] at *;omega
    have current:i*(w*w)+(r*w+j)<n*(w*w):=by have:=last_row_within (m:=w*w) hi;omega
    have hit:=gram.cells _ current
    rw [packed_at _ _ _ inner,packed_at _ _ _ hj] at hit
    rw [Nat.add_assoc]
    apply hit.trans
    cases r with
    | zero => cases j with
      | zero => change ((b.memory (a.indices 187512+i):ℝ):ℂ)=_;rw [coeff.away _ (Or.inl (by omega))];rfl
      | succ j => rfl
    | succ r=>cases j with
      | zero=>rfl
      | succ j=>
        have low:i*m+r<n*m:=by have:=last_row_within (m:=m) hi;omega
        have top:=last_row_within (m:=m) low
        rw [Nat.mul_assoc] at top
        apply read_before (fun x hx=>coeff.away x (Or.inl hx));omega
end NLARootBatch.MomentEmbed
end
