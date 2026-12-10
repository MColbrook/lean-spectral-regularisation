module

public import SpectralRegularisation.Implementation.RootBatchReferencePairSweepInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
def emitFinePairs:=Scan.code 190575 190481 visitPairRow
structure TicketPrefix {n:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (h T B:ℕ) (a:MachineState) (j:ℕ) (f:MachineState):Prop where
  inputs:PairSweepInputs x rows h T B f
  frontier:f.indices 31=a.indices 31+2*j
  tickets:∀ (i:Fin rows.length),i.val<j → PairTicket x h rows[i.val] (a.indices 31+2*i.val) f.memory
  outside:∀ z,z<a.indices 31 ∨ a.indices 31+2*j≤z → f.memory z=a.memory z
  ix:∀ q,ticketIndexKept q → f.indices q=a.indices q
  reals:∀ q,ticketRealKept q → f.registers q=a.registers q

theorem emit_fine_pairs {n h T B:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (a:MachineState)
    (inputs:PairSweepInputs x rows h T B a) (level:h≤T) (rad:∀ i,‖x i‖≤2) (zero:a.indices 190575=0):
    ∃ t f,execute emitFinePairs t {a with pc:=0}=some f ∧ Halted emitFinePairs f ∧
      t≤rows.length*(38*Nat.clog 2 (n+1)+133)+1 ∧ f.indices 190575=rows.length ∧
      f.indices 31=a.indices 31+2*rows.length ∧
      (∀ j:Fin rows.length,PairTicket x h rows[j.val] (a.indices 31+2*j.val) f.memory) ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+2*rows.length≤z → f.memory z=a.memory z) ∧
      (∀ q,ticketIndexKept q → f.indices q=a.indices q) ∧ ∀ q,ticketRealKept q → f.registers q=a.registers q:=by
  let I:=TicketPrefix x rows h T B a
  have next(j:ℕ)(g:MachineState)(fit:j<rows.length)(v:I j g)(cur:g.indices 190575=j)(_count:g.indices 190481=rows.length):
      ∃ t f,execute visitPairRow t {g with pc:=0}=some f ∧ Halted visitPairRow f ∧ t≤38*Nat.clog 2 (n+1)+131 ∧
        I (j+1) f ∧ f.indices 190575=j+1 ∧ f.indices 190481=rows.length:=by
    let g0:MachineState:={g with pc:=0}
    have old:PairSweepInputs x rows h T B g0:=v.inputs.copy le_rfl (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    have stepFit:g0.indices 190575<rows.length:=(show g0.indices 190575=j from cur).trans_lt fit
    obtain ⟨t,f,go,hf,fee,endp,advance,ticket,mem,idx,reals⟩:=visit_pair_row x rows g0 rfl old.ready old.depth
      level rad old.rowWords stepFit old.table.words old.path
    have grown:g0.indices 31≤f.indices 31:=by rw [endp];omega
    have fresh:=old.copy grown idx reals (fun z lt=>mem z (Or.inl lt))
    have fr:g0.indices 31=a.indices 31+2*j:=v.frontier
    have atj:g0.indices 190575=j:=cur
    refine ⟨t,f,go,hf,fee,⟨fresh,by rw [endp,fr];omega,?_,?_,fun q safe=>(idx q safe).trans (v.ix q safe),
      fun q safe=>(reals q safe).trans (v.reals q safe)⟩,advance.trans (congrArg (·+1) cur),fresh.rowCount⟩
    · intro i used
      by_cases new:i.val=j
      · simpa only [fr,atj,←new] using ticket
      · have hit:i.val<j:=by omega
        apply (v.tickets i hit).transport
        intro z lo hi;exact mem z (Or.inl (by omega))
    · intro z out
      have after:z<g0.indices 31 ∨ g0.indices 31+2≤z:=by omega
      exact (mem z after).trans (v.outside z (by omega))
  have initial:I 0 a:=⟨inputs,by simp,by intro i lt;omega,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨t,f,go,hf,time,done,rank,_⟩:=scan_by_local_price 190575 190481 rows.length visitPairRow I
    (fun _=>38*Nat.clog 2 (n+1)+131) next a initial zero inputs.rowCount
  exact ⟨t,_,go,hf,by simpa [Nat.mul_comm] using time,rank,done.frontier,fun j=>done.tickets j j.isLt,done.outside,done.ix,done.reals⟩
end NLARootBatch.MomentGeometry
end
