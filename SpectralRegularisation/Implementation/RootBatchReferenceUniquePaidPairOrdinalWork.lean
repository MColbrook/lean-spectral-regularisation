module

public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteTicketSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

theorem unique_accepted_pair_ordinal {n h k l u B:ℕ} {x:Fin n→ℂ} {I J:GridKey} {a:MachineState}
    (rect:RectangleLists x h I a) (depth:h≤k) (range:LocatedRange x k J l u) (hit:l<u)
    (occupiedJ:∃ i∈rect.rows,sourceKey (cellWidth k) (x i)=J) (mem:ℕ→ℝ)
    (tickets:∀ i:Fin rect.rows.length,PairTicket x k rect.rows[i.val] (B+2*i.val) mem):
    ∃! o:Fin rect.rows.length,sourceKey (cellWidth k) (x rect.rows[o.val])=J ∧ mem (B+2*o.val)=1 ∧ mem (B+2*o.val+1)=(l:ℝ):=by
  obtain ⟨i,⟨key,o,who,on,first⟩,unique⟩:=unique_accepted_pair_ticket rect depth range hit occupiedJ mem tickets
  refine ⟨o,⟨who.symm ▸ key,on,first⟩,?_⟩
  rintro v ⟨vk,von,vfirst⟩
  have same:rect.rows[v.val]=i:=unique _ ⟨vk,v,rfl,von,vfirst⟩
  exact rect.rowUnique.get_inj_iff.mp (same.trans who.symm)
end NLARootBatch.MomentGeometry
end
