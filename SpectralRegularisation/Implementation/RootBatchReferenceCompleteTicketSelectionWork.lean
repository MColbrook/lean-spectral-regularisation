module

public import SpectralRegularisation.Implementation.RootBatchReferenceEmitFinePairScheduleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFineSupportPartitionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation
theorem location_lower_unique {n h l u l' u':ℕ}{x:Fin n→ℂ}{J:GridKey}
    (p:LocatedRange x h J l u)(p':LocatedRange x h J l' u')(ok:l<u)(ok':l'<u'):l=l':=by
  have v:=p.exactly ⟨l,ok.trans_le p.cap⟩
  have v':=p'.exactly ⟨l',ok'.trans_le p'.cap⟩
  have low: l'≤l:=((p'.exactly _).mpr (v.mp ⟨le_rfl,ok⟩)).1
  have hi: l≤l':=((p.exactly _).mpr (v'.mp ⟨le_rfl,ok'⟩)).1
  omega

theorem unique_accepted_pair_ticket {n h k l u B:ℕ} {x:Fin n→ℂ} {I J:GridKey} {a:MachineState}
    (rect:RectangleLists x h I a) (depth:h≤k) (ran:LocatedRange x k J l u) (hit:l<u)
    (inhab:∃ i∈rect.rows,sourceKey (cellWidth k) (x i)=J)
    (mem:ℕ→ℝ) (tickets:∀ o:Fin rect.rows.length,PairTicket x k rect.rows[o.val] (B+2*o.val) mem):
    ∃! i:Fin n, sourceKey (cellWidth k) (x i)=J ∧ ∃ o:Fin rect.rows.length,rect.rows[o.val]=i ∧ mem (B+2*o.val)=1 ∧ mem (B+2*o.val+1)=(l:ℝ):=by
  classical
  obtain ⟨i,inside,key⟩:=inhab
  obtain ⟨rep,⟨member,same,lower⟩,only⟩:=first_fine_representative rect depth ran i inside key
  obtain ⟨o,fit,found⟩:=List.mem_iff_getElem.mp member
  let ord:Fin rect.rows.length:=⟨o,fit⟩
  have original:rect.rows[ord.val]=rep:=found
  obtain ⟨lo,hi,r,oc,stored,bit⟩:=tickets ord
  have sub:sourceKey (cellWidth k) (x rect.rows[ord.val])=J:=original ▸ same
  rw [sub] at r
  have eql:=location_lower_unique ran r hit oc
  have pass:((spatialPermutation x k).symm rect.rows[ord.val]).val=lo:=by rw [original,lower,eql]
  refine ⟨rep,⟨same,ord,original,by simpa only [if_pos pass] using bit,by simpa only [eql] using stored⟩,?_⟩
  rintro y ⟨ykey,o,oy,yes,_⟩
  obtain ⟨l',u',yr,yo,_,ybit⟩:=tickets o
  have matchY:sourceKey (cellWidth k) (x rect.rows[o.val])=J:=by rw [oy,ykey]
  rw [matchY] at yr
  have ll:=location_lower_unique ran yr hit yo
  apply only y
  refine ⟨oy ▸ List.getElem_mem _,ykey,?_⟩
  by_contra notsame
  have off:((spatialPermutation x k).symm rect.rows[o.val]).val≠l':=by rwa [oy,←ll]
  rw [if_neg off,yes] at ybit
  norm_num at ybit
end NLARootBatch.MomentGeometry
end
