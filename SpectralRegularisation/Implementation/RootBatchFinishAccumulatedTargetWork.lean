module

public import SpectralRegularisation.Implementation.RootBatchPublishFinalBasisWork
public import SpectralRegularisation.Implementation.RootBatchFrozenGroupSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def finishTarget :=sequenceProgram (program selectGroupArgs) (sequenceProgram fetchGroup publishBasis)
def basisProductCost (N b : ℕ) :=4*(N*(7*(26*b)+37)+N*(7*(26*b)+27)+34)+30*N

theorem finish_accumulated_target (a : MachineState) (pc : a.pc=0) {N b : ℕ} (n2 : 2≤N)
    (q : ℕ→ℕ) (mat : Bool→ℕ→ℕ→ℝ) (y : ℕ→ℂ)
    (words : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*a.indices 133000+x.1)=(q x.1:ℝ))
    (table : PendingThin (storedScene a q) N b N N mat)
    (room : a.indices 132797+2*N≤a.indices 133011)
    (amp : ∀ i<N,‖complexWord a.memory (a.indices 132797+2*i)‖≤16*(N:ℝ)*groupScale b)
    (err : ∀ i<N,‖complexWord a.memory (a.indices 132797+2*i)-y i‖≤1/(100000*(N:ℝ)^9)) :
    ∃ t f,execute finishTarget t a=some f ∧ Halted finishTarget f ∧
      t≤(groupNaturalFields.map (fieldClock q)).sum+basisProductCost N b+57 ∧
      f.indices 133016=a.indices 133011+4*(N+N) ∧ f.indices 31=f.indices 133016+2*N ∧
      (∀ i<N,‖complexWord f.memory (f.indices 133016+2*i)-referenceDot mat y N i‖≤1/(10000*(N:ℝ)^8)) ∧
      ∀ x,x<a.indices 133011 → f.memory x=a.memory x :=by
  obtain ⟨go,hg,_⟩:=NLANaturalIndexCode.program_correct selectGroupArgs a pc
  let c:=selectedGroupState a
  obtain ⟨addr,top,mem,_,high,_⟩:=selected_group_addresses a
  obtain ⟨v,g,ld,hl,dl,h⟩:=fetch_visible_group c rfl q (fun x hx=>by
    change (selectedGroupState a).memory ((selectedGroupState a).indices 133005+x.1)=_;rw [addr,mem];exact words x hx)
  let k:={g with pc:=0}
  have rel : GroupVisible (storedScene a q) k:=⟨h.memory,h.front,h.indices,h.registers,h.panel⟩
  have tk : k.indices 31=a.indices 133011:=by
    rw [rel.front];change (directoryView c q).indices 31=_
    rw [directory_index_prior _ _ _ (by simp [groupNaturalFields]) (by decide) (by decide)];exact top
  have ak : k.indices 132797=a.indices 132797:=by
    rw [rel.indices _ (by decide)];change (directoryView c q).indices 132797=_
    rw [directory_index_prior _ _ _ (by simp [groupNaturalFields]) (by decide) (by decide)];exact high _ (by decide) (by decide)
  have mk : k.memory=a.memory:=rel.memory.trans mem
  have z : k.indices 132752=0:=by rw [rel.indices _ (by decide)];simp [storedScene,directoryView]
  have o : k.indices 132758=1:=by rw [rel.indices _ (by decide)];simp [storedScene,directoryView]
  obtain ⟨t,f,run,halt,cost,output,endp,accuracy,old⟩:=final_sum_basis_product k rfl n2 (rel.pending table) z o
    (by rw [ak,tk];exact room) y (by rw [ak,mk];exact amp) (by rw [ak,mk];exact err)
  have mid:=execute_sequence _ _ _ _ _ _ _ ld hl run
  have endm:=halted_sequence fetchGroup publishBasis _ halt
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg mid,halted_sequence _ _ _ endm,?_,
    output.trans (congrArg (fun z : ℕ=>z+4*(N+N)) tk),endp,accuracy,?_⟩
  · change 5+1+(v+1+t)≤_;unfold basisProductCost;omega
  · intro x hx;exact (old x (tk ▸ hx)).trans (congrFun mk x)
end NLARootBatch.Packed
end
