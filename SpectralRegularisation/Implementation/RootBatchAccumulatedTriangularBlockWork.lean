module

public import SpectralRegularisation.Implementation.RootBatchMeasuredTriangularBlockWork
public import SpectralRegularisation.Implementation.RootBatchAccumulateGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def publishBlockArgs : List Assignment := [.literal 132619 0,.add 132790 31 132619,.add 132618 132701 132701,
  .add 31 31 132618,.literal 132752 0]
def publishedAddBlock := sequenceProgram (program publishBlockArgs) sumGroupScan
def accumulateTriangular := sequenceProgram packedBlockProgram publishedAddBlock

theorem packed_block_static {a f : MachineState} {t : ℕ} (ex : execute packedBlockProgram t a=some f) :
    f.indices 132797=a.indices 132797 ∧ f.indices 132701=a.indices 132701 ∧ f.indices 132758=a.indices 132758 := by
  refine ⟨?_,?_,?_⟩ <;> apply execute_keeps_index _ _ _ _ _ _ ex <;> unfold programKeepsIndex <;> decide +kernel

theorem publish_and_accumulate (a : MachineState) (pc : a.pc=0) (rows : ℕ)
    (dim : a.indices 132701=rows) (one : a.indices 132758=1)
    (sep : a.indices 132797+2*rows≤a.indices 31) :
    ∃ t f,execute publishedAddBlock t a=some f ∧ Halted publishedAddBlock f ∧ t≤17*rows+7 ∧
      (∀ i<rows,complexWord f.memory (a.indices 132797+2*i)=
        complexWord a.memory (a.indices 132797+2*i)+complexWord a.memory (a.indices 31+2*i)) ∧
      (∀ x,x<a.indices 132797 ∨ a.indices 132797+2*rows≤x → f.memory x=a.memory x) := by
  obtain ⟨args,ha,_⟩:=program_correct publishBlockArgs a pc
  let c:={run publishBlockArgs a with pc:=0}
  have ports : c.indices 132790=a.indices 31 ∧ c.indices 132797=a.indices 132797 ∧
      c.indices 132701=rows ∧ c.indices 132758=1 ∧ c.indices 132752=0:=by
    simp [c,publishBlockArgs,run,applyAssignment,destination,value,dim,one]
  obtain ⟨src,dest,count,inc,zero⟩:=ports
  have mem : c.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,ex,hh,cost,vals,out⟩:=add_group_block c rfl rows count zero inc (by rw [dest,src];exact sep)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ args ha ex,halted_sequence _ _ _ hh,?_,?_,?_⟩
  · change 5+1+t≤_;omega
  · intro i hi;simpa only [sumSlot,accumulated,termSlot,dest,src,mem,relocateState] using vals i hi
  · intro x hx;exact (out x (dest ▸ hx)).trans (congrFun mem x)

theorem accumulated_triangular_block {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat)
    (start : a.indices 132752=0) (one : a.indices 132758=1)
    (gain : a.registers 132799=4) (n2 : 2≤N) (y : ℕ→ℂ)
    (input : ∀ j<w,‖splitInput a j-y j‖≤1/(1000000*(N:ℝ)^12))
    (span : a.indices 132797+2*rows≤a.indices 31) :
    ∃ t f,execute accumulateTriangular t a=some f ∧ Halted accumulateTriangular f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+47*rows+10 ∧
      (∀ i<rows,‖complexWord f.memory (a.indices 132797+2*i)-
        (complexWord a.memory (a.indices 132797+2*i)+4*referenceDot mat y w i)‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 31 → (x<a.indices 132797 ∨ a.indices 132797+2*rows≤x) → f.memory x=a.memory x) := by
  obtain ⟨t,f,prod,hp,cost,top,values,old⟩:=triangular_block a pc scene start one gain n2 y input
  obtain ⟨dst,height,inc⟩:=packed_block_static prod
  let c:={f with pc:=0}
  have addr : c.indices 132797=a.indices 132797:=dst
  have cc : c.indices 31=f.indices 31:=rfl
  obtain ⟨u,g,ex,hh,delay,vals,out⟩:=publish_and_accumulate c rfl rows (height.trans scene.parameters.height) (inc.trans one) (by rw [addr,cc,top];omega)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prod hp ex,halted_sequence _ _ _ hh,by omega,?_,?_⟩
  · intro i hi
    have orig : complexWord c.memory (a.indices 132797+2*i)=complexWord a.memory (a.indices 132797+2*i):=by
      apply Complex.ext <;> apply old <;> omega
    have v:=vals i hi;rw [addr,cc,orig] at v
    change ‖complexWord g.memory _-_‖≤_;rw [v,add_sub_add_left_eq_sub]
    exact values i hi
  · intro x hx hx2;exact (out x (addr ▸ hx2)).trans (old x hx)
end NLARootBatch.Packed
end
