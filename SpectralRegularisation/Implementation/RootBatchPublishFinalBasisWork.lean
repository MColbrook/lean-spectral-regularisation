module

public import SpectralRegularisation.Implementation.RootBatchActivateFinalBasisWork
public import SpectralRegularisation.Implementation.RootBatchFinalBasisL2Work

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def basisProduct :=sequenceProgram prepareBasis packedBlockProgram
def commitBasisArgs : List Assignment := [.literal 132698 0,.add 133016 31 132698,.literal 132699 2,
  .mul 132698 132699 132701,.add 31 133016 132698]
def publishBasis :=sequenceProgram basisProduct (program commitBasisArgs)

theorem final_sum_basis_product (a : MachineState) (pc : a.pc=0) {N b : ℕ} {mat : Bool→ℕ→ℕ→ℝ} (n2 : 2≤N)
    (p : PendingThin a N b N N mat) (zero : a.indices 132752=0) (one : a.indices 132758=1)
    (sp : a.indices 132797+2*N≤a.indices 31) (y : ℕ→ℂ)
    (amp : ∀ i<N,‖complexWord a.memory (a.indices 132797+2*i)‖≤16*(N:ℝ)*groupScale b)
    (err : ∀ i<N,‖complexWord a.memory (a.indices 132797+2*i)-y i‖≤1/(100000*(N:ℝ)^9)) :
    ∃ t f,execute publishBasis t a=some f ∧ Halted publishBasis f ∧
      t≤4*(N*(7*(26*b)+37)+N*(7*(26*b)+27)+34)+30*N+16 ∧
      f.indices 133016=a.indices 31+4*(N+N) ∧ f.indices 31=f.indices 133016+2*N ∧
      (∀ i<N,‖complexWord f.memory (f.indices 133016+2*i)-referenceDot mat y N i‖≤1/(10000*(N:ℝ)^8)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x :=by
  obtain ⟨go,hp⟩:=prepare_basis_vector a pc
  let c:={activeBasis a with pc:=0}
  have sc:=active_basis_scene a p sp amp
  have ready : ComplexGroup c N b N N mat:={sc with parameters:={sc.parameters with}}
  have first : c.indices 132752=0:=(active_basis_indices a 132752 (by decide) (by decide) (by decide) (by decide)).trans zero
  have next : c.indices 132758=1:=(active_basis_indices a 132758 (by decide) (by decide) (by decide) (by decide)).trans one
  have gain : c.registers 132799=1:=by simp [c,activeBasis,readyBasis,relocateState]
  have frontier : c.indices 31=a.indices 31:=active_basis_indices a 31 (by decide) (by decide) (by decide) (by decide)
  have cm : c.memory=a.memory:=run_memory _ _
  obtain ⟨t,g,ex,hh,ct,top,val,old⟩:=final_basis_product c rfl ready first next gain n2 y (fun i hi=>by
    change ‖splitInput (activeBasis a) i-y i‖≤_;rw [active_basis_word];exact err i hi)
  have dim : g.indices 132701=N:=by
    have q : g.indices 132701=c.indices 132701:=by
      apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
    exact q.trans ready.parameters.height
  let d:={g with pc:=0}
  obtain ⟨fin,hf,_⟩:=program_correct commitBasisArgs d rfl
  let f:=run commitBasisArgs d
  have shape : f.indices 133016=g.indices 31 ∧ f.indices 31=f.indices 133016+2*N:=by
    simp [f,d,commitBasisArgs,run,applyAssignment,destination,value,dim]
  have fm : f.memory=g.memory:=run_memory _ _
  have ep:=execute_sequence _ _ _ _ _ _ _ go hp ex
  have hp':=halted_sequence prepareBasis packedBlockProgram _ hh
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ep hp' fin,halted_sequence _ _ _ hf,by change 7+1+t+1+5≤_;omega,
    shape.1.trans (top.trans (by rw [frontier])),shape.2,?_,?_⟩
  · intro i hi;change ‖complexWord f.memory (f.indices 133016+2*i)-_‖≤_;rw [shape.1,fm];exact val i hi
  · intro x hx;exact (congrFun fm x).trans ((old x (frontier ▸ hx)).trans (congrFun cm x))
end NLARootBatch.Packed
end
