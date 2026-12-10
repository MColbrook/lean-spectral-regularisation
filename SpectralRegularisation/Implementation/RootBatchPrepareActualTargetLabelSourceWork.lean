module

public import SpectralRegularisation.Implementation.RootBatchOriginalTargetLabelArrayWork
public import SpectralRegularisation.Implementation.RootBatchCollectMarkedTargetLabelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARealRegisterFrames
def labelSourceArgs:List Assignment:=[.literal 184239 0,.add 131602 177003 184239,.literal 131603 2,.add 131604 184231 184239,.add 131605 114001 184239]
def targetLabelSource:=sequenceProgram originalLabelArray (program labelSourceArgs)
theorem prep_original_target_labels (a:MachineState) (pc:a.pc=0) (n:ℕ) (dim:a.indices 177003=n):
    ∃ t f,execute targetLabelSource t a=some f ∧ Halted targetLabelSource f ∧ t≤9*n+14 ∧
      f.indices 131602=n ∧ f.indices 131603=2 ∧ f.indices 131604=a.indices 31 ∧ f.indices 131605=a.indices 114001 ∧
      f.indices 31=a.indices 31+2*n ∧ f.indices 107700=a.indices 107700 ∧ f.indices 114011=a.indices 114011 ∧ f.registers 114001=a.registers 114001 ∧
      (∀ i<n,NLAPolynomialDegree.readComplex f.memory (f.indices 131604) i=(i:ℝ)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨u,b,go,hb,ct,start,top,labels,mem⟩:=make_original_label_array a pc n dim
  have ix (k:ℕ) (hk:k∈[177003,114001,107700,114011]):b.indices k=a.indices k:=by
    apply execute_keeps_index _ _ _ _ _ _ go;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
  have reg:b.registers 114001=a.registers 114001:=by apply execute_keeps_real _ _ _ _ _ _ go;unfold programKeepsReal;decide +kernel
  let c:={b with pc:=0}
  obtain ⟨ex,hh,_⟩:=program_correct labelSourceArgs c rfl
  let f:=run labelSourceArgs c
  have ad:f.indices 131602=n ∧ f.indices 131603=2 ∧ f.indices 131604=a.indices 31 ∧ f.indices 131605=a.indices 114001 ∧
      f.indices 31=a.indices 31+2*n ∧ f.indices 107700=a.indices 107700 ∧ f.indices 114011=a.indices 114011:=by
    simp [f,c,labelSourceArgs,run,applyAssignment,destination,value,start,top,ix 177003 (by decide),dim,ix 114001 (by decide),ix 107700 (by decide),ix 114011 (by decide)]
  obtain ⟨nn,sz,src,z,fr,mm,sc⟩:=ad
  have fm:f.memory=b.memory:=run_memory _ _
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hh,by change u+1+5≤_;omega,nn,sz,src,z,fr,mm,sc,
    (congrFun (run_reals labelSourceArgs c) 114001).trans reg,fun i il=>by change NLAPolynomialDegree.readComplex f.memory (f.indices 131604) i=_;rw [fm,src,←start];exact labels i il,
    fun x hx=>(congrFun fm x).trans (mem x (Or.inl hx))⟩
end NLARootBatch.Gather
end
