module

public import SpectralRegularisation.Implementation.RootBatchOriginalTargetLabelCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLANaturalIndexCode
def identityLabelInit : List Assignment:=[.literal 184230 0,.literal 184232 1,.literal 184233 2,.add 184231 31 184230,.mul 184234 177003 184233,.add 31 184231 184234]
def originalLabelArray:=sequenceProgram (program identityLabelInit) identityLabelLoop
theorem make_original_label_array (a:MachineState) (pc:a.pc=0) (n:ℕ) (dim:a.indices 177003=n):
    ∃ t f,execute originalLabelArray t a=some f ∧ Halted originalLabelArray f ∧ t≤9*n+8 ∧
      f.indices 184231=a.indices 31 ∧ f.indices 31=a.indices 31+2*n ∧
      (∀ i<n,NLAPolynomialDegree.readComplex f.memory (f.indices 184231) i=(i:ℝ)) ∧
      ∀ x,x<a.indices 31 ∨ a.indices 31+2*n≤x → f.memory x=a.memory x:=by
  obtain ⟨go,hg,_⟩:=program_correct identityLabelInit a pc
  let b:={run identityLabelInit a with pc:=0}
  have route:b.indices 184230=0 ∧ b.indices 184232=1 ∧ b.indices 184231=a.indices 31 ∧ b.indices 31=a.indices 31+2*n ∧ b.indices 177003=n:=by
    simp [b,identityLabelInit,run,applyAssignment,destination,value,dim,Nat.mul_comm]
  obtain ⟨ix,one,start,front,ct⟩:=route
  have init:IdentityLabelPrefix b b 0:=⟨rfl,fun _ h=>by omega,fun _ _=>rfl⟩
  have step (i:ℕ) (s:MachineState) (_:i<n) (_:s.pc=0) (iword:s.indices 184230=i) (num:s.indices 177003=n) (unit:s.indices 184232=1)
      (cur:IdentityLabelPrefix b s i):=next_identity_label iword num unit cur
  obtain ⟨u,f,ex,stop,_,_,_,res,time⟩:=counted_by_cost identityLabelLoop 184230 177003 184232 0 1 (identityLabelBody.length+1)
    n (fun i=>i*9) (by decide) (by decide) (guard_at ..) (fun i s=>IdentityLabelPrefix b s i)
    step n 0 b (by omega) rfl ix ct one init
  have top:f.indices 31=b.indices 31:=by apply execute_keeps_index _ _ _ _ _ _ ex; unfold programKeepsIndex;decide +kernel
  have mem:b.memory=a.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ (code_halted _ _ _ _ _ stop),?_,res.base.trans start,top.trans front,?_,?_⟩
  · change identityLabelInit.length+1+u≤_;change 6+1+u≤_;omega
  · intro i hi;change NLAPolynomialDegree.readComplex f.memory (f.indices 184231) i=_;rw [res.base];exact res.table i hi
  · intro x hx;exact (res.frame x (by rwa [start])).trans (congrFun mem x)
end NLARootBatch.Gather
end
