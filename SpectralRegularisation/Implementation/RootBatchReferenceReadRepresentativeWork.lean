module

public import SpectralRegularisation.Implementation.RootBatchReferenceLocateTargetCellWork
public import SpectralRegularisation.Implementation.RootBatchMomentNaturalReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFastL1RecordMemory NLARootBatch.MomentConstruction
def routeCandidateLabel:List Assignment:=[.literal 190511 3,.mul 190512 190511 190436,.add 185240 114352 190512,
  .literal 190511 2,.add 185240 185240 190511]
def readRepresentative:=sequenceProgram (program routeCandidateLabel) momentReadNatural

theorem read_representative {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x h))
    (r:LocatedRange x h I (a.indices 190436) (a.indices 190360)) (nonempty:a.indices 190436<a.indices 190360):
    ∃ (t:ℕ) (f:MachineState) (i:Fin n),execute readRepresentative t a=some f ∧ Halted readRepresentative f ∧
      t≤20+11*Nat.clog 2 (n+1) ∧ f.indices 185241=i.val ∧ sourceKey (cellWidth h) (x i)=I ∧
      f.memory=a.memory ∧ (∀ k,5≤k → k∉[185240,185241,185242,190511,190512] → f.indices k=a.indices k) ∧
      ∀ k,4≤k → f.registers k=a.registers k:=by
  let j:Fin n:=⟨a.indices 190436,lt_of_lt_of_le nonempty r.cap⟩
  let i:=spatialPermutation x h j
  obtain ⟨prep,hp,_⟩:=program_correct routeCandidateLabel a pc
  let b:={run routeCandidateLabel a with pc:=0}
  have addr:b.indices 185240=a.indices 114352+3*j.val+2:=by
    simp [b,j,routeCandidateLabel,run,applyAssignment,destination,value]
  have mem:b.memory=a.memory:=run_memory _ _
  have word:b.memory (b.indices 185240)=(i.val:ℝ):=by rw [addr,mem];exact sorted_original_label x h _ _ rows j
  obtain ⟨u,f,ex,hf,cost,out,fm,ix,re⟩:=moment_read_natural b rfl i.val word
  have H:=Nat.clog_mono_right 2 (show i.val+1≤n+1 by have:=i.isLt;omega)
  refine ⟨_,_,i,execute_sequence _ _ _ _ _ _ _ prep hp ex,halted_sequence _ _ _ hf,?_,out,
    (r.exactly j).mp ⟨le_rfl,nonempty⟩,fm.trans mem,?_,fun k ok=>(re k ok).trans (congrFun (run_reals routeCandidateLabel a) k)⟩
  · change 5+1+u≤_;omega
  · intro k lo ok;simp at ok
    refine (ix k lo (by tauto) (by tauto)).trans ?_
    simp [b,routeCandidateLabel,run,applyAssignment,destination,value,Function.update_apply,ok]
end NLARootBatch.MomentGeometry
end
