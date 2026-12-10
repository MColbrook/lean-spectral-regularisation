module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellWordListWork
public import SpectralRegularisation.Implementation.RootBatchMomentNaturalReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentConstruction

def readListedOrdinal (basePort indexPort:ℕ):Program:=
  sequenceProgram (program [.add 185240 basePort indexPort]) momentReadNatural

theorem read_listed_ordinal {n:ℕ} (xs:List (Fin n)) (p q:ℕ) (a:MachineState) (pc:a.pc=0)
    (words:StoredOrdinals xs (a.indices p) a.memory) (fit:a.indices q<xs.length):
    ∃ t f,execute (readListedOrdinal p q) t a=some f ∧ Halted (readListedOrdinal p q) f ∧
      t≤16+11*Nat.clog 2 (n+1) ∧ f.indices 185241=xs[a.indices q].val ∧ f.memory=a.memory ∧
      (∀ j,5≤j → j∉[185240,185241,185242] → f.indices j=a.indices j) ∧
      ∀ j,4≤j → f.registers j=a.registers j:=by
  let A:List Assignment:=[.add 185240 p q]
  obtain ⟨arg,ha,_⟩:=program_correct A a pc
  let b:={run A a with pc:=0}
  have mem:b.memory=a.memory:=run_memory _ _
  have ad:b.indices 185240=a.indices p+a.indices q:=by simp [b,A,run,applyAssignment,destination,value]
  have word:b.memory (b.indices 185240)=(xs[a.indices q].val:ℝ):=by rw [ad,mem];exact words _ fit
  obtain ⟨u,f,go,hf,cost,out,same,ix,re⟩:=moment_read_natural b rfl xs[a.indices q].val word
  have H:=Nat.clog_mono_right 2 (show xs[a.indices q].val+1≤n+1 by have:=xs[a.indices q].isLt;omega)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ arg ha go,halted_sequence _ _ _ hf,?_,out,same.trans mem,?_,
    fun j ok=>(re j ok).trans (congrFun (run_reals A a) j)⟩
  · change 1+1+u≤_;omega
  · intro j lo safe
    simp at safe
    refine (ix j lo (by tauto) (by tauto)).trans ?_
    simp [b,A,run,applyAssignment,destination,value,Function.update_apply,safe]
end NLARootBatch.MomentGeometry
end
