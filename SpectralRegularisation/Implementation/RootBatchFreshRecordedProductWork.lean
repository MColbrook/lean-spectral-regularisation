module

public import SpectralRegularisation.Implementation.RootBatchNominalLedgerAllRowsWork
public import SpectralRegularisation.Implementation.UniformThinProductRuntimeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLAUniformThinProductSetup NLAUniformThinProductProgram NLAUniformThinProductRoot NLAThinTileInputs
def productArgs:List Assignment:=[.literal 187733 0,.add 1600 130800 187733,.add 1601 130802 187733,
  .add 1602 187703 187733,.add 1603 187704 187733,.add 1604 31 187733,.add 187734 31 187733]
def productFinish:List Assignment:=[.literal 187733 2,.mul 187735 1600 1600,.mul 187735 187733 187735,.add 31 1604 187735]
def freshProduct {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (program productArgs)
    (sequenceProgram (thinProductProgram sch) (program productFinish))
theorem fresh_product {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)(a:MachineState)(pc:a.pc=0):
    let n:=a.indices 130800
    let k:=a.indices 130802
    let output:=a.indices 31
    ∃ t f,execute (freshProduct sch) t a=some f ∧ Halted (freshProduct sch) f ∧ t≤rootClock q w n k+13 ∧
      f.indices 187734=output ∧ f.indices 31=output+2*(n*n) ∧
      readMatrix f.memory output n=readLeft a.memory (a.indices 187703) n k*readRight a.memory (a.indices 187704) n k ∧
      (∀ x,x < output → f.memory x=a.memory x) ∧
      (∀ x,1630≤x → x∉[187733,187734,187735] → f.indices x=a.indices x) ∧
      ∀ x,9≤x → f.registers x=a.registers x:=by
  intro n k output
  let c:MachineState:={run productArgs a with pc:=0}
  have raw:RawInputs n k (a.indices 187703) (a.indices 187704) output c:=by
    constructor <;> simp [c,productArgs,run,applyAssignment,value,destination,n,k,output]
  obtain ⟨u,g,go,hg,_,time,prod,rawG,frame,ix,re⟩:=thinProductProgram_correct sch hq n k (a.indices 187703) (a.indices 187704) output c rfl raw
  have cm:c.memory=a.memory:=run_memory _ _
  have keyed:c.indices 187734=output:=by simp [c,productArgs,run,applyAssignment,value,destination,output]
  let h:MachineState:={g with pc:=0}
  let f:=run productFinish h
  have fm:f.memory=g.memory:=run_memory _ _
  have kf:f.indices 187734=output:=by
    have keep:g.indices 187734=c.indices 187734:=ix _ (by decide)
    simpa [f,h,productFinish,run,applyAssignment,value,destination] using keep.trans keyed
  have top:f.indices 31=output+2*(n*n):=by simp [f,h,productFinish,run,applyAssignment,value,destination,rawG.n_eq,rawG.output_eq]
  have init:=program_correct productArgs a pc
  have finish:=program_correct productFinish h rfl
  refine ⟨_,_,execute_sequence _ _ _ _ _ 7 _ init.1 init.2.1 (execute_sequence _ _ _ _ _ u 4 go hg finish.1),
    halted_sequence _ _ _ (halted_sequence _ _ _ finish.2.1),by omega,kf,top,?_,?_,?_,?_⟩
  · change readMatrix f.memory output n=_;rw [fm,prod,cm]
  · intro x hx;change f.memory x=_;rw [fm]
    have lower:output≤freshBase n k (a.indices 187703) (a.indices 187704) output:=
      (Nat.le_add_right _ _).trans (le_max_right _ _)
    exact (frame x (Or.inl hx) (Or.inl (hx.trans_le lower))).trans (congrFun cm x)
  · intro x hi keep
    have first:c.indices x=a.indices x:=by
      change (run productArgs a).indices x=a.indices x
      apply run_index_outside;simp [productArgs,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep;omega
    have last:f.indices x=g.indices x:=by
      change (run productFinish h).indices x=h.indices x
      apply run_index_outside;simp [productFinish,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep;omega
    exact last.trans ((ix x hi).trans first)
  · intro x hx;exact (congrFun (run_reals productFinish h) x).trans ((re x hx).trans (congrFun (run_reals productArgs a) x))
end NLARootBatch.Log.Nominal
end
