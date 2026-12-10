module

public import SpectralRegularisation.Implementation.RootAssemblyExecutedGrowingSourceWork
public import SpectralRegularisation.Implementation.RootGeneralSquareThinWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryRightProductWork

@[expose] public section

/-! Uses the pinned rectangular product kernel and its complete cost and memory frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ActualTrial
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLADenseSkinnyProgram NLADenseSkinnySetup NLADenseSkinnyRoot NLAFFTClientCauchyDenseCanonicalData
def actualLeftArgs:List Assignment:=[.literal 193033 0,.add 1600 180000 193033,.add 1601 181211 193033,
  .add 1602 120002 193033,.add 1603 184205 193033,.add 1604 31 193033,.add 193003 31 193033]
def actualLeftFinish:List Assignment:=[.literal 193033 2,.mul 193034 1600 1601,.mul 193034 193033 193034,.add 31 1604 193034]
def actualLeft {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (program actualLeftArgs)
    (sequenceProgram (denseSkinnyProgram sch) (program actualLeftFinish))
theorem actual_left {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)(a:MachineState)(pc:a.pc=0):
    let n:=a.indices 180000
    let k:=a.indices 181211
    let output:=a.indices 31
    ∃ t f,execute (actualLeft sch) t a=some f ∧ Halted (actualLeft sch) f ∧ t≤rootClock q w n k+13 ∧
      f.indices 193003=output ∧ f.indices 31=output+2*(n*k) ∧
      rawMatrix f.memory output n k=rawMatrix a.memory (a.indices 120002) n n*rawMatrix a.memory (a.indices 184205) n k ∧
      (∀ x,x < output → f.memory x=a.memory x) ∧
      (∀ x,1630≤x → x∉[193033,193003,193034] → f.indices x=a.indices x) ∧
      ∀ x,9≤x → f.registers x=a.registers x:=by
  intro n k output
  let c:MachineState:={run actualLeftArgs a with pc:=0}
  have raw:RawInputs n k (a.indices 120002) (a.indices 184205) output c:=by
    constructor <;> simp [c,actualLeftArgs,run,applyAssignment,value,destination,n,k,output]
  obtain ⟨u,g,go,hg,_,time,prod,rawG,frame,ix,re⟩:=denseSkinnyProgram_correct sch hq n k (a.indices 120002) (a.indices 184205) output c rfl raw
  have cm:c.memory=a.memory:=run_memory _ _
  have keyed:c.indices 193003=output:=by simp [c,actualLeftArgs,run,applyAssignment,value,destination,output]
  let h:MachineState:={g with pc:=0}
  let f:=run actualLeftFinish h
  have fm:f.memory=g.memory:=run_memory _ _
  have kf:f.indices 193003=output:=by
    have keep:g.indices 193003=c.indices 193003:=ix _ (by decide)
    simpa [f,h,actualLeftFinish,run,applyAssignment,value,destination] using keep.trans keyed
  have top:f.indices 31=output+2*(n*k):=by simp [f,h,actualLeftFinish,run,applyAssignment,value,destination,rawG.n_eq,rawG.output_eq,rawG.w_eq]
  have init:=program_correct actualLeftArgs a pc
  have finish:=program_correct actualLeftFinish h rfl
  refine ⟨_,_,execute_sequence _ _ _ _ _ 7 _ init.1 init.2.1 (execute_sequence _ _ _ _ _ u 4 go hg finish.1),
    halted_sequence _ _ _ (halted_sequence _ _ _ finish.2.1),by omega,kf,top,?_,?_,?_,?_⟩
  · change rawMatrix f.memory output n k=_
    rw [fm]
    simpa only [cm,NLARootInitialCandidateFrames.raw_readRect,NLASkinnyDenseSetup.readDense_eq_readRect,
      NLASkinnyDenseSetup.readSkinny_eq_readRect] using prod
  · intro x hx;change f.memory x=_;rw [fm]
    have lower:output≤freshBase n k (a.indices 120002) (a.indices 184205) output:=
      (Nat.le_add_right _ _).trans (le_max_right _ _)
    exact (frame x (Or.inl hx) (Or.inl (hx.trans_le lower))).trans (congrFun cm x)
  · intro x hi keep
    have first:c.indices x=a.indices x:=by
      change (run actualLeftArgs a).indices x=a.indices x
      apply run_index_outside;simp [actualLeftArgs,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep;omega
    have last:f.indices x=g.indices x:=by
      change (run actualLeftFinish h).indices x=h.indices x
      apply run_index_outside;simp [actualLeftFinish,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep;omega
    exact last.trans ((ix x hi).trans first)
  · intro x hx;exact (congrFun (run_reals actualLeftFinish h) x).trans ((re x hx).trans (congrFun (run_reals actualLeftArgs a) x))
end NLARootBatch.ActualTrial
end
