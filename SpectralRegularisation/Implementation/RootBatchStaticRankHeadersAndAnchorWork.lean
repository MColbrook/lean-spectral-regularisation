module

public import SpectralRegularisation.Implementation.RootBatchRankZeroFromCompleteGeometryWork
public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.LaneGuard
def rankEntryArgs:List Assignment:=[.literal 3 6,.literal 4 2,.literal 5 0,.mul 6 3 130800,.add 6 6 4,.add 130801 131202 6,.add 194050 31 5]
theorem rank_entry_args (a:MachineState):
    let f:=run rankEntryArgs {a with pc:=0}
    execute (program rankEntryArgs) 7 {a with pc:=0}=some f ∧ Halted (program rankEntryArgs) f ∧
    f.indices 130801=recordBase (a.indices 130800) (a.indices 131202) 1 ∧ f.indices 194050=a.indices 31 ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ i : ℕ, 6 < i → i≠130801 → i≠194050 → f.indices i=a.indices i:=by
  intro f;obtain ⟨e,h,_⟩:=program_correct rankEntryArgs {a with pc:=0} rfl
  refine ⟨e,h,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,rankEntryArgs,run,applyAssignment,destination,value,recordBase]
  · simp [f,rankEntryArgs,run,applyAssignment,destination,value]
  · intro i hi ix iy
    simp [f,rankEntryArgs,run,applyAssignment,destination,value,Function.update_of_ne ix,Function.update_of_ne iy,
      Function.update_of_ne (show i≠3 by omega),Function.update_of_ne (show i≠4 by omega),Function.update_of_ne (show i≠5 by omega),Function.update_of_ne (show i≠6 by omega)]
def startStaticRank (body:Program):=sequenceProgram (protect body [107700,107710]) (program rankEntryArgs)
theorem start_static_rank {body:Program}{s b:MachineState}{t:ℕ}(go:execute body t {s with pc:=0}=some b)(stop:Halted body b):
    ∃f,execute (startStaticRank body) (t+22) {s with pc:=0}=some f ∧ Halted (startStaticRank body) f ∧
      f.indices 107700=s.indices 107700 ∧ f.indices 107710=s.indices 107710 ∧ f.indices 130801=recordBase (b.indices 130800) (b.indices 131202) 1 ∧
      f.indices 194050=b.indices 31 ∧ f.indices 31=b.indices 31 ∧ f.memory=b.memory ∧
      (∀ i : ℕ, 6 < i → i < 220000 → i∉[107700,107710,130801,194050] → f.indices i=b.indices i) ∧
      ∀i,i < 220000 → i∉[107700,107710] → f.registers i=b.registers i:=by
  obtain ⟨a,ga,ha,mem,ix,re⟩:=protect_many (s:=s) go stop [107700,107710] (by intro i hi;simp at hi;omega)
  obtain ⟨next,hf,bank,anchor,words,fields,keep⟩:=rank_entry_args a
  let f:=relocateState (protect body [107700,107710]).length (run rankEntryArgs {a with pc:=0})
  have vv:=execute_sequence _ _ _ _ _ _ _ ga ha next
  have old(i:ℕ)(hi:i < 220000)(no:i∉[107700,107710]):a.indices i=b.indices i:=(ix i hi).trans (if_neg no)
  have first:=keep 107700 (by decide) (by decide) (by decide)
  have second:=keep 107710 (by decide) (by decide) (by decide)
  refine ⟨f,by simpa only [startStaticRank,List.length_cons,List.length_nil] using vv,halted_sequence _ _ _ hf,
    first.trans ((ix _ (by decide)).trans (if_pos (by decide))),second.trans ((ix _ (by decide)).trans (if_pos (by decide))),?_,
    anchor.trans (old 31 (by decide) (by decide)),(keep 31 (by decide) (by decide) (by decide)).trans (old 31 (by decide) (by decide)),words.trans mem,?_,?_⟩
  · rw [old 130800 (by decide) (by decide),old 131202 (by decide) (by decide)] at bank;exact bank
  · intro i lo hi no
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    exact (keep i lo no.2.2.1 no.2.2.2).trans (old _ hi (by simp [no.1,no.2.1]))
  · intro i hi no
    exact (congrFun fields i).trans ((re i hi).trans (if_neg no))
end NLARootBatch.ReferenceStarter
end
