module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPaddedGSExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionPrepareSemanticsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionMeaningWork

@[expose] public section

/-! Fixed raw GS/H-adjoint/active-scan producer. Only the original
ordinary source span and pc0 are inputs; exact rank, factors, squares,
orthogonality, branch decisions and complete traces are constructed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorFactorization NLALocalIterationLowNumeratorCore

/-! Byte-identical proof reuse of chain_append;
credited to RootSeedTriangularJoinWork, with zero repeated mathematics credit. -/
theorem chain_append {sources : List Program} {initial middle : MachineState} {ticks : ℕ}
    (h : ChainExecution sources initial ticks middle)
    (rest : List Program) (final : MachineState) (tailTicks : ℕ)
    (k : ChainExecution rest middle tailTicks final) :
    ChainExecution (sources++rest) initial (ticks+tailTicks) final := by
  induction h with
  | nil s => simpa using k
  | @cons source sources input next output firstTicks remaining first halted tail ih =>
    simpa only [List.cons_append,Nat.add_assoc] using
      (ChainExecution.cons source (sources++rest) input next final firstTicks (remaining+tailTicks)
        first halted (ih k))

def sources : List Program := [
  NLALocalIterationLowNumeratorPaddedGSProgram.paddedProgram,
  program NLALocalIterationLowNumeratorCompactionProgram.adjointAssignments,
  NLALocalIterationLowAdjointProgram.adjointProgram,
  program NLALocalIterationLowNumeratorCompactionProgram.initialAssignments,
  NLALocalIterationLowNumeratorCompactionProgram.loopProgram]

def size : ℕ := (sources.map List.length).sum
def compactedProgram : Program := chainCode sources 0 size++[.halt]

def clock (d r : ℕ) : ℕ := NLALocalIterationLowNumeratorPaddedGSProgram.clock d r+
  NLALocalIterationLowAdjointProgram.clock r r+7+
  r*(NLALocalIterationLowNumeratorCompactionProgram.bodyClock d r+2)+1+5

structure Result (original : MachineState) (q : ℕ) (final : MachineState) : Prop where
  core : Core original (original.indices 1) q final
  factors : NLALocalIterationLowNumeratorCompactionMeaning.Factors original q final
  memory : ∀ a,a < original.indices 31 ∨ factorEnd original <= a → final.memory a=original.memory a
  indices : ∀ i,Outside i → final.indices i=original.indices i
  registers : ∀ i,83 <= i → final.registers i=original.registers i

theorem result_pc {original final : MachineState} {q : ℕ} (h : Result original q final) (pc : ℕ) :
    Result original q {final with pc:=pc} :=
  ⟨h.core.output_pc pc,by exact {h.factors with},h.memory,h.indices,h.registers⟩

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted compactedProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,compactedProgram,hp,size] using h

theorem program_correct (original : MachineState) (hp : original.pc=0)
    (hSource : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    ∃ ticks final q,execute compactedProgram ticks original=some final ∧ Halted compactedProgram final ∧
      ticks <= clock (original.indices 0) (original.indices 1) ∧ Result original q final := by
  obtain ⟨tg,g,heG,hhG,htG,hG⟩:=NLALocalIterationLowNumeratorPaddedGSExecution.paddedProgram_correct original hp hSource
  obtain ⟨ta,a,heA,htA,hA⟩:=NLALocalIterationLowNumeratorCompactionPrepare.adjointChain_correct
    original (original.indices 1) 0 g hG.core
  have hGS:=NLALocalIterationLowNumeratorCompactionPrepareSemantics.invariant_preserved hA hG
  have hPlain:=NLALocalIterationLowNumeratorCompactionPrepareSemantics.current_words hA
  let i:=run NLALocalIterationLowNumeratorCompactionProgram.initialAssignments {a with pc:=0}
  obtain ⟨heI,hhI,_⟩:=NLANaturalIndexCode.program_correct NLALocalIterationLowNumeratorCompactionProgram.initialAssignments {a with pc:=0} rfl
  have hInitial:=NLALocalIterationLowNumeratorCompactionCache.initial_prefix original a hA.toCore
  have hInitial0:=NLALocalIterationLowNumeratorCompactionState.prefix_pc hInitial 0
  obtain ⟨tl,l,q,heL,hhL,htL,hL⟩:=NLALocalIterationLowNumeratorCompactionLoop.loopProgram_correct
    original a {i with pc:=0} rfl hInitial0
  have hf:=NLALocalIterationLowNumeratorCompactionMeaning.factors_of_complete hGS hPlain hL
  have hResult : Result original q l:=
    ⟨hL.cache.toCore,hf,fun x hx=>(hL.memory x hx).trans (hGS.memory x hx),
      fun k hk=>(hL.indices k hk).trans (hGS.indices k hk),
      fun k hk=>(hL.registers k hk).trans (hGS.registers k hk)⟩
  have hReset : {original with pc:=0}=original:=by rw [←hp]
  have hPrefix : ChainExecution [NLALocalIterationLowNumeratorPaddedGSProgram.paddedProgram]
      original (tg+1+0) g:=
    .cons _ [] original g g tg 0 (by simpa only [hReset] using heG) hhG (.nil g)
  have hMiddle:=chain_append hPrefix
    [program NLALocalIterationLowNumeratorCompactionProgram.adjointAssignments,
      NLALocalIterationLowAdjointProgram.adjointProgram] a ta heA
  let tailTicks:=2+1+(tl+1+0)
  have hTail : ChainExecution [program NLALocalIterationLowNumeratorCompactionProgram.initialAssignments,
      NLALocalIterationLowNumeratorCompactionProgram.loopProgram] a tailTicks l:=
    .cons _ _ a i l 2 _ heI hhI (.cons _ [] i l l tl 0 heL hhL (.nil l))
  let ticks:=tg+1+0+ta+tailTicks
  have hAll : ChainExecution sources original ticks l:=by
    exact chain_append hMiddle _ l tailTicks hTail
  refine ⟨ticks,{l with pc:=size},q,NLARootChargedChainEndpoint.chain_executes sources size
    (by simp [sources]) original l ticks hp hAll,program_halted _ rfl,?_,result_pc hResult size⟩
  dsimp [ticks,tailTicks,clock]
  omega

end NLALocalIterationLowNumeratorCompactedProgram
end
