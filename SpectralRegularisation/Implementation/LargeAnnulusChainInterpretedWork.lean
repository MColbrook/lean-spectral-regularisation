module

public import SpectralRegularisation.Implementation.LargeAnnulusChainCallerWork
public import SpectralRegularisation.Implementation.LargeAnnulusChainGeometryExecutionWork

@[expose] public section

/-! The ordinary-input executed chain with physical geometric alternatives.
The terminal alternative derives its movement, radius and occurrence counts
from the produced history; no future-query or supplied-chain premise remains. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainInterpreted
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

def Outcome (radix m B source arena : ℕ) (p : ℂ[X]) (c : ℂ) (final : MachineState) : Prop:=
  (∃ lastInput : MachineState,NLALargeAnnulusIteration.Success radix m B source arena p lastInput final) ∨
    NLALargeAnnulusChainGeometryExecution.TerminalDisk m B p c final

theorem interpret_outcome {radix m B source arena : ℕ} (p : ℂ[X]) (hMonic : p.Monic)
    (hDegree : p.natDegree=m) (c : ℂ) (final : MachineState)
    (h : NLALargeAnnulusChainLoop.Outcome radix m B source arena p
      (2+Nat.clog 2 (100*(m+3))) c final) : Outcome radix m B source arena p c final := by
  rcases h with hSuccess|⟨hTag,hCount,hHistory⟩
  · exact Or.inl hSuccess
  · exact Or.inr (NLALargeAnnulusChainGeometryExecution.produced_terminal_geometry
      p hMonic hDegree c final hTag hCount hHistory)

theorem chainProgram_geometric (radix m B source arena : ℕ) (hRadix : 2≤radix) (hm : 200<m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (NLALargeAnnulusChainProgram.chainProgram radix) ticks initial=some final ∧
      ticks≤NLALargeAnnulusChainExecution.chainClock radix m B ∧
      Halted (NLALargeAnnulusChainProgram.chainProgram radix) final ∧
      final.pc=NLALargeAnnulusChainProgram.address radix 4 ∧
      NLALargeAnnulusChainExecution.Frame radix m B source arena p initial final ∧
      NLALargeAnnulusChainCalls.Metadata m B source arena final ∧
      Outcome radix m B source arena p c final := by
  obtain ⟨ticks,final,he,ht,hh,hp,hf,hmData,ho⟩:=
    NLALargeAnnulusChainExecution.chainProgram_correct radix m B source arena hRadix hm
      p c hMonic hDegree hUnit hC hSeparate initial hpc hM hSource hArena hB hCentre hWords
  exact ⟨ticks,final,he,ht,hh,hp,hf,hmData,interpret_outcome p hMonic hDegree c final ho⟩

theorem chainProgram_in_caller_geometric (before after : Program) (stop : Instruction)
    (radix m B source arena : ℕ) (hRadix : 2≤radix) (hm : 200<m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState)
    (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hB : initial.indices 197=B) (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (embedProgram before (NLALargeAnnulusChainProgram.chainProgram radix)
        after stop) ticks initial=some final ∧
      (embedProgram before (NLALargeAnnulusChainProgram.chainProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+NLALargeAnnulusChainProgram.address radix 4 ∧
      ticks≤NLALargeAnnulusChainExecution.chainClock radix m B ∧
      NLALargeAnnulusChainExecution.Frame radix m B source arena p initial final ∧
      NLALargeAnnulusChainCalls.Metadata m B source arena final ∧
      Outcome radix m B source arena p c final := by
  obtain ⟨ticks,final,he,hFetch,hp,ht,hf,hmData,ho⟩:=
    NLALargeAnnulusChainCaller.chainProgram_in_caller before after stop radix m B source arena
      hRadix hm p c hMonic hDegree hUnit hC hSeparate initial hpc hM hSource hArena hB hCentre hWords
  exact ⟨ticks,final,he,hFetch,hp,ht,hf,hmData,interpret_outcome p hMonic hDegree c final ho⟩

end NLALargeAnnulusChainInterpreted
end
