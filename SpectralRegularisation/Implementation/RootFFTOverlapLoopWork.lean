module

public import SpectralRegularisation.Implementation.RootFFTOverlapInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate

theorem loop_execute (L b source output : ℕ) (initial : MachineState)
    (remaining : ℕ) :
    ∀q s,q+remaining=L-1 → Valid L b source output initial q s →
      ∃ticks,∃f,execute loopProgram ticks s=some f ∧ Halted loopProgram f ∧
        ticks ≤ remaining*(44*b+15)+1 ∧ Result L b source output initial f := by
  induction remaining with
  | zero =>
    intro q s hq hs
    have hq' : q=L-1 := by omega
    obtain ⟨he,hh⟩:=loop_finish_execute s hs.pc_eq (by
      rw [hs.cache.limitWord,hs.cache.counter,hq'])
    refine ⟨1,{s with pc:=37},he,hh,by simp,?_⟩
    constructor
    · intro j hj
      exact (hs.values j hj).trans (by rw [hq'])
    · exact hs.memoryFrame
    · exact hs.indexFrame
    · exact hs.realFrame
  | succ remaining ih =>
    intro q s hq hs
    have hactive : q < L-1 := by omega
    obtain ⟨tb,u,heBody,htBody,ho,hpu⟩:=
      body_execute L b source output q s hs.pc_eq hs.cache hactive
    have hu:=body_valid hs hactive ho hpu
    obtain ⟨tt,f,heTail,hh,htTail,hResult⟩:=
      ih (q+1) u (by omega) hu
    refine ⟨tb+tt,f,?_,hh,?_,hResult⟩
    · rw [execute_add,heBody,Option.bind_some]
      exact heTail
    · nlinarith

theorem loop_from_zero (L b source output : ℕ) (initial s : MachineState)
    (hs : Valid L b source output initial 0 s) :
    ∃ticks,∃f,execute loopProgram ticks s=some f ∧ Halted loopProgram f ∧
      ticks ≤ (L-1)*(44*b+15)+1 ∧ Result L b source output initial f :=
  loop_execute L b source output initial (L-1) 0 s (by omega) hs

end NLARootFFTOverlapDecoder
end
