module

public import SpectralRegularisation.Implementation.RootSeedMonicTableStepWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedMonicTableMachine
open DeterministicSpectralRegularisation

structure Output (initial f : MachineState) : Prop where
  count : f.indices 0=initial.indices 0
  source : f.indices 15=initial.indices 15
  target : f.indices 16=initial.indices 16
  words : ∀j, j ≤ initial.indices 0 →
    NLAPolynomialDegree.readComplex f.memory (initial.indices 16) j=
      if j < initial.indices 0 then -NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) j else 1
  outside : NLARootSeedKrylovMachine.SpanFrame initial f (initial.indices 16) (initial.indices 0+1)
  indices : ∀i, 20 ≤ i → f.indices i=initial.indices i
  reals : ∀r, 5 ≤ r → f.registers r=initial.registers r

theorem exit_data {initial s : MachineState} (h : LoopData initial s (initial.indices 0)) :
    Output initial (exitState initial s) :=by
  constructor
  · simpa [exitState,Function.update_apply] using h.count
  · simpa [exitState,Function.update_apply] using h.source
  · simpa [exitState,Function.update_apply] using h.target
  · intro j hj
    change NLAPolynomialDegree.readComplex
      (writePair s.memory (initial.indices 16+2*initial.indices 0) 1)
      (initial.indices 16) j=_
    by_cases hlt : j < initial.indices 0
    · rw [if_pos hlt]
      exact (writePair_before _ _ _ _ _ hlt).trans (h.words j hlt)
    · have heq : j=initial.indices 0:=by omega
      subst j
      rw [if_neg (by omega)]
      exact writePair_at _ _ _ _
  · intro addr ha
    change writePair s.memory (initial.indices 16+2*initial.indices 0) 1 addr=_
    exact (writePair_outside _ _ _ addr (by omega)).trans (h.outside addr (by omega))
  · intro i hi
    have hEq : (exitState initial s).indices i=s.indices i :=by
      simp [exitState,Function.update_apply,show i ≠ 19 by omega]
    exact hEq.trans (h.indices i hi)
  · intro r hr
    have hEq : (exitState initial s).registers r=s.registers r :=by
      simp [exitState,Function.update_apply,show r ≠ 3 by omega,show r ≠ 4 by omega]
    exact hEq.trans (h.reals r hr)

theorem monicProgram_correct (s : MachineState) (hpc : s.pc=0)
    (hsep : s.indices 15+2*s.indices 0 ≤ s.indices 16) :
    ∃f, execute monicProgram (13*s.indices 0+13) s=some f ∧ Halted monicProgram f ∧ Output s f :=by
  obtain ⟨u,heU,hU⟩:=loop_execute s hsep (s.indices 0) (by omega)
  have heSetup:=setup_execute s hpc
  obtain ⟨heExit,hhExit⟩:=exit_execute hU
  have hFirst:=NLAScalarTrialSelector.execute_trans monicProgram 7 (13*s.indices 0)
    s (setupState s) u heSetup heU
  have hFinal:=NLAScalarTrialSelector.execute_trans monicProgram (7+13*s.indices 0) 6
    s u (exitState s u) hFirst heExit
  refine ⟨exitState s u,?_,hhExit,exit_data hU⟩
  simpa only [show 7+13*s.indices 0+6=13*s.indices 0+13 by omega] using hFinal

end NLARootSeedMonicTableMachine
end
