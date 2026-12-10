module

public import SpectralRegularisation.Implementation.RootSeedMonicTableSetupWork
public import SpectralRegularisation.Implementation.RootSeedMonicTableMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedMonicTableMachine
open DeterministicSpectralRegularisation

theorem next_data {initial s : MachineState} {j : ℕ} (h : LoopData initial s j)
    (hsep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16)
    (hj : j < initial.indices 0) : LoopData initial (nextState initial s j) (j+1) :=by
  constructor
  · rfl
  · simpa [nextState,Function.update_apply] using h.count
  · simpa [nextState,Function.update_apply] using h.source
  · simpa [nextState,Function.update_apply] using h.target
  · simp [nextState,Function.update_apply]
  · simpa [nextState,Function.update_apply] using h.one
  · simpa [nextState,Function.update_apply] using h.two
  · simp [nextState,Function.update_apply];ring
  · simp [nextState,Function.update_apply];ring
  · simpa [nextState,Function.update_apply] using h.zero
  · intro i hi
    change NLAPolynomialDegree.readComplex
      (writePair s.memory (initial.indices 16+2*j)
        (-NLAPolynomialDegree.readComplex s.memory (initial.indices 15) j))
      (initial.indices 16) i=_
    have hij : i ≤ j:=by omega
    rcases lt_or_eq_of_le hij with hij|rfl
    · exact (writePair_before _ _ _ _ _ hij).trans (h.words i hij)
    · have hSource:=NLARootSeedKrylovMachine.span_read initial s (initial.indices 16) i
        (initial.indices 15) (initial.indices 0) h.outside (Or.inl hsep) i hj
      exact (writePair_at _ _ _ _).trans (congrArg (fun z : ℂ => -z) hSource)
  · intro addr ha
    change writePair s.memory (initial.indices 16+2*j)
      (-NLAPolynomialDegree.readComplex s.memory (initial.indices 15) j) addr=_
    exact (writePair_outside _ _ _ addr (by omega)).trans (h.outside addr (by omega))
  · intro i hi
    have hEq : (nextState initial s j).indices i=s.indices i :=by
      simp [nextState,Function.update_apply,show i ≠ 1 by omega,show i ≠ 17 by omega,
        show i ≠ 18 by omega,show i ≠ 19 by omega]
    exact hEq.trans (h.indices i hi)
  · intro r hr
    have hEq : (nextState initial s j).registers r=s.registers r :=by
      simp [nextState,Function.update_apply,show r ≠ 0 by omega,show r ≠ 1 by omega,
        show r ≠ 3 by omega,show r ≠ 4 by omega]
    exact hEq.trans (h.reals r hr)

theorem loop_execute (initial : MachineState)
    (hsep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16) :
    ∀j, j ≤ initial.indices 0 →
      ∃f, execute monicProgram (13*j) (setupState initial)=some f ∧ LoopData initial f j :=by
  intro j
  induction j with
  | zero =>
    intro hj
    exact ⟨setupState initial,rfl,setup_data initial⟩
  | succ j ih =>
    intro hj
    obtain ⟨s,he,hs⟩:=ih (by omega)
    have hStep:=step_execute hs (by omega)
    have hNext:=next_data hs hsep (by omega)
    refine ⟨nextState initial s j,?_,hNext⟩
    have hComp:=NLAScalarTrialSelector.execute_trans monicProgram (13*j) 13
      (setupState initial) s (nextState initial s j) he hStep
    simpa only [Nat.mul_succ] using hComp

end NLARootSeedMonicTableMachine
end
