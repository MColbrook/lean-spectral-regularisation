module

public import SpectralRegularisation.Implementation.RootSeedConjugationMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedConjugationMachine
open DeterministicSpectralRegularisation NLARootSeedStages

def finalState (initial z : MachineState) : MachineState :=
  shiftedFinal sources {restoredState initial {z with pc:=0} with pc:=0}

structure Output (s f : MachineState) : Prop where
  count : f.indices 0=s.indices 0
  hbase : f.indices 15=s.indices 15
  ubase : f.indices 16=s.indices 16
  vbase : f.indices 17=s.indices 17
  kbase : f.indices 18=s.indices 18
  wbase : f.indices 19=s.indices 19
  bbase : f.indices 20=s.indices 20
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory
  umatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) s.memory
  vmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory
  kmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) s.memory
  perturbation : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory*
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) s.memory
  basis : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) s.memory
  outside : ∀addr,
    (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
    f.memory addr=s.memory addr
  indices : ∀i, 62100 ≤ i → f.indices i=s.indices i
  reals : ∀r, 10 ≤ r → f.registers r=s.registers r

theorem final_fields (s z : MachineState) :
    (finalState s z).memory=z.memory ∧ (finalState s z).registers=z.registers ∧
    (finalState s z).indices 0=s.indices 0 ∧
    (finalState s z).indices 15=s.indices 15 ∧
    (finalState s z).indices 16=s.indices 16 ∧
    (finalState s z).indices 17=s.indices 17 ∧
    (finalState s z).indices 18=s.indices 18 ∧
    (finalState s z).indices 19=s.indices 19 ∧
    (finalState s z).indices 20=s.indices 20 :=by
  have h:=shiftedFinal_fields sources {restoredState s {z with pc:=0} with pc:=0}
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (congrFun h.2.2 0).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 15).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 16).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 17).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 18).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 19).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 20).trans (by simp [restoredState,Function.update_apply])

theorem final_high (s z : MachineState) (i : ℕ) (hi : 62100 ≤ i) :
    (finalState s z).indices i=z.indices i :=by
  have h:=shiftedFinal_fields sources {restoredState s {z with pc:=0} with pc:=0}
  exact (congrFun h.2.2 i).trans (by
    simp [restoredState,Function.update_apply,show i ≠ 0 by omega,show i ≠ 15 by omega,
      show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega,
      show i ≠ 19 by omega,show i ≠ 20 by omega])

end NLARootSeedConjugationMachine
end
