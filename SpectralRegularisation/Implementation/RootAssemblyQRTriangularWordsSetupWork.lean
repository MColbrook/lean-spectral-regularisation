module

public import SpectralRegularisation.Implementation.RealWordAddWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

def triRoute:Program:=[.indexLiteral 94 0 1,.indexAdd 0 178101 178101 2,.indexAdd 15 178153 94 3,
  .indexAdd 16 178151 94 4,.indexAdd 17 31 94 5,.indexAdd 109 31 94 6,.indexAdd 110 31 0 7,.halt]

def triReady (s:MachineState):MachineState:=
 {s with
   pc := 7
   indices :=Function.update (Function.update (Function.update (Function.update (Function.update
     (Function.update (Function.update s.indices 94 0) 0 (s.indices 178101+s.indices 178101))
     15 (s.indices 178153)) 16 (s.indices 178151)) 17 (s.indices 31)) 109 (s.indices 31))
     110 (s.indices 31+(s.indices 178101+s.indices 178101))}

def triTail:Program:=[.write 110 14 1,.indexLiteral 93 1 2,.indexAdd 92 110 93 3,
  .literal 11 0 4,.write 92 11 5,.indexAdd 31 92 93 6,.halt]

def triDone (s:MachineState):MachineState:=
 {s with
   pc := 6
   indices :=Function.update (Function.update (Function.update s.indices 93 1) 92 (s.indices 110+1)) 31 (s.indices 110+1+1)
   registers :=Function.update s.registers 11 0
   memory :=Function.update (Function.update s.memory (s.indices 110) (s.registers 14)) (s.indices 110+1) 0}

theorem tri_route (s:MachineState) (pc:s.pc=0):execute triRoute 7 s=some (triReady s) ∧ Halted triRoute (triReady s):=by
  exact ⟨by simp [triReady,triRoute,execute,step,pc],rfl⟩

theorem tri_arguments (s:MachineState):
    (triReady s).indices 0=2*s.indices 178101 ∧ (triReady s).indices 15=s.indices 178153 ∧
    (triReady s).indices 16=s.indices 178151 ∧ (triReady s).indices 17=s.indices 31 ∧ (triReady s).indices 109=s.indices 31 ∧
    (triReady s).indices 110=s.indices 31+2*s.indices 178101 ∧
    (∀ (i : ℕ), 95 ≤ i → i≠109 → i≠110 → (triReady s).indices i=s.indices i):=by
  refine ⟨by simp [triReady,two_mul],by simp [triReady],by simp [triReady],by simp [triReady],by simp [triReady],
    by simp [triReady,two_mul],?_⟩
  intro i hi n₁ n₂
  simp [triReady,Function.update_of_ne (by omega:i≠0),Function.update_of_ne (by omega:i≠15),
    Function.update_of_ne (by omega:i≠16),Function.update_of_ne (by omega:i≠17),
    Function.update_of_ne (by omega:i≠94),Function.update_of_ne n₁,Function.update_of_ne n₂]

theorem tri_tail (s:MachineState) (pc:s.pc=0):execute triTail 6 s=some (triDone s) ∧ Halted triTail (triDone s):=by
  exact ⟨by simp [triDone,triTail,execute,step,pc],rfl⟩
end NLARootMixedQR
end
