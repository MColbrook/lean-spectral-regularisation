module

public import SpectralRegularisation.Implementation.RootBatchQRScalarPowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def qrSetBase (base : ℚ ⊕ ℕ):Instruction:=match base with | .inl v=>.literal 178206 v 3 | .inr r=>.copy 178206 r 3
def qrBaseValue (base : ℚ ⊕ ℕ) (a : MachineState):ℝ:=match base with | .inl v=>(v:ℝ) | .inr r=>a.registers r
def qrLoadPower (base : ℚ ⊕ ℕ) (exp : ℕ):Program:=[.indexLiteral 178213 0 1,.indexAdd 178212 exp 178213 2,qrSetBase base,.halt]
def qrLoadedPower (a : MachineState) (base : ℚ ⊕ ℕ) (exp : ℕ):MachineState:=
  {a with
    pc:=3
    registers:=Function.update a.registers 178206 (qrBaseValue base a)
    indices:=Function.update (Function.update a.indices 178213 0) 178212 (a.indices exp)}
def qrSavePower (dst : ℕ):Program:=[.copy dst 178205 1,.halt]
def qrParameterPower (base : ℚ ⊕ ℕ) (exp dst : ℕ):=sequenceProgram (qrLoadPower base exp) (sequenceProgram qrPower (qrSavePower dst))
theorem qr_parameter_power (a : MachineState) (pc : a.pc=0) (base : ℚ ⊕ ℕ) (exp dst : ℕ) (ne : exp≠178213) :
    ∃ f,execute (qrParameterPower base exp dst) (3*a.indices exp+10) a=some f ∧ Halted (qrParameterPower base exp dst) f ∧
      f.registers dst=(qrBaseValue base a)^(a.indices exp) ∧ f.memory=a.memory ∧
      (∀ k,k<178210 → f.indices k=a.indices k) ∧ (∀ k,k≠dst → k<178205 → f.registers k=a.registers k):=by
  have init : execute (qrLoadPower base exp) 3 a=some (qrLoadedPower a base exp):=by
    cases base <;> simp [execute,step,qrLoadPower,qrSetBase,qrLoadedPower,qrBaseValue,pc,Function.update_of_ne ne]
  have ih : Halted (qrLoadPower base exp) (qrLoadedPower a base exp):=rfl
  let c:={qrLoadedPower a base exp with pc:=0}
  obtain ⟨go,stop⟩:=qr_power c rfl
  let g:={qrPowerState c (c.indices 178212) 6 with pc:=0}
  let f:={g with pc:=1,registers:=Function.update g.registers dst (g.registers 178205)}
  have ex : execute (qrSavePower dst) 1 g=some f:=by simp [execute,step,qrSavePower,g,f]
  have hh : Halted (qrSavePower dst) f:=rfl
  have r:=execute_sequence _ _ _ _ _ _ _ init ih (execute_sequence _ _ _ _ _ _ _ go stop ex)
  have count : c.indices 178212=a.indices exp:=by simp [c,qrLoadedPower]
  rw [count] at r
  rw [show 3+1+(3*a.indices exp+4+1+1)=3*a.indices exp+10 by omega] at r
  refine ⟨_,r,halted_sequence _ _ _ (halted_sequence qrPower (qrSavePower dst) _ hh),?_,rfl,?_,?_⟩
  · change f.registers dst=_;simp [f,g,qrPowerState,c,qrLoadedPower]
  · intro k low;change f.indices k=_;have e0 : k≠178210:=by omega
    have e1 : k≠178211:=by omega
    have e2 : k≠178212:=by omega
    have e3 : k≠178213:=by omega
    simp [f,g,qrPowerState,c,qrLoadedPower,Function.update_of_ne e0,Function.update_of_ne e1,Function.update_of_ne e2,Function.update_of_ne e3]
  · intro k neq low;change f.registers k=_;have e0 : k≠178205:=by omega
    have e1 : k≠178206:=by omega
    simp [f,g,qrPowerState,c,qrLoadedPower,Function.update_of_ne neq,Function.update_of_ne e0,Function.update_of_ne e1]
end NLARootBatch.Packed
end
