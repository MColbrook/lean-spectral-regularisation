module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerConstantWork

@[expose] public section

/-! Actual final addition and charged output metadata, inside the same fixed
program as the modular-square loop. No final row or return trace is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerFinish
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerData NLADyadicRecoveryPowerConstant

theorem finish_execute (radix m K source B : ℕ) (p : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address radix 7)
    (hCache : Cache radix m K source B K s)
    (hWords : ∀ i < m,readComplex s.memory B i=p.coeff i) :
    ∃ final,execute (rootProgram radix) 9 s=some final ∧
      Halted (rootProgram radix) final ∧ final.pc=address radix 9 ∧
      final.indices 0=m ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix m B ∧
      (∀ i < m,readComplex final.memory B i=(1+p).coeff i) ∧
      (∀ x,x≠B → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → final.indices r=s.indices r) ∧
      (∀ r,2≤r → final.registers r=s.registers r) := by
  let v:=constantState {s with pc:=0}
  let u:=callResult radix 7 8 v
  let final:=prepared radix 8 9 returnAssignments u
  have hConstant : execute (rootProgram radix) 5 s=some u :=
    execute_call radix 7 8 constantProgram (by decide) rfl s v hpc 4
      (constant_execute {s with pc:=0} rfl) (constant_halted {s with pc:=0})
  have hReturn : execute (rootProgram radix) 4 u=some final := by
    exact prepared_execute radix 8 9 returnAssignments (by decide) rfl u rfl
  have hAll:=NLAScalarTrialSelector.execute_trans _ 5 4 s u final hConstant hReturn
  have hFinalPc : final.pc=address radix 9:=rfl
  refine ⟨final,hAll,root_halted radix final hFinalPc,hFinalPc,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [final,prepared,callResult,relocateState,returnAssignments,run,applyAssignment,
      destination,value,u,v,constantState,hCache.dimension,hCache.zero]
  · simp [final,prepared,callResult,relocateState,returnAssignments,run,applyAssignment,
      destination,value,u,v,constantState,hCache.output,hCache.zero]
  · simp [final,prepared,callResult,relocateState,returnAssignments,run,applyAssignment,
      destination,value,u,v,constantState,hCache.frontier,hCache.zero]
  · change ∀ i < m,readComplex (run returnAssignments {u with pc:=0}).memory B i=(1+p).coeff i
    rw [run_memory]
    exact constant_words m B p {s with pc:=0} hCache.output hWords
  · intro x hx
    change (run returnAssignments {u with pc:=0}).memory x=s.memory x
    rw [run_memory]
    exact constant_memory_frame {s with pc:=0} x (by simpa only [hCache.output] using hx)
  · intro r hr
    change (run returnAssignments {u with pc:=0}).indices r=s.indices r
    have hOut : ∀ a∈returnAssignments,r≠destination a := by
      intro a ha
      simp [returnAssignments] at ha
      rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
    rw [run_index_outside _ _ _ hOut]
    rfl
  · intro r hr
    change (run returnAssignments {u with pc:=0}).registers r=s.registers r
    rw [run_reals]
    exact constant_real_frame {s with pc:=0} r hr

end NLADyadicRecoveryPowerFinish
end
