module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCacheWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerFinish
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup NLABrentKungModularPowerData

theorem finish_trace (radix e exponent pbase mbase B : ℕ) (s : MachineState)
 (hpc : s.pc=address radix 6) (hCache : Cache radix e exponent pbase mbase B 0 s)
 (hZero : s.indices 7=0) :
 ∃ final,execute (powerProgram radix) 6 s=some final ∧ Halted (powerProgram radix) final ∧
   final.pc=address radix 20 ∧ final.indices 0=e ∧ final.indices 16=B ∧
   final.indices 17=workspaceEnd radix e B ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
   (∀ r,22052≤r → final.indices r=s.indices r) := by
 let guarded := branchState radix 7 22017 7 19 s
 have hGuardPc : guarded.pc=address radix 19 := by
   simp only [guarded,branchState,hZero,hCache.remaining,show ¬(0:ℕ)<0 by decide,ite_false]
 have hGuardTrace : execute (powerProgram radix) 1 s=some guarded :=
   branch_execute radix 6 7 22017 7 19 (by decide) rfl s hpc
 let final := prepared radix 19 20 returnAssignments guarded
 have hReturnTrace : execute (powerProgram radix) (returnAssignments.length+1) guarded=some final :=
   setup_execution radix 19 20 returnAssignments (by decide) rfl guarded hGuardPc
 obtain ⟨hCount,hPointer,hEnd⟩ := return_values {guarded with pc := 0}
 refine ⟨final,?_,root_halted radix final rfl,rfl,hCount.trans hCache.degree,
   hPointer.trans hCache.arena,hEnd.trans hCache.workEnd,
   prepared_memory _ _ _ _ _,prepared_registers _ _ _ _ _,?_⟩
 · rw [show 6=1+(returnAssignments.length+1) by rfl,execute_add,hGuardTrace,Option.bind_some,hReturnTrace]
 · intro r hr
   exact prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)

end NLABrentKungModularPowerFinish
