module

public import SpectralRegularisation.Implementation.BrentKungRawPowerPositiveWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerFinish
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry
 NLABrentKungRawPowerData

theorem return_execution (radix NW NV wbase vbase e B : ℕ)
 (s : MachineState) (hpc : s.pc=address radix 10)
 (hCache : Cache radix NW NV wbase vbase e B s) :
 ∃ final,execute (rawPowerProgram radix) 7 s=some final ∧
   Halted (rawPowerProgram radix) final ∧ final.pc=address radix 11 ∧
   final.indices 0=e ∧ final.indices 16=powerArena radix NW NV e B ∧
   final.indices 17=workspaceEnd radix NW NV e B ∧ final.indices 18=B ∧ final.indices 19=e+1 ∧
   final.memory=s.memory ∧ final.registers=s.registers ∧
   (∀ r,23200≤r → final.indices r=s.indices r) := by
 let final := prepared radix 10 11 returnAssignments s
 have hTrace := setup_execution radix 10 11 returnAssignments (by decide) rfl s hpc
 have hPc : final.pc=address radix 11 := rfl
 obtain ⟨hCount,hBase,hEnd,hM,hMq⟩ := return_values {s with pc := 0}
 refine ⟨final,?_,root_halted radix final hPc,hPc,
   hCount.trans hCache.degreeValue,hBase.trans hCache.powerBase,hEnd.trans hCache.workEnd,
   hM.trans hCache.arena,hMq.trans hCache.trueCount,
   prepared_memory _ _ _ _ _,prepared_registers _ _ _ _ _,?_⟩
 · change execute (rawPowerProgram radix) 7 s=some (prepared radix 10 11 returnAssignments s)
   simpa only [returnAssignments,List.length_cons,List.length_nil,Nat.reduceAdd] using hTrace
 · intro r hr
   exact prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)

end NLABrentKungRawPowerFinish
