module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesArgumentsWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesLayout NLABrentKungPowerFamiliesArguments

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem return_values (radix e source mbase B : ℕ) (s : MachineState)
    (h : CacheValues e source mbase B s) (hEnd : s.indices 17=workspaceEnd radix e B) :
    let ready := prepared radix 10 11 returnAssignments s
    ready.indices 0=e ∧ ready.indices 1=side e ∧ ready.indices 15=babyBase e B ∧
      ready.indices 16=transposeBase e B ∧ ready.indices 17=laurentBase e B ∧
      ready.indices 18=workBase e B ∧ ready.indices 19=workspaceEnd radix e B := by
  have hE := cache_entry e source mbase B 10000 e s h (by simp [cachePairs])
  have hSide := cache_entry e source mbase B 10020 (side e) s h (by simp [cachePairs])
  have hBaby := cache_entry e source mbase B 10030 (babyBase e B) s h (by simp [cachePairs])
  have hTranspose := cache_entry e source mbase B 10032 (transposeBase e B) s h (by simp [cachePairs])
  have hLaurent := cache_entry e source mbase B 10033 (laurentBase e B) s h (by simp [cachePairs])
  have hWork := cache_entry e source mbase B 10034 (workBase e B) s h (by simp [cachePairs])
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    returnAssignments,run,applyAssignment,value,destination,hE,hSide,hBaby,hTranspose,hLaurent,hWork,hEnd]

end NLABrentKungPowerFamiliesReturn
