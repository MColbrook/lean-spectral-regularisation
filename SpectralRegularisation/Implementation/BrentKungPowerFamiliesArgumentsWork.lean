module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesLayoutWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesSetup NLABrentKungPowerFamiliesLayout

theorem cache_entry (e source mbase B r v : ℕ) (s : MachineState)
    (h : CacheValues e source mbase B s) (hp : (r,v)∈cachePairs e source mbase B) :
    s.indices r=v := h (r,v) hp

theorem prepared_cache (radix b next e source mbase B : ℕ) (args : List Assignment) (s : MachineState)
    (h : CacheValues e source mbase B s)
    (hOut : ∀ r,10000≤r → r≤10051 → ∀ a∈args,r≠destination a) :
    CacheValues e source mbase B (prepared radix b next args s) := by
  exact h.transfer e source mbase B (by intro r hr hu;exact prepared_index radix b next r args s (hOut r hr hu))

set_option maxRecDepth 8192 in
theorem giant_values (radix e source mbase B : ℕ) (s : MachineState)
    (h : CacheValues e source mbase B s) :
    NLABrentKungPowerTableData.Inputs e (side e-1) (giantGeneratorBase e B) mbase
      (giantBase e B) (workBase e B) (prepared radix 4 5 giantAssignments s) := by
  have hE := cache_entry e source mbase B 10000 e s h (by simp [cachePairs])
  have hSteps := cache_entry e source mbase B 10023 (side e-1) s h (by simp [cachePairs])
  have hSource := cache_entry e source mbase B 10035 (giantGeneratorBase e B) s h (by simp [cachePairs])
  have hM := cache_entry e source mbase B 10002 mbase s h (by simp [cachePairs])
  have hTable := cache_entry e source mbase B 10031 (giantBase e B) s h (by simp [cachePairs])
  have hWork := cache_entry e source mbase B 10034 (workBase e B) s h (by simp [cachePairs])
  constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    giantAssignments,run,applyAssignment,value,destination,hE,hSteps,hSource,hM,hTable,hWork]

set_option maxRecDepth 8192 in
theorem transpose_values (radix e source mbase B : ℕ) (s : MachineState)
    (h : CacheValues e source mbase B s) :
    let ready := prepared radix 6 7 transposeAssignments s
    ready.indices 3200=side e ∧ ready.indices 3201=e ∧
      ready.indices 3202=babyBase e B ∧ ready.indices 3203=transposeBase e B := by
  have hE := cache_entry e source mbase B 10000 e s h (by simp [cachePairs])
  have hSide := cache_entry e source mbase B 10020 (side e) s h (by simp [cachePairs])
  have hSource := cache_entry e source mbase B 10030 (babyBase e B) s h (by simp [cachePairs])
  have hOutput := cache_entry e source mbase B 10032 (transposeBase e B) s h (by simp [cachePairs])
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    transposeAssignments,run,applyAssignment,value,destination,hE,hSide,hSource,hOutput]

set_option maxRecDepth 8192 in
theorem laurent_values (radix e source mbase B : ℕ) (s : MachineState)
    (h : CacheValues e source mbase B s) :
    NLABrentKungLaurentTableData.Inputs e (side e) (giantBase e B) mbase
      (laurentBase e B) (workBase e B) (prepared radix 8 9 laurentAssignments s) := by
  have hE := cache_entry e source mbase B 10000 e s h (by simp [cachePairs])
  have hSide := cache_entry e source mbase B 10020 (side e) s h (by simp [cachePairs])
  have hSource := cache_entry e source mbase B 10031 (giantBase e B) s h (by simp [cachePairs])
  have hM := cache_entry e source mbase B 10002 mbase s h (by simp [cachePairs])
  have hOutput := cache_entry e source mbase B 10033 (laurentBase e B) s h (by simp [cachePairs])
  have hWork := cache_entry e source mbase B 10034 (workBase e B) s h (by simp [cachePairs])
  constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    laurentAssignments,run,applyAssignment,value,destination,hE,hSide,hSource,hM,hOutput,hWork]

end NLABrentKungPowerFamiliesArguments
