module

public import SpectralRegularisation.Implementation.PolynomialExpProjectionWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpCapacityPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpControl
open NLAPolynomialExpState NLAPolynomialExpProjection

theorem capacity_prefix_execution (k M N source output B : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B) :
    ∃ final, execute (rootProgram k) (3*Nat.clog 2 (max M N)+16) s=some final ∧
      final.pc=address k 3 ∧ InputData M N source output B final ∧
      final.indices 100=Nat.clog 2 (max M N) ∧ final.indices 103=2^(Nat.clog 2 (max M N)) ∧
      max M N≤2^(Nat.clog 2 (max M N)) ∧ 0<2^(Nat.clog 2 (max M N)) ∧
      2^(Nat.clog 2 (max M N))<2*max 1 (max M N) ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r, 5005≤r → final.indices r=s.indices r) := by
  let ca := prepared k 0 1 cacheAssignments s
  have hEntry : s.pc=address k 0 := by simpa [address] using hpc
  have heCA : execute (rootProgram k) 7 s=some ca := setup_execution k 0 1 cacheAssignments (by decide) rfl s hEntry
  have hCache : InputData M N source output B ca := by
    have hv := cache_values {s with pc := 0}
    exact ⟨hv.1.trans hM,hv.2.1.trans hN,hv.2.2.1.trans hSource,hv.2.2.2.1.trans hOutput,hv.2.2.2.2.trans hB⟩
  have hZero : ca.indices 7=0 := by
    simp [ca,prepared,callResult,NLAToomDFSController.jumpState,relocateState,cacheAssignments,run,applyAssignment,destination,value]
  have heMax := maximum_call k ca (prepared_pc k 0 1 cacheAssignments s) hZero
  let mx := callResult k 1 2 (maximumResult {ca with pc := 0})
  have hMax : mx.indices 105=max M N := by
    simp [mx,callResult,NLAToomDFSController.jumpState,relocateState,maximumResult,hCache.sourceCount,hCache.targetCount]
  have hiMax (r : ℕ) (hLo : 5000≤r) : mx.indices r=ca.indices r := by
    simp [mx,callResult,NLAToomDFSController.jumpState,relocateState,maximumResult,Function.update_of_ne (by omega : r≠105)]
  have hCacheMax : InputData M N source output B mx := InputData.transfer M N source output B ca mx hCache
    (by intro r hLo hHi;exact hiMax r hLo)
  obtain ⟨final,heCap,hpcFinal,hDepth,hCapacity,hLower,hPositive,hUpper,hmCap,hrCap,hiCap⟩ :=
    capacity_call k (max M N) mx (call_pc k 1 2 _) hMax
  have hCacheFinal : InputData M N source output B final := InputData.transfer M N source output B mx final hCacheMax
    (by intro r hLo hHi;exact hiCap r (by omega) (by omega) (by omega) (by omega))
  have hmMax : mx.memory=ca.memory := rfl
  have hrMax : mx.registers=ca.registers := rfl
  have hTrace : execute (rootProgram k) (7+(3+(3*Nat.clog 2 (max M N)+6))) s=some final := by
    rw [execute_add,heCA,Option.bind_some,execute_add,heMax,Option.bind_some,heCap]
  refine ⟨final,?_,hpcFinal,hCacheFinal,hDepth,hCapacity,hLower,hPositive,hUpper,
    hmCap.trans (hmMax.trans (setup_memory k 0 1 cacheAssignments s)),
    hrCap.trans (hrMax.trans (setup_registers k 0 1 cacheAssignments s)),?_⟩
  · simpa only [show 7+(3+(3*Nat.clog 2 (max M N)+6))=3*Nat.clog 2 (max M N)+16 by omega] using hTrace
  · intro r hr
    have hiCache : ca.indices r=s.indices r := by
      apply setup_index
      simp [cacheAssignments,destination]
      omega
    exact (hiCap r (by omega) (by omega) (by omega) (by omega)).trans ((hiMax r (by omega)).trans hiCache)

end NLAPolynomialExpCapacityPrefix
