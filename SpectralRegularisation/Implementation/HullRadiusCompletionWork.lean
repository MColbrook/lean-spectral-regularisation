module

/- Complete actual arrays from the computed hull, including zero roots,
   both ordered endpoint lists, every source interval promise and full clock.
   Roots and finite rank partitions are ghost output interpretation only. -/
public import SpectralRegularisation.Implementation.HullRadiusCompletionProgramWork
public import SpectralRegularisation.Implementation.HullRadiusCompletionMemoryWork
public import SpectralRegularisation.Implementation.ComputedHullArrayFullContractWork
public import SpectralRegularisation.Implementation.RootRadiusArrayOrderWork
public import SpectralRegularisation.Implementation.HullRadiusCompletionCostWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLAHullRadiusCompletion
open Polynomial DeterministicSpectralRegularisation NLAUpperHullGeometry
open NLAHullWordStack NLAHullIndexShift NLACoefficientHull NLAMahlerTropicalBand
open NLACoefficientRootRadius NLAHullRadiusArrayLoop NLAComputedHullArrayValid
open NLAComputedHullBoundaries NLAZeroHullPrefixExecution NLAZeroHullPrefixMemory
open NLAHullRadiusCompletionProgram NLAHullRadiusCompletionMemory
open NLARootRadiusNumerics NLARootRadiusEndpoints NLARootRadiusEndpointContract
open NLARootRadiusArrayOrder NLAFilledHullArrayValues
open NLARadiusEndpointBlockWriter (fillPairs fillPairs_frame)

def joinedRadius {n : ℕ} (k : ℕ) (z : Fin n → ℂ) (i : ℕ) : ℝ :=
  if i < k then 0 else if hi : i-k < n then ‖z ⟨i-k,hi⟩‖ else 0

theorem completionProgram_correct (c : ArrayInputs) (hm : 2 ≤ c.m)
    (hN : 2^38*c.m^3 ≤ c.N) (hNUpper : c.N < 2^39*c.m^3)
    (n k : ℕ) (hDimension : k+n = c.m) (leading : ℂ) (hc : leading ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (hRootCap : ∀ j, ‖z j‖ ≤ 17)
    (stack : List WordVertex)
    (hHull : stack.map toLogVertex =
      (coefficientHull (rootProduct leading (fun j => z j^c.N))).map (shift k))
    (hPositive : ∀ v ∈ stack, 0 < v.2) (hLayout : HullLayout c stack.length)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m)
    (hLeftWork : c.leftBase+c.m ≤ c.workBase) (hRightWork : c.rightBase+c.m ≤ c.workBase)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 170 = stack.length) (hStack : initial.indices 171 = c.stackBase)
    (hExponent : initial.indices 190 = c.N) (hM : initial.indices 195 = c.m)
    (hWork : initial.indices 196 = c.workBase) (hB : initial.indices 197 = c.B)
    (hLeft : initial.indices 198 = c.leftBase) (hRight : initial.indices 199 = c.rightBase)
    (hRep : StackRep initial.memory c.stackBase stack) :
    ∃ steps final, execute completionProgram steps initial = some final ∧ Halted completionProgram final ∧
      final.pc = 342 ∧
      (∀ i < k, final.memory (c.leftBase+i) = 0 ∧
        final.memory (c.rightBase+i) = (1+relativeRadiusError c.m)*threshold c.B) ∧
      (∀ i < c.m, EndpointSpec c.m c.B (joinedRadius k z i)
        (final.memory (c.leftBase+i)) (final.memory (c.rightBase+i))) ∧
      Monotone (fun i : Fin c.m => final.memory (c.leftBase+i.val)) ∧
      Monotone (fun i : Fin c.m => final.memory (c.rightBase+i.val)) ∧
      (∃ cut ≤ c.m,
        (∀ i < cut, final.memory (c.leftBase+i) = 0 ∧
          final.memory (c.rightBase+i) = (1+relativeRadiusError c.m)*threshold c.B) ∧
        (∀ i, cut ≤ i → i < c.m → 0 < final.memory (c.leftBase+i) ∧
          final.memory (c.rightBase+i)/final.memory (c.leftBase+i) ≤ 1+4*relativeRadiusError c.m)) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ r, 3508 ≤ r → final.indices r = initial.indices r) ∧
      (∀ r, 227 ≤ r → final.registers r = initial.registers r) ∧
      steps ≤ 30000*c.m*(Nat.clog 2 c.m+Nat.clog 2 (c.B+2)+1)^2 := by
  have hk : k ≤ c.m := by omega
  have hValid := computed_hull_valid c hm hN n k hDimension leading hc z hz hRootOrder hRootCap
    stack hHull hPositive
  have hBottom := computed_hull_endsAt _ k stack hHull
  obtain ⟨tz,atReturn,heZ,hStopZ,hpcZ,hCountZ,hMemoryZ,hIndicesZ,hRegistersZ,hClockZ⟩ :=
    NLAZeroHullPrefixCaller.prefixProgram_from_stored_hull []
      (NLAHullRadiusArrayControl.arrayProgram.map (relocateInstruction 79 .halt)) (.copy 0 0 79)
      k c.m c.B c.stackBase c.leftBase c.rightBase hm _ stack hHull initial hpc hStack hM hB hLeft hRight hRep
  rw [←completion_as_zero] at heZ hStopZ
  let ready := arrayReady atReturn
  have heReturn : execute completionProgram 1 atReturn = some ready := return_execute atReturn hStopZ
  have hReadyMemory : ready.memory = fillPairs initial.memory c.leftBase c.rightBase 0 k 0
      ((1+relativeRadiusError c.m)*threshold c.B) := hMemoryZ
  have hReadyIndices (r : ℕ) (hr : r ∈ [170,171,190,195,196,197,198,199]) :
      ready.indices r = initial.indices r := hIndicesZ r (endpoint_indices_protected r hr)
  have hReadyRep : StackRep ready.memory c.stackBase stack := by
    rw [hReadyMemory]
    exact prefix_writes_preserve_hull c k hk stack hLayout initial.memory _ _ hRep
  obtain ⟨ta,final,heA,hhA,hpcA,hSpecA,hMonoLA,hMonoUA,hUpperFloor,hMemoryA,hFrameA,hIndicesA,hRegistersA,hClockA⟩ :=
    NLAComputedHullArrayFullContract.arrayProgram_full_contract beforeArray [] .halt c hm hN hNUpper
      n k hDimension leading hc z hz hRootOrder hRootCap stack hHull hPositive hLayout hSeparate hLeftWork hRightWork
      ready (by simp [ready,arrayReady,beforeArray_length])
      ((hReadyIndices 170 (by simp)).trans hCount) ((hReadyIndices 171 (by simp)).trans hStack)
      ((hReadyIndices 190 (by simp)).trans hExponent) ((hReadyIndices 195 (by simp)).trans hM)
      ((hReadyIndices 196 (by simp)).trans hWork) ((hReadyIndices 197 (by simp)).trans hB)
      ((hReadyIndices 198 (by simp)).trans hLeft) ((hReadyIndices 199 (by simp)).trans hRight) hReadyRep
  change execute completionProgram ta ready = some final at heA
  change Halted completionProgram final at hhA
  have hFinalPc : final.pc = 342 := by simpa only [beforeArray_length] using hpcA
  have hReadyValues : ∀ i < k, ready.memory (c.leftBase+i) = 0 ∧
      ready.memory (c.rightBase+i) = (1+relativeRadiusError c.m)*threshold c.B := by
    rw [hReadyMemory]
    exact prefix_pair_values c k hk hSeparate initial.memory _ _
  have hZeroValues := edge_loop_preserves_zero_prefix c k hk stack hValid hBottom hSeparate
    hLeftWork hRightWork ready.memory final.memory 0 ((1+relativeRadiusError c.m)*threshold c.B) hReadyValues hMemoryA
  have hSpec : ∀ i < c.m, EndpointSpec c.m c.B (joinedRadius k z i)
      (final.memory (c.leftBase+i)) (final.memory (c.rightBase+i)) := by
    intro i hi
    by_cases hiK : i < k
    · rw [(hZeroValues i hiK).1,(hZeroValues i hiK).2]
      simpa only [joinedRadius,if_pos hiK] using zero_endpoint_spec c.m c.B hm
    · have hj : i-k < n := by omega
      let j : Fin n := ⟨i-k,hj⟩
      have hEq : k+j.val = i := by dsimp [j];omega
      simpa only [joinedRadius,if_neg hiK,dif_pos hj,hEq] using hSpecA j
  have hMonoL : Monotone (fun i : Fin c.m => final.memory (c.leftBase+i.val)) :=
    two_segment_monotone c.m n k hDimension (fun i => final.memory (c.leftBase+i)) 0
      (fun i hi => (hZeroValues i hi).1) hMonoLA (fun j => EndpointSpec.lower_nonnegative (hSpecA j))
  have hMonoU : Monotone (fun i : Fin c.m => final.memory (c.rightBase+i.val)) :=
    two_segment_monotone c.m n k hDimension (fun i => final.memory (c.rightBase+i))
      ((1+relativeRadiusError c.m)*threshold c.B) (fun i hi => (hZeroValues i hi).2) hMonoUA hUpperFloor
  have hCut := ordered_endpoint_initial_segment c.m c.B (joinedRadius k z)
    (fun i => final.memory (c.leftBase+i)) (fun i => final.memory (c.rightBase+i)) hSpec hMonoL
  have hFrame (x : ℕ) (hW : OutsideWork c x) (hL : x < c.leftBase ∨ c.leftBase+c.m ≤ x)
      (hU : x < c.rightBase ∨ c.rightBase+c.m ≤ x) : final.memory x = initial.memory x := by
    rw [hFrameA x hW hL hU,hReadyMemory]
    exact fillPairs_frame initial.memory c.leftBase c.rightBase 0 k _ _ x (by omega) (by omega)
  have hIndices (r : ℕ) (hr : 3508 ≤ r) : final.indices r = initial.indices r :=
    (hIndicesA r (by omega)).trans (hIndicesZ r (by
      simp only [ProtectedIndex,List.mem_cons,List.not_mem_nil,or_false,not_or];omega))
  have hRegisters (r : ℕ) (hr : 227 ≤ r) : final.registers r = initial.registers r :=
    (hRegistersA r hr).trans (hRegistersZ r (by omega))
  have hTrace : execute completionProgram (tz+1+ta) initial = some final := by
    rw [execute_add,execute_add,heZ,Option.bind_some,heReturn,Option.bind_some,heA]
  have hCost := NLAHullRadiusCompletionCost.joined_clock_bound k c.m c.B tz ta hm hk hClockZ hClockA
  exact ⟨tz+1+ta,final,hTrace,hhA,hFinalPc,hZeroValues,hSpec,hMonoL,hMonoU,hCut,hFrame,hIndices,hRegisters,hCost⟩

end NLAHullRadiusCompletion
end
