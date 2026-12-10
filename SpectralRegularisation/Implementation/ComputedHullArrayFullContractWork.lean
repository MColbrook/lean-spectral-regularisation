module

/- Every source interval promise and simultaneous ordering for the actual
   positive-root arrays, derived from the stored computed coefficient hull. -/
public import SpectralRegularisation.Implementation.ComputedHullArraySpecificationWork
public import SpectralRegularisation.Implementation.RootRadiusEndpointContractWork

@[expose] public section

noncomputable section
namespace NLAComputedHullArrayFullContract
open Polynomial DeterministicSpectralRegularisation NLAHullWordStack NLAHullIndexShift
open NLACoefficientHull NLAMahlerTropicalBand NLAHullRadiusArrayLoop NLAComputedHullArrayValid
open NLAComputedHullArraySpecification NLARootRadiusEndpoints NLARootRadiusEndpointContract

theorem arrayProgram_full_contract (before after : Program) (stop : Instruction)
    (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 2^38*c.m^3 ≤ c.N)
    (hNUpper : c.N < 2^39*c.m^3) (n k : ℕ) (hDimension : k+n = c.m)
    (leading : ℂ) (hc : leading ≠ 0) (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (hRootCap : ∀ j, ‖z j‖ ≤ 17)
    (stack : List WordVertex)
    (hHull : stack.map toLogVertex =
      (coefficientHull (rootProduct leading (fun j => z j^c.N))).map (shift k))
    (hPositive : ∀ v ∈ stack, 0 < v.2) (hLayout : HullLayout c stack.length)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m)
    (hLeftWork : c.leftBase+c.m ≤ c.workBase) (hRightWork : c.rightBase+c.m ≤ c.workBase)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 170 = stack.length) (hStack : initial.indices 171 = c.stackBase)
    (hExponent : initial.indices 190 = c.N) (hM : initial.indices 195 = c.m)
    (hWork : initial.indices 196 = c.workBase) (hB : initial.indices 197 = c.B)
    (hLeft : initial.indices 198 = c.leftBase) (hRight : initial.indices 199 = c.rightBase)
    (hRep : StackRep initial.memory c.stackBase stack) :
    ∃ steps final,
      execute (embedProgram before NLAHullRadiusArrayControl.arrayProgram after stop) steps initial = some final ∧
      (embedProgram before NLAHullRadiusArrayControl.arrayProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+263 ∧
      (∀ j : Fin n, EndpointSpec c.m c.B ‖z j‖
        (final.memory (c.leftBase+(k+j.val))) (final.memory (c.rightBase+(k+j.val)))) ∧
      Monotone (fun j : Fin n => final.memory (c.leftBase+(k+j.val))) ∧
      Monotone (fun j : Fin n => final.memory (c.rightBase+(k+j.val))) ∧
      (∀ j : Fin n, (1+NLARootRadiusNumerics.relativeRadiusError c.m)*threshold c.B ≤
        final.memory (c.rightBase+(k+j.val))) ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 28000*c.m*(Nat.clog 2 c.m+Nat.clog 2 (c.B+2)+1)^2 := by
  obtain ⟨q,hqMonotone,hqBounds,hValues⟩ := filledHull_source_values c hm hN n k hDimension
    leading hc z hz hRootOrder hRootCap stack hHull hPositive hSeparate initial.memory
  have hValid := computed_hull_valid c hm hN n k hDimension leading hc z hz hRootOrder hRootCap
    stack hHull hPositive
  obtain ⟨steps,final,hRun,hStop,hPc,hMemory,hFrame,hIndices,hRegisters,hClock⟩ :=
    NLAHullRadiusArrayCost.arrayProgram_polylog_in_caller before after stop c hm
      (lt_of_lt_of_le (by positivity) hN) hNUpper stack hValid hLayout initial hpc hCount hStack hExponent
      hM hWork hB hLeft hRight hRep
  have hLeftValue (j : Fin n) : final.memory (c.leftBase+(k+j.val)) = (endpoints c.m c.B (q j)).1 :=
    (hMemory _ (Or.inl (by have hj := j.isLt;omega))).trans (hValues j).2.2.1
  have hRightValue (j : Fin n) : final.memory (c.rightBase+(k+j.val)) = (endpoints c.m c.B (q j)).2 :=
    (hMemory _ (Or.inl (by have hj := j.isLt;omega))).trans (hValues j).2.2.2
  refine ⟨steps,final,hRun,hStop,hPc,?_,?_,?_,?_,hMemory,hFrame,hIndices,hRegisters,hClock⟩
  · intro j
    rw [hLeftValue,hRightValue]
    exact endpoints_spec c.m c.B hm _ _ (norm_nonneg _) (hqBounds j).2 (hValues j).1 (hValues j).2.1
  · intro i j hij
    change final.memory (c.leftBase+(k+i.val)) ≤ final.memory (c.leftBase+(k+j.val))
    rw [hLeftValue,hLeftValue]
    exact (endpoints_monotone c.m c.B hm _ _ (hqMonotone hij) (hqBounds j).2).1
  · intro i j hij
    change final.memory (c.rightBase+(k+i.val)) ≤ final.memory (c.rightBase+(k+j.val))
    rw [hRightValue,hRightValue]
    exact (endpoints_monotone c.m c.B hm _ _ (hqMonotone hij) (hqBounds j).2).2
  · intro j
    rw [hRightValue]
    have h := (endpoints_monotone c.m c.B hm 0 (q j) (hqBounds j).1.le (hqBounds j).2).2
    simpa only [endpoints_zero,Prod.snd] using h

end NLAComputedHullArrayFullContract
end
