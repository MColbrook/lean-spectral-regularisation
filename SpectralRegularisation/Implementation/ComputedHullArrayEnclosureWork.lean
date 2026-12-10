module

/- End-to-end endpoint-array theorem from an actual shifted coefficient hull.
   Positivity, cap64, index coverage and both final array values are derived;
   the machine receives ordinary hull words and its usual address metadata. -/
public import SpectralRegularisation.Implementation.ComputedHullBoundariesWork
public import SpectralRegularisation.Implementation.HullRadiusArrayCostWork

@[expose] public section

noncomputable section
namespace NLAComputedHullArrayEnclosure
open DeterministicSpectralRegularisation Polynomial NLAHullWordStack
open NLAUpperHullGeometry NLAHullIndexShift NLACoefficientHull
open NLACoefficientRootRadius NLAMahlerTropicalBand NLAHullRadiusArrayLoop
open NLAHullEstimateAnalytic NLAComputedHullArrayValid NLAComputedHullBoundaries
open NLAFilledHullArrayValues NLARootRadiusEndpoints

theorem arrayProgram_computed_hull_enclosures (before after : Program) (stop : Instruction)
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
      (∀ j : Fin n, final.memory (c.leftBase+(k+j.val)) ≤ ‖z j‖ ∧
        ‖z j‖ ≤ final.memory (c.rightBase+(k+j.val))) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 28000*c.m*(Nat.clog 2 c.m+Nat.clog 2 (c.B+2)+1)^2 := by
  have hNPos : 0 < c.N := lt_of_lt_of_le (by positivity) hN
  have hValid := computed_hull_valid c hm hN n k hDimension leading hc z hz hRootOrder hRootCap
    stack hHull hPositive
  obtain ⟨steps,final,hRun,hStop,hPc,hMemory,hFrame,hIndices,hRegisters,hClock⟩ :=
    NLAHullRadiusArrayCost.arrayProgram_polylog_in_caller before after stop c hm hNPos hNUpper
      stack hValid hLayout initial hpc hCount hStack hExponent hM hWork hB hLeft hRight hRep
  refine ⟨steps,final,hRun,hStop,hPc,?_,hFrame,hIndices,hRegisters,hClock⟩
  intro j
  have hj : k+j.val < c.m := by omega
  have hBottom := computed_hull_endsAt _ k stack hHull
  obtain ⟨b,tail,hHead,hDegree⟩ := computed_hull_head _
    (rootProduct_constant_ne_zero leading hc _ (fun j => pow_ne_zero c.N (hz j))) k stack hHull
  rw [rootProduct_natDegree leading hc] at hDegree
  obtain ⟨above,right,left,rest,hList,hL,hR,hLeftValue,hRightValue⟩ :=
    filledHull_values c k (k+j.val) hSeparate (by omega) tail b initial.memory
      (hHead ▸ hValid) (hHead ▸ hBottom) (by omega)
  have hFull : stack = above++right::left::rest := hHead.trans hList
  have hLeftMem : left ∈ stack := by rw [hFull];simp
  have hRightMem : right ∈ stack := by rw [hFull];simp
  have hLower := (shifted_word_index_bounds _ k stack hHull left hLeftMem).1
  have hEnclose := computed_shifted_endpoints_enclose (by omega : n ≤ c.m) hm hN leading hc
    z hz hRootOrder hRootCap k c.B above right left rest
    (by rw [←hFull];exact hHull) (hPositive left hLeftMem) (hPositive right hRightMem)
    hLower j hL hR
  rw [←hHead] at hLeftValue hRightValue
  rw [hMemory _ (Or.inl (by omega)),hLeftValue,
    hMemory _ (Or.inl (by omega)),hRightValue]
  exact hEnclose

end NLAComputedHullArrayEnclosure
end
