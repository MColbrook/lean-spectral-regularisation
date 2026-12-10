module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductSetup
 NLABrentKungRawModularProductGeometry NLABrentKungRawModularProductData

theorem initialization (radix e NP NQ a b m B : ℕ) (s : MachineState)
 (hpc : s.pc=0) (hInput : Inputs e NP NQ a b m B s) :
 ∃ ready,execute (rawProductProgram radix) 18 s=some ready ∧ ready.pc=address radix 1 ∧
   Cache radix e NP NQ a b m B ready ∧ ready.memory=s.memory ∧ ready.registers=s.registers ∧
   (∀ r,24200≤r → ready.indices r=s.indices r) := by
 let ready := prepared radix 0 1 (geometryAssignments radix) s
 have hRun := setup_execution radix 0 1 (geometryAssignments radix) (by decide) rfl s
   (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 have hInputs : Inputs e NP NQ a b m B ready := by
   apply prepared_inputs radix 0 1 e NP NQ a b m B (geometryAssignments radix) s hInput
   intro r hlo hhi
   simp [geometryAssignments,destination]
   omega
 obtain ⟨hRight,hNode,hCount,hCapacity,hProduct,hEnd⟩ := geometry_values radix {s with pc := 0}
 have hCache : Cache radix e NP NQ a b m B ready := by
   refine ⟨hInputs,?_,?_,?_,?_,?_,?_⟩
   · change (run (geometryAssignments radix) {s with pc := 0}).indices 24104=rightBase e B
     rw [hRight,hInput.arena,hInput.degreeValue]
     rfl
   · change (run (geometryAssignments radix) {s with pc := 0}).indices 24105=nodeArena e B
     rw [hNode,hInput.arena,hInput.degreeValue]
     rfl
   · exact hCount.trans (congrArg (·+1) hInput.degreeValue)
   · change (run (geometryAssignments radix) {s with pc := 0}).indices 24107=capacity NP NQ e
     rw [hCapacity,hInput.leftCount,hInput.rightCount,hInput.degreeValue]
     rfl
   · change (run (geometryAssignments radix) {s with pc := 0}).indices 24109=productArena radix NP NQ e B
     rw [hProduct,hInput.arena,hInput.degreeValue,hInput.leftCount,hInput.rightCount]
     rfl
   · change (run (geometryAssignments radix) {s with pc := 0}).indices 24110=workspaceEnd radix NP NQ e B
     rw [hEnd,hInput.arena,hInput.degreeValue,hInput.leftCount,hInput.rightCount]
     rfl
 refine ⟨ready,?_,rfl,hCache,prepared_memory _ _ _ _ _,prepared_registers _ _ _ _ _,?_⟩
 · exact hRun
 · intro r hr
   apply prepared_index
   simp [geometryAssignments,destination]
   omega

end NLABrentKungRawModularProductInitialization
