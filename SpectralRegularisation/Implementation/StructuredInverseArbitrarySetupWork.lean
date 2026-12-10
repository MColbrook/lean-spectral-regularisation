module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryLayoutWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitrarySetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseArbitraryProgram NLAStructuredInverseArbitraryLayout

/-- Capacity, recursion level, fresh allocation and stack origin are computed
from the original order and address metadata by actual fixed instructions. -/
theorem setup_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a u v nodes output : ℕ) (s : MachineState) (h : Inputs n w a u v nodes output s) :
    ∃ final, ChainExecution ((sources scheme).take 3) s (3*Nat.clog 2 n+30) final ∧
      Caches n (2^Nat.clog 2 n) w (Nat.clog 2 n) a u v nodes output final ∧
      n ≤ 2^Nat.clog 2 n ∧ 2^Nat.clog 2 n<2*max 1 n ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 7000 ≤ i → final.indices i=s.indices i) := by
  let initial := run initialArguments {s with pc:=0}
  obtain ⟨heInitial,hhInitial,hpInitial⟩ := program_correct initialArguments {s with pc:=0} rfl
  obtain ⟨hInitialN,hInitialZero,hInitialInputs⟩ := initial_values n w a u v nodes output s h
  obtain ⟨heCapacity,hhCapacity,hCapacity,hLevel,hCover,hBound,hmCapacity,hrCapacity,hiCapacity⟩ :=
    NLAMatrixRadixPadding.paddingProgram_correct 2 n (by decide) {initial with pc:=0} rfl hInitialN
  let capacity := NLAMatrixRadixPadding.finalState {initial with pc:=0} 2 n
  change capacity.indices 64=_ at hCapacity
  change capacity.indices 1051=_ at hLevel
  have hCapacityInputs : Inputs n w a u v nodes output capacity :=
    Inputs.transfer n w a u v nodes output hInitialInputs (by
      intro i hi
      exact hiCapacity i (by simp;omega))
  have hCapacityZero : capacity.indices 6990=0 := (hiCapacity 6990 (by decide)).trans hInitialZero
  let final := run layoutArguments {capacity with pc:=0}
  obtain ⟨heLayout,hhLayout,hpLayout⟩ := program_correct layoutArguments {capacity with pc:=0} rfl
  have hCaches := layout_values n (2^Nat.clog 2 n) w (Nat.clog 2 n) a u v nodes output
    capacity hCapacityInputs hCapacity hLevel hCapacityZero
  have hLayoutTail := ChainExecution.cons (program layoutArguments) [] capacity final final 20 0
    heLayout hhLayout (ChainExecution.nil final)
  have hCapacityTail := ChainExecution.cons (NLAMatrixRadixPadding.paddingProgram 2) _ initial capacity final
    (3*Nat.clog 2 n+5) _ heCapacity hhCapacity hLayoutTail
  have hAll := ChainExecution.cons (program initialArguments) _ s initial final 2 _
    heInitial hhInitial hCapacityTail
  change n ≤ capacity.indices 64 at hCover
  change capacity.indices 64<2*max 1 n at hBound
  have hNLe : n ≤ 2^Nat.clog 2 n := by rw [hCapacity] at hCover;exact hCover
  have hNBound : 2^Nat.clog 2 n<2*max 1 n := by rw [hCapacity] at hBound;exact hBound
  refine ⟨final,?_,hCaches,hNLe,hNBound,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · change (run layoutArguments {capacity with pc:=0}).memory=s.memory
    rw [run_memory,hmCapacity]
    exact run_memory initialArguments _
  · change (run layoutArguments {capacity with pc:=0}).registers=s.registers
    rw [run_reals,hrCapacity]
    exact run_reals initialArguments _
  · intro i hi
    calc final.indices i = capacity.indices i := layout_frame capacity i (by omega)
         _ = initial.indices i := hiCapacity i (by simp;omega)
         _ = s.indices i := initial_high_frame s i hi

end NLAStructuredInverseArbitrarySetup
