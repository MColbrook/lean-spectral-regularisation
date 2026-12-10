module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesLayoutWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesSetup NLABrentKungPowerFamiliesLayout

/-- Ordinary raw metadata suffices for the strict square-capacity and all table
addresses. The original degree remains in its protected high register. -/
theorem initialization_trace (radix e source mbase B : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hE : initial.indices 10000=e)
    (hSource : initial.indices 10001=source) (hM : initial.indices 10002=mbase)
    (hB : initial.indices 10003=B) :
    ∃ ready, execute (familiesProgram radix) (4*Nat.clog 4 (e+1)+33) initial=some ready ∧
      ready.pc=address radix 3 ∧ CacheValues e source mbase B ready ∧
      ready.indices 2600=e ∧ ready.indices 2601=side e ∧
      ready.indices 2602=source ∧ ready.indices 2603=mbase ∧
      ready.indices 2604=babyBase e B ∧ ready.indices 2605=workBase e B ∧
      e<side e*side e ∧ 0<side e ∧ side e*side e≤4*max 1 e ∧
      ready.memory=initial.memory ∧ ready.registers=initial.registers ∧
      (∀ r,10052≤r → ready.indices r=initial.indices r) := by
  let args := prepared radix 0 1 initialAssignments initial
  have hArgs : execute (familiesProgram radix) 3 initial=some args :=
    setup_execution radix 0 1 initialAssignments (by decide) rfl initial
      (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hInput : args.indices 105=e := by
    simp [args,prepared,callResult,NLAToomDFSController.jumpState,relocateState,
      initialAssignments,run,applyAssignment,value,destination,hE]
  obtain ⟨cap,hCap,hHalt,hPc,hSide,hSquare,hStrict,hPositive,hUpper,hIncrement,hMemory,hReals,hFrame⟩ :=
    NLABrentKungStrictCapacity.strictCapacityProgram_correct e {args with pc:=0} rfl hInput
  let capped := callResult radix 1 2 cap
  have hCapacity : execute (familiesProgram radix) (4*Nat.clog 4 (e+1)+7) args=some capped :=
    execute_call radix 1 2 NLABrentKungStrictCapacity.strictCapacityProgram (by decide) rfl
      args cap rfl _ hCap hHalt
  have hKeep (r : ℕ) (hr : 10000≤r) : capped.indices r=initial.indices r := by
    exact (hFrame r (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (prepared_index radix 0 1 r initialAssignments initial (by simp [initialAssignments,destination];omega))
  let ready := prepared radix 2 3 layoutAssignments capped
  have hLayout : execute (familiesProgram radix) 23 capped=some ready :=
    setup_execution radix 2 3 layoutAssignments (by decide) rfl capped rfl
  have hSquareValue : cap.indices 102=side e*side e := by
    rw [hSquare,hSide]
    rfl
  have hValues := layout_values e source mbase B {capped with pc:=0}
    ((hKeep 10000 (by decide)).trans hE) ((hKeep 10001 (by decide)).trans hSource)
    ((hKeep 10002 (by decide)).trans hM) ((hKeep 10003 (by decide)).trans hB)
    hSide hSquareValue
  have hFull : execute (familiesProgram radix)
      (3+(4*Nat.clog 4 (e+1)+7)+23) initial=some ready := by
    rw [execute_add,execute_add,hArgs,Option.bind_some,hCapacity,Option.bind_some,hLayout]
  refine ⟨ready,?_,rfl,hValues.1,hValues.2.1,hValues.2.2.1,hValues.2.2.2.1,
    hValues.2.2.2.2.1,hValues.2.2.2.2.2.1,hValues.2.2.2.2.2.2,?_,?_,?_,?_,?_,?_⟩
  · simpa only [show 4*Nat.clog 4 (e+1)+33=3+(4*Nat.clog 4 (e+1)+7)+23 by omega] using hFull
  · simpa only [hSquareValue] using hStrict
  · simpa only [hSide,side] using hPositive
  · simpa only [hSquareValue] using hUpper
  · exact (prepared_memory radix 2 3 layoutAssignments capped).trans
      (hMemory.trans (prepared_memory radix 0 1 initialAssignments initial))
  · exact (prepared_registers radix 2 3 layoutAssignments capped).trans
      (hReals.trans (prepared_registers radix 0 1 initialAssignments initial))
  · intro r hr
    exact (prepared_index radix 2 3 r layoutAssignments capped
      (by simp [layoutAssignments,destination];omega)).trans (hKeep r (by omega))

end NLABrentKungPowerFamiliesInitialization
