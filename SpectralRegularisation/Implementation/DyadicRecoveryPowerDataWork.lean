module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerProgramWork
public import SpectralRegularisation.Implementation.DyadicRecoveryPowerAlgebraWork

@[expose] public section

/-! Derived persistent metadata for the actual dyadic controller. All fields
come from its charged initial setup and are preserved by the concrete modular
product. This file supplies no product or future-loop execution premise. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLADyadicRecoveryPowerProgram

structure Cache (radix m K source B j : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 32000=m
  depth : s.indices 32001=K
  source : s.indices 32002=source
  arena : s.indices 32003=B
  counter : s.indices 32004=j
  output : s.indices 32005=B
  words : s.indices 32006=2*m
  workspace : s.indices 32007=B+2*m
  zero : s.indices 32013=0
  one : s.indices 32014=1
  two : s.indices 32015=2
  coefficientOne : s.indices 32016=B+2
  multiplier : s.indices 32017=335*radix+52
  frontier : s.indices 32018=workspaceEnd radix m B
  scratchWords : s.indices 32019=(335*radix+52)*m

def advancedState (radix : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=address radix 3,indices:=Function.update s.indices 32004 (s.indices 32004+1)}

theorem Cache.transfer {radix m K source B j : ℕ} {s t : MachineState}
    (h : Cache radix m K source B j s)
    (hFrame : ∀ r,2560≤r → t.indices r=s.indices r) : Cache radix m K source B j t := by
  rcases h with ⟨hm,hK,hS,hB,hj,hOut,hWords,hWork,hZero,hOne,hTwo,hPtr,hMul,hFront,hScratch⟩
  constructor <;> rw [hFrame _ (by decide)] <;> assumption

theorem Cache.advance {radix m K source B j : ℕ} {s : MachineState}
    (h : Cache radix m K source B j s) : Cache radix m K source B (j+1) (advancedState radix s) := by
  rcases h with ⟨hm,hK,hS,hB,hj,hOut,hWords,hWork,hZero,hOne,hTwo,hPtr,hMul,hFront,hScratch⟩
  constructor <;> simp [advancedState,hm,hK,hS,hB,hj,hOut,hWords,hWork,hZero,hOne,hTwo,
    hPtr,hMul,hFront,hScratch]

theorem initial_cache (radix m K source B : ℕ) (s : MachineState)
    (hm : s.indices 32000=m) (hK : s.indices 32001=K)
    (hS : s.indices 32002=source) (hB : s.indices 32003=B) :
    Cache radix m K source B 0 (prepared radix 0 1 (initialAssignments radix) s) := by
  constructor <;>
    simp [prepared,callResult,relocateState,initialAssignments,run,applyAssignment,
      destination,value,hm,hK,hS,hB,workspaceEnd] <;> ring

theorem square_cache {radix m K source B j : ℕ} {s : MachineState}
    (h : Cache radix m K source B j s) :
    Cache radix m K source B j (prepared radix 4 5 squareAssignments s) := by
  apply h.transfer
  intro r hr
  change (run squareAssignments {s with pc:=0}).indices r=s.indices r
  apply run_index_outside
  intro a ha
  simp [squareAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem square_arguments {radix m K source B j : ℕ} {s : MachineState}
    (h : Cache radix m K source B j s) :
    let t:=prepared radix 4 5 squareAssignments s
    t.indices 2500=m ∧ t.indices 2501=B ∧ t.indices 2502=B ∧
      t.indices 2503=source ∧ t.indices 2504=B ∧ t.indices 2505=B+2*m := by
  rcases h with ⟨hm,hK,hS,hB,hj,hOut,hWords,hWork,hZero,hOne,hTwo,hPtr,hMul,hFront,hScratch⟩
  simp [prepared,callResult,relocateState,squareAssignments,run,applyAssignment,destination,value,
    hm,hS,hOut,hWork,hZero]

theorem prepared_memory (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).memory=s.memory := by
  exact run_memory args {s with pc:=0}

theorem prepared_reals (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).registers=s.registers := by
  exact run_reals args {s with pc:=0}

theorem initial_setup_execute (radix m K source B : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hm : s.indices 32000=m) (hK : s.indices 32001=K)
    (hS : s.indices 32002=source) (hB : s.indices 32003=B) :
    let t:=prepared radix 0 1 (initialAssignments radix) s
    execute (rootProgram radix) 14 s=some t ∧ t.pc=address radix 1 ∧
      Cache radix m K source B 0 t ∧ t.memory=s.memory ∧ t.registers=s.registers := by
  dsimp only
  refine ⟨?_,rfl,initial_cache radix m K source B s hm hK hS hB,
    prepared_memory _ _ _ _ _,prepared_reals _ _ _ _ _⟩
  have h:=prepared_execute radix 0 1 (initialAssignments radix) (by decide) rfl s
    (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  simpa only [initialAssignments,List.length_cons,List.length_nil] using h

end NLADyadicRecoveryPowerData
end
