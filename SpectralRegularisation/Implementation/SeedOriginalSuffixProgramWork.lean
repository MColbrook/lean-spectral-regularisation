module

public import SpectralRegularisation.Implementation.SeedTriangularInverseMeaningWork
public import SpectralRegularisation.Implementation.RootSeedOriginalProductsExecutionWork

@[expose] public section

/-! One fixed suffix executes ordinary S construction, one fixed inverse,
then all six original-coordinate products. Code and scheme constants
precede every runtime input; every compiled transfer is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffixProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def sources (q R : ℕ) (kernel : Program) : List Program := [
  NLASeedTriangularSubstitutionAllocatedProgram.allocatedProgram,
  NLASeedTriangularInverseProgram.inverseProgram q R kernel,
  NLARootSeedOriginalProductsProgram.originalProductsProgram]

def size (q R : ℕ) (kernel : Program) : ℕ := ((sources q R kernel).map List.length).sum

def suffixProgram (q R : ℕ) (kernel : Program) : Program :=
  chainCode (sources q R kernel) 0 (size q R kernel)++[.halt]

theorem compiled_length (q R : ℕ) (kernel : Program) :
    (chainCode (sources q R kernel) 0 (size q R kernel)).length=size q R kernel :=
  chainCode_length (sources q R kernel) 0 (size q R kernel)

theorem program_length (q R : ℕ) (kernel : Program) :
    (suffixProgram q R kernel).length=size q R kernel+1 := by
  simp only [suffixProgram,List.length_append,compiled_length,List.length_cons,List.length_nil]

theorem chain_executes (q R : ℕ) (kernel : Program)
    {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution (sources q R kernel) initial ticks final) (hp : initial.pc=0) :
    execute (suffixProgram q R kernel) ticks initial=some {final with pc:=size q R kernel} :=
  NLARootChargedChainEndpoint.chain_executes (sources q R kernel) (size q R kernel)
    (by simp [sources]) initial final ticks hp h

theorem program_halted (q R : ℕ) (kernel : Program) (s : MachineState) (hp : s.pc=size q R kernel) :
    Halted (suffixProgram q R kernel) s := by
  change (chainCode (sources q R kernel) 0 (size q R kernel)++[.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using
    instruction_at_prefix (chainCode (sources q R kernel) 0 (size q R kernel)) [] .halt

theorem summed_clock (n a b c : ℕ) (C : ℝ)
    (ha : a ≤ 300*(n+1)^3) (hb : (b:ℝ) ≤ (C+71)*((n:ℝ)+1)^3)
    (hc : c ≤ 500*(n+1)^3) :
    ((a+1+(b+1+(c+1+0)):ℕ):ℝ) ≤ (C+900)*((n:ℝ)+1)^3 := by
  have haR : (a:ℝ) ≤ 300*((n:ℝ)+1)^3 := by exact_mod_cast ha
  have hcR : (c:ℝ) ≤ 500*((n:ℝ)+1)^3 := by exact_mod_cast hc
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hp : (1:ℝ) ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by linarith)
  push_cast
  nlinarith

end NLASeedOriginalSuffixProgram
end
