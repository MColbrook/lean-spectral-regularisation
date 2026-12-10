module

public import SpectralRegularisation.Implementation.BalancedRecoveryBackProgramWork

@[expose] public section

/-! Fixed cluster BACK entry: negate C, set radius1, run the same forward code,
negate C back and restore parent metadata. Original radius is scratch here. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClusterBackProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLABalancedRecoveryAffineCache

def negateRadiusProgram : Program := [.literal 0 (-1) 1,.mul 6100 6100 0 2,
  .mul 6101 6101 0 3,.literal 6102 1 4,.halt]
def negatedRadius (s : MachineState) : MachineState :=
  let a:=Function.update s.registers 0 (-1)
  let b:=Function.update a 6100 (-s.registers 6100)
  let c:=Function.update b 6101 (-s.registers 6101)
  {s with pc:=4,registers:=Function.update c 6102 1}
def negateProgram : Program := [.literal 0 (-1) 1,.mul 6100 6100 0 2,.mul 6101 6101 0 3,.halt]
def negated (s : MachineState) : MachineState :=
  let a:=Function.update s.registers 0 (-1)
  let b:=Function.update a 6100 (-s.registers 6100)
  {s with pc:=3,registers:=Function.update b 6101 (-s.registers 6101)}
def sources (radix : ℕ) : List Program := [program NLABalancedRecoveryBackProgram.setupAssignments,
  negateRadiusProgram,NLARootCirclePreparationProgram.preparationProgram radix,negateProgram,
  program NLABalancedRecoveryBackProgram.restoreAssignments]
def size (radix : ℕ) : ℕ := ((sources radix).map List.length).sum
def clusterBackProgram (radix : ℕ) : Program := chainCode (sources radix) 0 (size radix)++[.halt]

theorem negateRadius_correct (s : MachineState) (hpc : s.pc=0) :
    execute negateRadiusProgram 4 s=some (negatedRadius s) ∧ Halted negateRadiusProgram (negatedRadius s) ∧
      (negatedRadius s).memory=s.memory ∧ (negatedRadius s).indices=s.indices ∧
      centre (negatedRadius s)=-centre s ∧ (negatedRadius s).registers 6102=1 ∧
      (∀ i,1 ≤ i → i∉[6100,6101,6102] → (negatedRadius s).registers i=s.registers i) := by
  refine ⟨?_,?_,rfl,rfl,?_,?_,?_⟩
  · simp [execute,step,negateRadiusProgram,negatedRadius,hpc]
  · simp [Halted,negateRadiusProgram,negatedRadius]
  · apply Complex.ext <;> simp [centre,negatedRadius]
  · simp [negatedRadius]
  · intro i hi hn
    have h0 : i≠0 := by omega
    simp_all [negatedRadius]

theorem negate_correct (s : MachineState) (hpc : s.pc=0) :
    execute negateProgram 3 s=some (negated s) ∧ Halted negateProgram (negated s) ∧
      (negated s).memory=s.memory ∧ (negated s).indices=s.indices ∧
      centre (negated s)=-centre s ∧
      (∀ i,1 ≤ i → i∉[6100,6101] → (negated s).registers i=s.registers i) := by
  refine ⟨?_,?_,rfl,rfl,?_,?_⟩
  · simp [execute,step,negateProgram,negated,hpc]
  · simp [Halted,negateProgram,negated]
  · apply Complex.ext <;> simp [centre,negated]
  · intro i hi hn
    have h0 : i≠0 := by omega
    simp_all [negated]

theorem clusterBack_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=size radix) :
    Halted (clusterBackProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (sources radix) 0 (size radix)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,clusterBackProgram,hpc,size] using h

theorem clusterBack_trace_executes (radix : ℕ) (s t : MachineState) (ticks : ℕ)
    (h : ChainExecution (sources radix) s ticks t) :
    execute (clusterBackProgram radix) ticks {s with pc:=0}=some {t with pc:=size radix} := by
  have he:=chainExecution_compile h [] [.halt] (size radix)
  simpa [clusterBackProgram,sources] using he

end NLABalancedRecoveryClusterBackProgram
end
