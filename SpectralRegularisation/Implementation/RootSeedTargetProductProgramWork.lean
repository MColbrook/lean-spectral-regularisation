module

public import SpectralRegularisation.Implementation.RootSeedNormalizedRootCacheWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeWork

@[expose] public section

/-! Fixed target-polynomial producer. It reuses the actual ordinary-input
product tree with fixed radix2 and the checked metadata save/restore code.
The target is the product of the actual input node words, not an input table. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetProductProgram
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootSeedNormalizedRootProgram
  NLARootSeedNormalizedRootCache

def nodeAssignments : List Assignment := [
  .add 15 91051 93090,.add 93042 91051 93090]

def outputAssignments : List Assignment := [
  .literal 93040 138,.mul 93041 2205 93040,
  .add 93041 2206 93041,.add 93040 2206 93090]

def pointerAssignments : List Assignment := [
  .add 91050 91051 93090,.add 91051 93042 93090]

def sources : List Program := [program saveAssignments,program nodeAssignments,
  NLAPolynomialProductTreeRootProgram.rootProgram 2,program outputAssignments,
  program restoreAssignments,program pointerAssignments]

def size : ℕ := (sources.map List.length).sum
def targetProgram : Program := chainCode sources 0 size ++ [.halt]

def targetPolynomial (initial : MachineState) : ℂ[X] :=
  NLAPolynomialProductTreeProduct.pointProduct (initial.indices 0)
    (fun j=>readComplex initial.memory (initial.indices 91051) j)

theorem node_values (s : MachineState) (hz : s.indices 93090=0) :
    (run nodeAssignments s).indices 15=s.indices 91051 ∧
      (run nodeAssignments s).indices 93042=s.indices 91051 ∧
      (run nodeAssignments s).indices 0=s.indices 0 ∧
      (run nodeAssignments s).indices 17=s.indices 17 := by
  simp [nodeAssignments,run,applyAssignment,destination,value,hz]

theorem node_frame (s : MachineState) (i : ℕ) (h15 : i ≠ 15) (h42 : i ≠ 93042) :
    (run nodeAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [nodeAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp only [destination] <;> assumption

theorem node_cache {n bits : ℕ} {initial s : MachineState} (h : Cache n bits initial s) :
    Cache n bits initial (run nodeAssignments s) := by
  refine ⟨(node_frame s 93000 (by decide) (by decide)).trans h.dimension,?_,
    (node_frame s 93031 (by decide) (by decide)).trans h.old_frontier,
    (node_frame s 93045 (by decide) (by decide)).trans h.precision,
    (node_frame s 93090 (by decide) (by decide)).trans h.zero⟩
  intro i hi hj
  exact (node_frame s (93000+i) (by omega) (by omega)).trans (h.metadata i hi hj)

theorem output_values (s : MachineState) (hz : s.indices 93090=0) :
    (run outputAssignments s).indices 93040=s.indices 2206 ∧
      (run outputAssignments s).indices 93041=s.indices 2206+138*s.indices 2205 := by
  simp [outputAssignments,run,applyAssignment,destination,value,hz,Nat.mul_comm]

theorem output_frame (s : MachineState) (i : ℕ) (h40 : i ≠ 93040) (h41 : i ≠ 93041) :
    (run outputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [outputAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [destination] <;> assumption

theorem output_cache {n bits : ℕ} {initial s : MachineState} (h : Cache n bits initial s) :
    Cache n bits initial (run outputAssignments s) := by
  apply h.transfer
  intro i hi lo h40 h41
  exact output_frame s i h40 h41

theorem pointer_values (s : MachineState) (hz : s.indices 93090=0) :
    (run pointerAssignments s).indices 91050=s.indices 91051 ∧
      (run pointerAssignments s).indices 91051=s.indices 93042 ∧
      (run pointerAssignments s).indices 0=s.indices 0 ∧
      (run pointerAssignments s).indices 31=s.indices 31 := by
  simp [pointerAssignments,run,applyAssignment,destination,value,hz]

theorem pointer_frame (s : MachineState) (i : ℕ) (h50 : i ≠ 91050) (h51 : i ≠ 91051) :
    (run pointerAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [pointerAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp only [destination] <;> assumption

theorem compiled_length : (chainCode sources 0 size).length=size :=
  chainCode_length sources 0 size

theorem target_halted (s : MachineState) (hp : s.pc=size) : Halted targetProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,targetProgram,hp] using h

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (ht : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute targetProgram ticks initial=some {final with pc:=size} := by
  have hne : sources ≠ [] := by intro h; cases h
  exact NLARootChargedChainEndpoint.chain_executes sources size hne initial final ticks hp ht

end NLARootSeedTargetProductProgram
end
