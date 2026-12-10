module

public import SpectralRegularisation.Implementation.VectorSquaredSumLoopWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! One fixed readonly quadratic scan of an actual paired-complex square
array. Nat106000 is n, Nat106001 is its source pointer. The accepted
ordinary squared-sum loop is executed, not supplied as a trace premise.
The flattening-to-matrix-Frobenius identity is a separate mathematical
bridge; this endpoint exports the exact sum of actual source words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleFrobeniusScan
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAVectorSquaredSumProgram NLAVectorSquaredSumData

def setupAssignments : List Assignment := [
  .literal 59002 0,.add 59001 106001 59002,
  .mul 59000 106000 106000,.literal 59002 1]

def copyProgram (destination : ℕ) : Program := [.copy destination 64 1,.halt]

def copied (destination : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers destination (s.registers 64)}

def sources (destination : ℕ) : List Program :=
  [program setupAssignments,squaredSumProgram,copyProgram destination]

def size (destination : ℕ) : ℕ := ((sources destination).map List.length).sum

def scanProgram (destination : ℕ) : Program :=
  chainCode (sources destination) 0 (size destination) ++ [.halt]

theorem setup_length : setupAssignments.length=4 := rfl

theorem copy_correct (destination : ℕ) (s : MachineState) (hp : s.pc=0) :
    execute (copyProgram destination) 1 s=some (copied destination s) ∧
      Halted (copyProgram destination) (copied destination s) := by
  constructor
  · simp [execute,step,copyProgram,copied,hp]
  · rfl

theorem setup_inputs (n source : ℕ) (s : MachineState)
    (hn : s.indices 106000=n) (hs : s.indices 106001=source) :
    Inputs (n*n) source 1 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,hn,hs]

theorem setup_frame (s : MachineState) (i : ℕ)
    (hi : i < 59000 ∨ 59106 ≤ i) : (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem program_halted (destination : ℕ) (s : MachineState) (hp : s.pc=size destination) :
    Halted (scanProgram destination) s := by
  have h := instruction_at_prefix (chainCode (sources destination) 0 (size destination)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,scanProgram,hp,size] using h

structure Result (n source destination : ℕ) (initial final : MachineState) : Prop where
  sum : final.registers destination=NLAVectorSquaredSumProgram.value (n*n) 1 source initial.memory
  memory : final.memory=initial.memory
  indices : ∀ i,(i < 59000 ∨ 59106 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,67 ≤ i → i≠destination → final.registers i=initial.registers i

theorem scanProgram_correct (n source destination : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hn : initial.indices 106000=n) (hs : initial.indices 106001=source) :
    ∃ final,execute (scanProgram destination) (15+10*(n*n)) initial=some final ∧
      Halted (scanProgram destination) final ∧ final.pc=size destination ∧
      Result n source destination initial final := by
  let ready := run setupAssignments {initial with pc:=0}
  have hSetup := program_correct setupAssignments {initial with pc:=0} rfl
  have hInput : Inputs (n*n) source 1 {ready with pc:=0} := by
    have h := setup_inputs n source {initial with pc:=0} hn hs
    exact ⟨h.count_eq,h.source_eq,h.stride_eq⟩
  obtain ⟨summed,hSumRun,hSumHalt,hSumPc,hSum⟩ :=
    NLAVectorSquaredSumLoop.squaredSumProgram_correct (n*n) source 1 {ready with pc:=0} rfl hInput
  let done := copied destination {summed with pc:=0}
  have hCopy := copy_correct destination {summed with pc:=0} rfl
  have hTrace : ChainExecution (sources destination) initial
      (4+1+(7+10*(n*n)+1+(1+1+0))) done :=
    .cons _ _ initial ready done 4 _ hSetup.1 hSetup.2.1
      (.cons _ _ ready summed done (7+10*(n*n)) _ hSumRun hSumHalt
        (.cons _ _ summed done done 1 0 hCopy.1 hCopy.2 (.nil done)))
  have hRun := NLARootChargedChainEndpoint.chain_executes (sources destination) (size destination)
    (by change (_::_)≠[];intro h;cases h) initial done _ hp hTrace
  let final : MachineState := {done with pc:=size destination}
  have hMemoryReady : ready.memory=initial.memory := run_memory setupAssignments _
  have hMemory : summed.memory=initial.memory := hSum.memory.trans hMemoryReady
  refine ⟨final,?_,program_halted destination final rfl,rfl,?_,?_,?_,?_⟩
  · change execute (chainCode (sources destination) 0 (size destination) ++ [.halt]) _ initial=some {done with pc:=size destination}
    convert hRun using 1 <;> ring
  · change Function.update summed.registers destination (summed.registers 64) destination = _
    simpa only [Function.update_self,hMemoryReady] using hSum.sum
  · exact hMemory
  · intro i hi
    have hOutside : i < 59100 ∨ 59106 ≤ i := by omega
    exact (hSum.indices i hOutside).trans (setup_frame {initial with pc:=0} i hi)
  · intro i hi hNe
    change Function.update summed.registers destination (summed.registers 64) i = _
    rw [Function.update_of_ne hNe,hSum.reals i (Or.inr hi)]
    exact congrFun (run_reals setupAssignments {initial with pc:=0}) i

theorem Result.nonnegative {n source destination : ℕ} {initial final : MachineState}
    (h : Result n source destination initial final) : 0 ≤ final.registers destination := by
  rw [h.sum]
  exact value_nonnegative _ _ _ _

end NLARootOldPoleFrobeniusScan
end
