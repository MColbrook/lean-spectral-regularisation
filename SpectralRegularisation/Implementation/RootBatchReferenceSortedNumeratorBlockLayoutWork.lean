module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Reserve the coefficient rectangle and its contiguous oriented poles as
two disjoint arrays above the incoming frontier. -/
def numeratorBlockLayout (left : Bool) : List Assignment := [
  .literal 181235 1,.literal 181236 2,.literal 181237 0,
  .add 178101 133024 181237,.add 181230 31 181237,.add 181214 31 181237,
  .mul 181234 (rowWidthPort left) 181236,.mul 181238 133022 181234,
  .add 181231 31 181238,.add 181233 181231 181237,
  .mul 181238 133022 181236,.add 31 181231 181238]
structure BlockAllocation (left : Bool) (s f : MachineState) : Prop where
  rank : f.indices 178101=s.indices 133024
  one : f.indices 181235=1
  two : f.indices 181236=2
  base : f.indices 181230=s.indices 31
  cursor : f.indices 181214=s.indices 31
  stride : f.indices 181234=2*s.indices (rowWidthPort left)
  poles : f.indices 181231=s.indices 31+s.indices 133022*(2*s.indices (rowWidthPort left))
  pole_cursor : f.indices 181233=f.indices 181231
  limit : f.indices 31=f.indices 181231+2*s.indices 133022
  memory : f.memory=s.memory
  registers : f.registers=s.registers
  ports : ∀ k, k∉[181235,181236,181237,178101,181230,181214,181234,181238,181231,181233,31] →
    f.indices k=s.indices k

theorem allocate_numerator_block (left : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f, execute (program (numeratorBlockLayout left)) 12 a=some f ∧
      Halted (program (numeratorBlockLayout left)) f ∧ BlockAllocation left a f := by
  have p:=program_correct (numeratorBlockLayout left) a pc
  refine ⟨_,p.1,p.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (solve | cases left <;> simp [numeratorBlockLayout,rowWidthPort,run,applyAssignment,destination,value,Nat.mul_comm])
  intro k hk
  apply run_index_outside
  intro ass mem eq
  have hit : k∈(numeratorBlockLayout left).map destination := List.mem_map.mpr ⟨ass,mem,eq.symm⟩
  simp [numeratorBlockLayout,destination] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  tauto

def writeNumeratorPole : Program := [.write 181233 171226 1,
  .indexAdd 181239 181233 181235 2,.write 181239 171227 3,
  .indexAdd 181233 181233 181236 4,.indexAdd 181214 181214 181234 5,.halt]
def appendedNumeratorPole (s : MachineState) : MachineState := {s with
  pc:=5
  memory:=Function.update (Function.update s.memory (s.indices 181233) (s.registers 171226))
    (s.indices 181233+s.indices 181235) (s.registers 171227)
  indices:=Function.update (Function.update (Function.update s.indices 181239
    (s.indices 181233+s.indices 181235)) 181233 (s.indices 181233+s.indices 181236))
    181214 (s.indices 181214+s.indices 181234)}

theorem append_numerator_pole (s : MachineState) (pc : s.pc=0) (one : s.indices 181235=1) :
    execute writeNumeratorPole 5 s=some (appendedNumeratorPole s) ∧
      Halted writeNumeratorPole (appendedNumeratorPole s) ∧
      NLAPolynomialDegree.readComplex (appendedNumeratorPole s).memory (s.indices 181233) 0=
        (⟨s.registers 171226,s.registers 171227⟩:ℂ) ∧
      (∀ x, x<s.indices 181233 ∨ s.indices 181233+2≤x → (appendedNumeratorPole s).memory x=s.memory x) ∧
      (appendedNumeratorPole s).indices 181214=s.indices 181214+s.indices 181234 ∧
      (appendedNumeratorPole s).indices 181233=s.indices 181233+s.indices 181236 ∧
      (∀ k, k≠181239 → k≠181233 → k≠181214 → (appendedNumeratorPole s).indices k=s.indices k) := by
  refine ⟨?_,rfl,?_,?_,?_,?_,?_⟩
  · simp [writeNumeratorPole,appendedNumeratorPole,execute,step,pc,Function.update_apply]
  · simp [NLAPolynomialDegree.readComplex,appendedNumeratorPole,one,Function.update_apply]
  · intro x outside
    simp [appendedNumeratorPole,one,Function.update_of_ne (by omega : x≠s.indices 181233),
      Function.update_of_ne (by omega : x≠s.indices 181233+1)]
  · simp [appendedNumeratorPole]
  · simp [appendedNumeratorPole]
  · intro k x y z; simp [appendedNumeratorPole,Function.update_apply,x,y,z]
end NLARootBatch.ReferenceTransport
end
