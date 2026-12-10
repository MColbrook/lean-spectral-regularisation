module

public import SpectralRegularisation.Implementation.OrdinaryComplexConcatenateCallsWork
public import SpectralRegularisation.Implementation.OrdinaryRowAppendDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryComplexConcatenateData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAOrdinaryComplexConcatenateProgram NLAOrdinaryComplexConcatenateCalls

structure Cached (a b left right output : ℕ) (s : MachineState) : Prop where
 a_eq : s.indices 49800=a
 b_eq : s.indices 49801=b
 left_eq : s.indices 49802=left
 right_eq : s.indices 49803=right
 output_eq : s.indices 49804=output
 aWords : s.indices 49805=2*a
 bWords : s.indices 49806=2*b
 second_eq : s.indices 49807=output+2*a
 end_eq : s.indices 49808=output+2*(a+b)
 total_eq : s.indices 49809=a+b
 zero_eq : s.indices 49890=0
 two_eq : s.indices 49891=2

theorem setup_cached (radix a b left right output : ℕ) (s : MachineState)
    (ha : s.indices 49650=a) (hb : s.indices 49651=b)
    (hl : s.indices 49652=left) (hr : s.indices 49653=right)
    (ho : s.indices 49654=output) :
    Cached a b left right output (prepared radix 0 1 setupAssignments s) := by
  constructor <;>
    simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
      ha,hb,hl,hr,ho,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.mul_comm]

theorem setup_arguments (radix a b left right output : ℕ) (s : MachineState)
    (ha : s.indices 49650=a) (hb : s.indices 49651=b)
    (hl : s.indices 49652=left) (hr : s.indices 49653=right)
    (ho : s.indices 49654=output) :
    let t:=prepared radix 0 1 setupAssignments s
    t.indices 0=2*a ∧ t.indices 15=left ∧ t.indices 16=output := by
  dsimp only
  simp [prepared_index,setupAssignments,run,applyAssignment,value,destination,
    ha,hb,hl,hr,ho,Nat.mul_comm]

theorem cached_high_transfer (a b left right output threshold : ℕ) (s t : MachineState)
    (h : Cached a b left right output s) (hb : threshold≤49800)
    (hi : ∀i,threshold≤ i → t.indices i=s.indices i) :
    Cached a b left right output t := by
  exact ⟨(hi _ (by omega)).trans h.a_eq,
    (hi _ (by omega)).trans h.b_eq,
    (hi _ (by omega)).trans h.left_eq,
    (hi _ (by omega)).trans h.right_eq,
    (hi _ (by omega)).trans h.output_eq,
    (hi _ (by omega)).trans h.aWords,
    (hi _ (by omega)).trans h.bWords,
    (hi _ (by omega)).trans h.second_eq,
    (hi _ (by omega)).trans h.end_eq,
    (hi _ (by omega)).trans h.total_eq,
    (hi _ (by omega)).trans h.zero_eq,
    (hi _ (by omega)).trans h.two_eq⟩

theorem cached_prepared (radix block next a b left right output : ℕ) (s : MachineState)
    (h : Cached a b left right output s) (xs : List Assignment)
    (hx : xs=copyAssignments ∨ xs=returnAssignments) :
    Cached a b left right output (prepared radix block next xs s) := by
  apply cached_high_transfer a b left right output 49800 s _ h (by decide)
  intro i hi
  apply prepared_high
  intro x hx'
  have hd : ∀x∈xs,destination x<49800 := by
    rcases hx with rfl|rfl <;> simp [copyAssignments,returnAssignments,destination]
  have hxd:=hd x hx'
  omega

theorem callResult_memory (radix block next : ℕ) (s : MachineState) :
    (callResult radix block next s).memory=s.memory := rfl
theorem callResult_indices (radix block next : ℕ) (s : MachineState) :
    (callResult radix block next s).indices=s.indices := rfl
theorem callResult_reals (radix block next : ℕ) (s : MachineState) :
    (callResult radix block next s).registers=s.registers := rfl
theorem callResult_pc (radix block next : ℕ) (s : MachineState) :
    (callResult radix block next s).pc=address radix next := rfl
theorem prepared_pc (radix block next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix block next xs s).pc=address radix next := rfl

theorem cached_callResult (radix block next a b left right output : ℕ) (s : MachineState)
    (h : Cached a b left right output s) :
    Cached a b left right output (callResult radix block next s) := by
  apply cached_high_transfer a b left right output 49800 s _ h (by decide)
  intro i hi
  rfl

theorem copy_arguments (radix a b left right output : ℕ) (s : MachineState)
    (h : Cached a b left right output s) :
    let t:=prepared radix 2 3 copyAssignments s
    t.indices 0=2*b ∧ t.indices 15=right ∧ t.indices 16=output+2*a := by
  dsimp only
  simp [prepared_index,copyAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.bWords,h.right_eq,h.second_eq]

theorem return_arguments (radix a b left right output : ℕ) (s : MachineState)
    (h : Cached a b left right output s) :
    let t:=prepared radix 4 5 returnAssignments s
    t.indices 0=a+b ∧ t.indices 15=output ∧
      t.indices 16=output+2*(a+b) ∧ t.indices 17=output+2*(a+b) := by
  dsimp only
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.zero_eq,h.total_eq,h.output_eq,h.end_eq]

theorem setting_high (radix block next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=setupAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 49900≤ i) :
    (prepared radix block next xs s).indices i=s.indices i := by
  apply prepared_high
  intro x hx'
  have hd : ∀x∈xs,destination x<49900 := by
    rcases hx with rfl|rfl|rfl <;>
      simp [setupAssignments,copyAssignments,returnAssignments,destination]
  have hxd:=hd x hx'
  omega

theorem returned_halted (radix : ℕ) (s : MachineState) :
    Halted (concatProgram radix) (prepared radix 4 5 returnAssignments s) :=
  program_halted radix _ (prepared_pc radix 4 5 returnAssignments s)

theorem copied_complex_words (before after : ℕ→ℝ) (source output count i : ℕ)
    (h : ∀j,j<2*count → after (output+j)=before (source+j)) (hi : i< count) :
    readComplex after output i=readComplex before source i := by
  apply Complex.ext
  · exact h (2*i) (by omega)
  · change after (output+2*i+1)=before (source+2*i+1)
    simpa only [Nat.add_assoc] using h (2*i+1) (by omega)

end NLAOrdinaryComplexConcatenateData
