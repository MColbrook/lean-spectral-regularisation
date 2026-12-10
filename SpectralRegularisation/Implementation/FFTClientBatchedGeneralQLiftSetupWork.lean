module

/- Attributed source port of BatchedGeneralQLiftSetupWork; original pinned source SHA256 66503bf41e46e837dd4caa2e8d41ed282cff65d134aad71d08c7c361dd1c9cc8. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchedGeneralQLiftData
open NLABatchedGeneralQOrderLift

structure Inputs (L : Layout) (s : MachineState) : Prop where
  n_eq : s.indices 0=L.n
  width_eq : s.indices 1=L.width
  rhs_eq : s.indices 2=L.rhs
  weights_eq : s.indices 15=L.weights
  left_eq : s.indices 16=L.left
  right_eq : s.indices 17=L.right
  base_eq : s.indices 19=L.base

def setupAssignments : List Assignment := [
  .literal 28699 0,.add 28600 0 28699,.add 28601 1 28699,.add 28602 2 28699,
  .add 28603 15 28699,.add 28604 16 28699,.add 28605 17 28699,.add 28606 19 28699,
  .literal 28698 1,.literal 28697 2,
  .mul 28610 28600 28697,.add 28610 28610 28697,.sub 28611 28600 28698,
  .sub 28612 28610 28611,.mul 28613 28600 28697,.sub 28613 28613 28697,
  .add 28614 28612 28613,.add 28615 28606 28610,
  .mul 28620 28601 28610,.mul 28620 28620 28697,.add 28616 28615 28620,.add 28616 28616 28610,
  .mul 28620 28602 28610,.mul 28620 28620 28697,.add 28617 28616 28620,
  .mul 28620 28610 28697,.add 28617 28617 28620,
  .add 0 28601 28699,.add 1 28611 28699,.add 2 28610 28699,.add 3 28612 28699,
  .add 15 28604 28699,.add 16 28615 28699]

def rightAssignments : List Assignment := [
  .add 0 28602 28699,.add 1 28600 28699,.add 2 28610 28699,.literal 3 0,
  .add 15 28605 28699,.add 16 28616 28699]

def coreAssignments : List Assignment := [
  .literal 0 1,.add 1 28601 28699,.add 2 28602 28699,.literal 3 1,
  .add 4 28610 28699,.add 5 28600 28699,.add 6 28614 28699,.literal 7 0,.literal 8 1,
  .add 15 28603 28699,.add 16 28615 28699,.add 17 28616 28699,.literal 18 0,
  .add 19 28617 28699,.literal 20 0]

def cropAssignments : List Assignment := [
  .mul 28520 28614 28697,.add 28521 16 28520,.add 28522 15 28699,
  .add 0 28602 28699,.add 1 28614 28699,.add 2 28613 28699,.add 3 28612 28699,
  .add 15 28522 28699,.add 16 28521 28699]

def reverseAssignments : List Assignment := [.add 0 28602 28699,.add 1 28613 28699]

structure Cached (L : Layout) (s : MachineState) : Prop where
  n_eq : s.indices 28600=L.n
  width_eq : s.indices 28601=L.width
  rhs_eq : s.indices 28602=L.rhs
  weights_eq : s.indices 28603=L.weights
  left_eq : s.indices 28604=L.left
  right_eq : s.indices 28605=L.right
  base_eq : s.indices 28606=L.base
  order_eq : s.indices 28610=order L.n
  truncation_eq : s.indices 28611=truncation L.n
  gap_eq : s.indices 28612=gap L.n
  keep_eq : s.indices 28613=quotientCount L.n
  core_eq : s.indices 28614=coreCount L.n
  leftBase_eq : s.indices 28615=leftBase L
  rightBase_eq : s.indices 28616=rightBase L
  buffer_eq : s.indices 28617=buffer L
  zero_eq : s.indices 28699=0
  one_eq : s.indices 28698=1
  two_eq : s.indices 28697=2

theorem setup_length : setupAssignments.length=33 := by decide
theorem right_length : rightAssignments.length=6 := by decide
theorem core_length : coreAssignments.length=15 := by decide
theorem crop_length : cropAssignments.length=9 := by decide
theorem reverse_length : reverseAssignments.length=2 := by decide

theorem cached_transfer (L : Layout) (s t : MachineState) (h : Cached L s)
    (hi : ∀ i,28600 ≤ i → t.indices i=s.indices i) : Cached L t := by
  constructor
  · exact (hi 28600 (by decide)).trans h.n_eq
  · exact (hi 28601 (by decide)).trans h.width_eq
  · exact (hi 28602 (by decide)).trans h.rhs_eq
  · exact (hi 28603 (by decide)).trans h.weights_eq
  · exact (hi 28604 (by decide)).trans h.left_eq
  · exact (hi 28605 (by decide)).trans h.right_eq
  · exact (hi 28606 (by decide)).trans h.base_eq
  · exact (hi 28610 (by decide)).trans h.order_eq
  · exact (hi 28611 (by decide)).trans h.truncation_eq
  · exact (hi 28612 (by decide)).trans h.gap_eq
  · exact (hi 28613 (by decide)).trans h.keep_eq
  · exact (hi 28614 (by decide)).trans h.core_eq
  · exact (hi 28615 (by decide)).trans h.leftBase_eq
  · exact (hi 28616 (by decide)).trans h.rightBase_eq
  · exact (hi 28617 (by decide)).trans h.buffer_eq
  · exact (hi 28699 (by decide)).trans h.zero_eq
  · exact (hi 28698 (by decide)).trans h.one_eq
  · exact (hi 28697 (by decide)).trans h.two_eq

theorem setup_values (L : Layout) (s : MachineState) (h : Inputs L s) :
    Cached L (run setupAssignments s) ∧
      (run setupAssignments s).indices 0=L.width ∧
      (run setupAssignments s).indices 1=truncation L.n ∧
      (run setupAssignments s).indices 2=order L.n ∧ (run setupAssignments s).indices 3=gap L.n ∧
      (run setupAssignments s).indices 15=L.left ∧ (run setupAssignments s).indices 16=leftBase L := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
      h.n_eq,h.width_eq,h.rhs_eq,h.weights_eq,h.left_eq,h.right_eq,h.base_eq,
      order,truncation,gap,quotientCount,coreCount,leftBase,rightBase,buffer,
      Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc]
  all_goals simp [setupAssignments,run,applyAssignment,destination,value,
    h.n_eq,h.width_eq,h.rhs_eq,h.weights_eq,h.left_eq,h.right_eq,h.base_eq,
    order,truncation,gap,quotientCount,coreCount,leftBase,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.mul_comm]

theorem right_values (L : Layout) (s : MachineState) (h : Cached L s) :
    (run rightAssignments s).indices 0=L.rhs ∧ (run rightAssignments s).indices 1=L.n ∧
      (run rightAssignments s).indices 2=order L.n ∧ (run rightAssignments s).indices 3=0 ∧
      (run rightAssignments s).indices 15=L.right ∧ (run rightAssignments s).indices 16=rightBase L := by
  simp [rightAssignments,run,applyAssignment,destination,value,h.n_eq,h.rhs_eq,h.order_eq,h.right_eq,h.rightBase_eq,h.zero_eq]

theorem core_values (L : Layout) (s : MachineState) (h : Cached L s) :
    NLAFFTClientBatchedCoreTwoProductData.Inputs (coreLayout L) (run coreAssignments s) := by
  constructor <;> simp [coreAssignments,run,applyAssignment,destination,value,coreLayout,
    h.width_eq,h.rhs_eq,h.order_eq,h.n_eq,h.core_eq,h.weights_eq,h.leftBase_eq,h.rightBase_eq,h.buffer_eq,h.zero_eq]

theorem crop_values (L : Layout) (s : MachineState) (h : Cached L s) (source : ℕ)
    (h15 : s.indices 15=source) (h16 : s.indices 16=source+2*(coreCount L.n)*L.rhs) :
    (run cropAssignments s).indices 0=L.rhs ∧ (run cropAssignments s).indices 1=coreCount L.n ∧
      (run cropAssignments s).indices 2=quotientCount L.n ∧ (run cropAssignments s).indices 3=gap L.n ∧
      (run cropAssignments s).indices 15=source ∧
      (run cropAssignments s).indices 16=source+2*(coreCount L.n)*L.rhs+2*coreCount L.n := by
  simp [cropAssignments,run,applyAssignment,destination,value,h.rhs_eq,h.core_eq,h.keep_eq,h.gap_eq,
    h.zero_eq,h.two_eq,h15,h16,Nat.mul_comm]

theorem reverse_values (L : Layout) (s : MachineState) (h : Cached L s) :
    (run reverseAssignments s).indices 0=L.rhs ∧ (run reverseAssignments s).indices 1=quotientCount L.n ∧
      (run reverseAssignments s).indices 15=s.indices 15 ∧ (run reverseAssignments s).indices 16=s.indices 16 := by
  simp [reverseAssignments,run,applyAssignment,destination,value,h.rhs_eq,h.keep_eq,h.zero_eq]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 28700 ≤ i) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈setupAssignments,destination a<28700 := by simp [setupAssignments,destination]
  have h:=hd a ha
  omega

theorem setting_high (a : List Assignment)
    (h : a=rightAssignments ∨ a=coreAssignments ∨ a=cropAssignments ∨ a=reverseAssignments)
    (s : MachineState) (i : ℕ) (hi : 28600 ≤ i) : (run a s).indices i=s.indices i := by
  apply run_index_outside
  intro x hx
  have hd : ∀ x∈a,destination x<28600 := by
    rcases h with rfl|rfl|rfl|rfl <;> simp [rightAssignments,coreAssignments,cropAssignments,reverseAssignments,destination]
  have hlt:=hd x hx
  omega

end NLAFFTClientBatchedGeneralQLiftSetup
