module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryProgramWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Target specification for the ordinary evaluated-entry writer. These propositions are
obligations, not assumed correctness axioms. Source and output may occur in either order, so
dead scalar scratch can be reused after scattering results into a stable lower table. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree

def matrixEntryIndex (k row column node : ℕ) : ℕ := (node*k+row)*k+column

def EntryPost (N k row column values table : ℕ) (initial final : MachineState) : Prop :=
  final.indices 43010=N ∧
  (∀ node,node<N → readComplex final.memory table (matrixEntryIndex k row column node)=
    (if row=column then 1 else 0)-readComplex initial.memory values node) ∧
  (∀ address,(∀ node,node<N →
      address≠table+2*matrixEntryIndex k row column node ∧
      address≠table+2*matrixEntryIndex k row column node+1) → final.memory address=initial.memory address) ∧
  (∀ r,r<43007 → final.indices r=initial.indices r) ∧
  (∀ r,43100≤r → final.indices r=initial.indices r) ∧
  (∀ r,12≤r → final.registers r=initial.registers r)

def EntryStandaloneClaim : Prop :=
  ∀ (N k row column values table : ℕ) (initial : MachineState),
    initial.pc=0 → initial.indices 43000=N → initial.indices 43001=k →
    initial.indices 43002=row → initial.indices 43003=column →
    initial.indices 43004=values → initial.indices 43005=table →
    (N=0 ∨ row<k ∧ column<k) →
    (values+2*N≤table ∨ table+2*N*k*k≤values) →
    ∃ ticks final,execute entryProgram ticks initial=some final ∧ Halted entryProgram final ∧
      ticks≤19*N+10 ∧ EntryPost N k row column values table initial final

theorem matrixEntryIndex_bound (N k row column node : ℕ)
    (hNode : node<N) (hRow : row<k) (hColumn : column<k) :
    matrixEntryIndex k row column node<N*k*k := by
  have hFirst : node*k+row<N*k := by
    calc
      _ < node*k+k := Nat.add_lt_add_left hRow _
      _ = (node+1)*k := by ring
      _ ≤ N*k := Nat.mul_le_mul_right k hNode
  unfold matrixEntryIndex
  calc
    _ < (node*k+row)*k+k := Nat.add_lt_add_left hColumn _
    _ = (node*k+row+1)*k := by ring
    _ ≤ N*k*k := Nat.mul_le_mul_right k hFirst

theorem matrixEntryIndex_injective_node (k row column left right : ℕ) (hk : 0<k)
    (h : matrixEntryIndex k row column left=matrixEntryIndex k row column right) : left=right := by
  rcases Nat.lt_trichotomy left right with hlt|heq|hgt
  · have h1:=Nat.mul_lt_mul_of_pos_right hlt hk
    have h2:=Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right h1 row) hk
    have h3:=Nat.add_lt_add_right h2 column
    exact False.elim ((Nat.ne_of_lt h3) h)
  · exact heq
  · have h1:=Nat.mul_lt_mul_of_pos_right hgt hk
    have h2:=Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right h1 row) hk
    have h3:=Nat.add_lt_add_right h2 column
    exact False.elim ((Nat.ne_of_lt h3) h.symm)

end NLAReferenceCauchyPencilEntry
