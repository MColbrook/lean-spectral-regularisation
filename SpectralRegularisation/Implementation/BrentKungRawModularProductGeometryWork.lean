module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductGeometry

def rightBase (e B : ℕ) : ℕ := B+2*e

def nodeArena (e B : ℕ) : ℕ := B+4*e

def capacity (NP NQ e : ℕ) : ℕ := NP+NQ+(e+1)

def productArena (radix NP NQ e B : ℕ) : ℕ :=
 nodeArena e B+(134*radix+24)*capacity NP NQ e

def workspaceEnd (radix NP NQ e B : ℕ) : ℕ :=
 productArena radix NP NQ e B+(335*radix+52)*e

theorem capacity_positive (NP NQ e : ℕ) : 0<capacity NP NQ e := by
 dsimp [capacity]
 omega

theorem capacity_bounds (NP NQ e : ℕ) :
 NP≤capacity NP NQ e ∧ NQ≤capacity NP NQ e ∧ e+1≤capacity NP NQ e := by
 dsimp [capacity]
 omega

theorem left_node_end_le (radix NP NQ e B : ℕ) :
 NLAPolynomialRemainderNodeCalls.workspaceEnd radix NP (nodeArena e B) e≤productArena radix NP NQ e B := by
 exact NLAPolynomialRemainderNodeBounds.workspaceEnd_le radix NP (nodeArena e B) e (e+1)
   (capacity NP NQ e) (capacity_bounds NP NQ e).1 (capacity_bounds NP NQ e).2.2 le_rfl

theorem right_node_end_le (radix NP NQ e B : ℕ) :
 NLAPolynomialRemainderNodeCalls.workspaceEnd radix NQ (nodeArena e B) e≤productArena radix NP NQ e B := by
 exact NLAPolynomialRemainderNodeBounds.workspaceEnd_le radix NQ (nodeArena e B) e (e+1)
   (capacity NP NQ e) (capacity_bounds NP NQ e).2.1 (capacity_bounds NP NQ e).2.2 le_rfl

theorem product_end_eq (radix NP NQ e B : ℕ) :
 NLABrentKungModularProductProgram.workspaceEnd radix e (productArena radix NP NQ e B)=
   workspaceEnd radix NP NQ e B := rfl

theorem ordered_buffers (radix NP NQ e B : ℕ) :
 B+2*e=rightBase e B ∧ rightBase e B+2*e=nodeArena e B ∧
 nodeArena e B≤productArena radix NP NQ e B ∧
 productArena radix NP NQ e B≤workspaceEnd radix NP NQ e B := by
 dsimp [rightBase,nodeArena,productArena,workspaceEnd]
 omega

end NLABrentKungRawModularProductGeometry
