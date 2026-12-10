module

/- Mathematical layout of the actual level sequence. These are specification
   values; the root program computes them using ordinary Nat instructions. -/
public import SpectralRegularisation.Implementation.PolynomialProductTreeAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTreeLayout

def nodeCount (K h : ℕ) : ℕ := 2^(K-h)
def coefficientCapacity (h : ℕ) : ℕ := 2^h+1

def prefixSlots (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => prefixSlots K h+nodeCount K h*coefficientCapacity h

def levelBase (B D K h : ℕ) : ℕ := B+D*prefixSlots K h

theorem nodeCount_zero (K : ℕ) : nodeCount K 0 = 2^K := by simp [nodeCount]
theorem nodeCount_last (K : ℕ) : nodeCount K K = 1 := by simp [nodeCount]
theorem coefficientCapacity_zero : coefficientCapacity 0 = 2 := rfl
theorem coefficientCapacity_succ (h : ℕ) : coefficientCapacity (h+1) = 2*coefficientCapacity h-1 := by
  exact (NLAPolynomialProductTreeAlgebra.parent_capacity h).symm

theorem nodeCount_positive (K h : ℕ) : 0 < nodeCount K h := by
  exact pow_pos (by decide) _

theorem nodeCount_succ (K h : ℕ) (hh : h < K) : nodeCount K h = 2*nodeCount K (h+1) := by
  have hExp : K-h = K-(h+1)+1 := by omega
  simp only [nodeCount,hExp,pow_succ]
  ring

theorem nodeCount_half (K h : ℕ) (hh : h < K) : nodeCount K h/2 = nodeCount K (h+1) := by
  rw [nodeCount_succ K h hh]
  omega

theorem nodeCount_le (K h : ℕ) : nodeCount K h ≤ 2^K := by
  exact Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (Nat.sub_le K h)

theorem row_slots (K h : ℕ) (hh : h ≤ K) :
    nodeCount K h*coefficientCapacity h = 2^K+nodeCount K h := by
  have hExponents : K-h+h = K := Nat.sub_add_cancel hh
  have hPower : 2^(K-h)*2^h = 2^K := by rw [←pow_add,hExponents]
  simp only [nodeCount,coefficientCapacity,Nat.mul_add,Nat.mul_one,hPower]

theorem prefixSlots_succ (K h : ℕ) :
    prefixSlots K (h+1) = prefixSlots K h+nodeCount K h*coefficientCapacity h := rfl

theorem prefixSlots_monotone (K : ℕ) : Monotone (prefixSlots K) := by
  apply monotone_nat_of_le_succ
  intro h
  simp only [prefixSlots_succ]
  omega

theorem prefixSlots_bound (K h : ℕ) (hh : h ≤ K+1) : prefixSlots K h ≤ h*(2*2^K) := by
  induction h with
  | zero => simp [prefixSlots]
  | succ h ih =>
    have hPrev : h ≤ K+1 := by omega
    have hLevel : h ≤ K := by omega
    rw [prefixSlots_succ,row_slots K h hLevel]
    have hNodes := nodeCount_le K h
    have hInd := ih hPrev
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem levelBase_zero (B D K : ℕ) : levelBase B D K 0 = B := by simp [levelBase,prefixSlots]

theorem levelBase_succ (B D K h : ℕ) :
    levelBase B D K (h+1) = levelBase B D K h+nodeCount K h*(D*coefficientCapacity h) := by
  simp only [levelBase,prefixSlots_succ]
  ring

theorem levelBase_monotone (B D K : ℕ) : Monotone (levelBase B D K) := by
  intro h j hj
  exact Nat.add_le_add_left (Nat.mul_le_mul_left D (prefixSlots_monotone K hj)) B

theorem parent_inputs_end (B D K h : ℕ) (hh : h < K) :
    levelBase B D K h+2*nodeCount K (h+1)*(D*coefficientCapacity h) = levelBase B D K (h+1) := by
  rw [levelBase_succ,nodeCount_succ K h hh]

theorem tree_memory_bound (B D K : ℕ) :
    levelBase B D K (K+1) ≤ B+D*((K+1)*(2*2^K)) := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_left D (prefixSlots_bound K (K+1) le_rfl)) B

end NLAPolynomialProductTreeLayout
