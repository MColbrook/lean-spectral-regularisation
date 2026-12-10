module

/- Attributed source port of PolynomialMultipointLayoutWork; original pinned source SHA256 40b393d2efcca408b070a3cc55b18af5e106360d25023e9d934294104bfda692. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderLevelWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointLayout
open NLAPolynomialProductTreeLayout

def treeEnd (B D K : ℕ) : ℕ := levelBase B D K (K+1)
def width (K a : ℕ) : ℕ := 2^(K-a)
def remainderBase (E L a : ℕ) : ℕ := E+a*(2*L)
def workspace (E L K : ℕ) : ℕ := remainderBase E L (K+1)
def globalSize (N L : ℕ) : ℕ := N+L+2
def workspaceEnd (k W N L : ℕ) : ℕ := W+(134*k+24)*globalSize N L

theorem treeEnd_from_root (B D K : ℕ) : treeEnd B D K = levelBase B D K K+D*(2^K+1) := by
  simp [treeEnd,levelBase_succ,nodeCount_last,coefficientCapacity]

theorem width_zero (K : ℕ) : width K 0 = 2^K := by simp [width]
theorem width_last (K : ℕ) : width K K = 1 := by simp [width]
theorem width_positive (K a : ℕ) : 0 < width K a := pow_pos (by decide) _

theorem width_succ (K a : ℕ) (ha : a < K) : width K a = 2*width K (a+1) :=
  nodeCount_succ K a ha

theorem width_le (K a : ℕ) : width K a ≤ 2^K := nodeCount_le K a

theorem count_width (K a : ℕ) (ha : a ≤ K) : 2^a*width K a = 2^K := by
  have hExp : a+(K-a) = K := by omega
  rw [width,←pow_add,hExp]

theorem current_count (K a : ℕ) (ha : a ≤ K) : nodeCount K (K-a) = 2^a := by
  have hExp : K-(K-a) = a := by omega
  simp only [nodeCount,hExp]

theorem child_count (K a : ℕ) (ha : a < K) : nodeCount K (K-(a+1)) = 2*(2^a) := by
  rw [current_count K (a+1) (by omega),pow_succ]
  ring

theorem remainder_span (K a : ℕ) (ha : a < K) : 2^a*(4*width K (a+1)) = 2*(2^K) := by
  calc
    _ = 2*(2^a*(2*width K (a+1))) := by ring
    _ = 2*(2^a*width K a) := by rw [width_succ K a ha]
    _ = 2*(2^K) := by rw [count_width K a (by omega)]

theorem child_tree_base (B D K a : ℕ) (ha : a < K) :
    levelBase B D K (K-a)-(2*(2^a))*(D*(width K (a+1)+1)) = levelBase B D K (K-(a+1)) := by
  have hHeight : K-(a+1)+1 = K-a := by omega
  have hs := levelBase_succ B D K (K-(a+1))
  rw [hHeight,child_count K a ha] at hs
  change levelBase B D K (K-a) = levelBase B D K (K-(a+1))+
    (2*(2^a))*(D*(width K (a+1)+1)) at hs
  omega

theorem child_tree_end (B D K a : ℕ) (ha : a < K) :
    levelBase B D K (K-(a+1))+(2*(2^a))*(D*(width K (a+1)+1)) = levelBase B D K (K-a) := by
  have hHeight : K-(a+1)+1 = K-a := by omega
  have hs := levelBase_succ B D K (K-(a+1))
  rw [hHeight,child_count K a ha] at hs
  exact hs.symm

theorem tree_level_before_end (B D K a : ℕ) : levelBase B D K (K-a) ≤ treeEnd B D K := by
  exact levelBase_monotone B D K (by omega)

theorem remainderBase_zero (E L : ℕ) : remainderBase E L 0 = E := by simp [remainderBase]

theorem remainderBase_succ (E L a : ℕ) : remainderBase E L (a+1) = remainderBase E L a+2*L := by
  unfold remainderBase
  ring

theorem remainderBase_monotone (E L : ℕ) : Monotone (remainderBase E L) := by
  intro a b hab
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (2*L) hab) E

theorem parent_remainder_end (E K a : ℕ) (ha : a < K) :
    remainderBase E (2^K) a+2^a*(4*width K (a+1)) = remainderBase E (2^K) (a+1) := by
  rw [remainder_span K a ha,remainderBase_succ]

theorem output_remainder_end (E K a : ℕ) (ha : a < K) :
    remainderBase E (2^K) (a+1)+2^a*(4*width K (a+1)) ≤ workspace E (2^K) K := by
  rw [remainder_span K a ha,←remainderBase_succ]
  exact remainderBase_monotone E (2^K) (by omega)

theorem child_workspace_le (k N K a W : ℕ) (ha : a < K) :
    NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (width K (a+1)) W ≤ workspaceEnd k W N (2^K) := by
  unfold NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd workspaceEnd
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hWidth := width_le K a
  rw [width_succ K a ha] at hWidth
  unfold globalSize
  omega

end NLAFFTClientPolynomialMultipointLayout
