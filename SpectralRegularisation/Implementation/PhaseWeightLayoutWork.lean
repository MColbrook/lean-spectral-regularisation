module

public import SpectralRegularisation.Implementation.PhaseWeightProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightLayout

def taylorCount (A : ℕ) : ℕ := 64*A+1
def padCount (K A : ℕ) : ℕ := K+taylorCount A
def outputCount (K A : ℕ) : ℕ := padCount K A-1
def gPad (A B : ℕ) : ℕ := B+2*taylorCount A
def taylorPad (K A B : ℕ) : ℕ := gPad A B+2*padCount K A
def productBase (K A B : ℕ) : ℕ := taylorPad K A B+2*padCount K A
def scratchBase (K A B : ℕ) : ℕ := productBase K A B+4*padCount K A
def workspaceEnd (k K A B : ℕ) : ℕ := scratchBase K A B+67*k*padCount K A

theorem padCount_positive (K A : ℕ) : 0<padCount K A := by
  unfold padCount taylorCount;omega

theorem outputCount_eq (K A : ℕ) : outputCount K A=K+64*A := by
  unfold outputCount padCount taylorCount;omega

theorem outputCount_positive (K A : ℕ) (hK : 0<K) : 0<outputCount K A := by
  rw [outputCount_eq];omega

theorem source_counts_le (K A : ℕ) : K≤padCount K A ∧ taylorCount A≤padCount K A := by
  unfold padCount;omega

theorem arena_bounds (k K A B : ℕ) :
    B+2*taylorCount A≤gPad A B ∧ gPad A B+2*padCount K A≤taylorPad K A B ∧
      taylorPad K A B+2*padCount K A≤productBase K A B ∧
      productBase K A B+4*padCount K A≤workspaceEnd k K A B := by
  simp [gPad,taylorPad,productBase,scratchBase,workspaceEnd]

theorem product_degree (K A : ℕ) (g : Polynomial ℂ) (c0 : ℂ) (hg : g.natDegree<K) :
    (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).degree<
      (outputCount K A:WithBot ℕ) := by
  have h:=NLAWeightedPolynomialPreprocess.objective_degree_lt_count K A g c0 hg
  have hn : (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).natDegree<outputCount K A := by
    simpa only [outputCount_eq,NLAWeightedPolynomialPreprocess.objectiveCount] using h
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hn)

end NLAPhaseWeightLayout
