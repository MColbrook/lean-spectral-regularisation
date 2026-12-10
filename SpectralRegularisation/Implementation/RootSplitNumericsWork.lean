module

/- Exact source choices in the separating-annulus/root recursion.
   The divisions here specify integer parameters; the enclosing machine will
   compute them with the existing charged FixedNaturalQuotientWork loop.
   Decimal0.155 is represented by the exact rational31/200. -/
public import Mathlib.Tactic

@[expose] public section

namespace NLARootSplitNumerics

def lowerCount (m : ℕ) : ℕ := (m+49)/50
def upperCount (m : ℕ) : ℕ := m-lowerCount m
def derivativeOrder (m : ℕ) : ℕ := 17*m/20
def derivativeDegree (m : ℕ) : ℕ := m-derivativeOrder m
def dilation (m : ℕ) : ℕ := m+3

theorem balanced_counts (m : ℕ) (hm : 200<m) :
    1 ≤ lowerCount m ∧ lowerCount m ≤ upperCount m ∧ upperCount m<m ∧ lowerCount m+upperCount m=m := by
  dsimp only [upperCount,lowerCount]
  omega

theorem derivative_order_bounds (m : ℕ) (hm : 200<m) :
    m/2 ≤ derivativeOrder m ∧ derivativeOrder m<m := by
  unfold derivativeOrder
  omega

theorem derivative_degree_bounds (m : ℕ) (hm : 200<m) :
    0<derivativeDegree m ∧ 200*derivativeDegree m<31*m := by
  unfold derivativeDegree derivativeOrder
  omega

theorem common_shell_mass (m : ℕ) (hm : 200<m) :
    22*m ≤ 25*(m-6*lowerCount m+6) ∧ derivativeOrder m<m-6*lowerCount m+6 := by
  unfold lowerCount derivativeOrder
  omega

theorem common_derivative_dilation (m : ℕ) (hm : 200<m) :
    2*derivativeDegree m+2 ≤ dilation m := by
  unfold derivativeDegree derivativeOrder dilation
  omega

end NLARootSplitNumerics
