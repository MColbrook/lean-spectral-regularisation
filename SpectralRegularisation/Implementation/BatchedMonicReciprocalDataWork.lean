module

public import SpectralRegularisation.Implementation.BatchedModularReciprocalMachineWork
public import SpectralRegularisation.Implementation.NewtonDivisionPreparationWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

/-! Concrete persistent-prefix placement for the next executed monic-Q
reciprocal frontend. No buffer is declared fresh from a finite-tail witness.
The prefix will contain the copied inverse after shared scratch is released. -/
noncomputable section
namespace NLABatchedMonicReciprocalData
open Polynomial NLANewtonReciprocal NLANewtonDivisionAlgebra
open NLABatchedModularReciprocalMachine

def reversedBase (n arena : ℕ) : ℕ := arena+2*n
def workBase (n arena : ℕ) : ℕ := reversedBase n arena+2*(n+1)
def precision (n : ℕ) : ℕ := capacity (n+1) (n-1)
def temporaryBase (n arena : ℕ) : ℕ := workBase n arena+2*precision n
def endAddress (K n arena : ℕ) : ℕ :=
  workBase n arena+10*precision n+NLAToomRootExecution.scratchWords K (precision n)

theorem reverse_table_eq (n : ℕ) (Q : ℂ[X]) (hQ : Q.Monic) (hn : Q.natDegree=n) :
    truncate (n+1) (Q.reflect n)=Q.reverse := by
  simpa only [hn] using NLANewtonDivisionPreparation.effective_reverse Q hQ

theorem reverse_degree (n : ℕ) (Q : ℂ[X]) (hn : Q.natDegree=n) :
    Q.reverse.degree<n+1 := by
  have h:=Polynomial.reverse_natDegree_le Q
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show Q.reverse.natDegree<n+1 by omega))

theorem reverse_constant_ne_zero (Q : ℂ[X]) (hQ : Q.Monic) : Q.reverse.coeff 0≠0 := by
  rw [monic_reverse_constant Q hQ]
  exact one_ne_zero

theorem source_before_reverse (n source arena : ℕ) (h : source+2*(n+1) ≤ arena) :
    source+2*(n+1) ≤ reversedBase n arena := by
  dsimp only [reversedBase]
  omega

theorem inverse_before_work (n arena : ℕ) : arena+2*(n-1) ≤ workBase n arena := by
  dsimp only [workBase,reversedBase]
  omega

theorem inverse_before_temporary (n arena : ℕ) : arena+2*(n-1) ≤ temporaryBase n arena := by
  exact (inverse_before_work n arena).trans (by dsimp only [temporaryBase];omega)

end NLABatchedMonicReciprocalData
