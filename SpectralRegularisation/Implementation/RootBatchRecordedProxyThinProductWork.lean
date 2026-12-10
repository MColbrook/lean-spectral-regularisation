module

public import SpectralRegularisation.Implementation.RootBatchActualLoggedReferenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open Matrix DeterministicSpectralRegularisation NLARootBatch.FactoredPerturbation
open scoped BigOperators
def weightedRecordedLeft {n k:ℕ}(z:Fin k→Term n):Matrix (Fin n) (Fin k) ℂ:=fun i j=>(z j).t*((z j).u0 i:ℂ)
def recordedRightMatrix {n k:ℕ}(z:Fin k→Term n):Matrix (Fin k) (Fin n) ℂ:=fun j i=>((z j).v0 i:ℂ)
theorem nominal_term_product {n k:ℕ}(z:Fin k→Term n):
    weightedRecordedLeft z*recordedRightMatrix z=∑j,nominal (z j):=by
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl;intro x _
  change ((z x).t*((z x).u0 i:ℂ))*((z x).v0 j:ℂ)=(z x).t*(((z x).u0 i:ℂ)*((z x).v0 j:ℂ))
  ring
theorem proxy_from_nominal_factors {n:ℕ}(E:CMatrix n)(bank k:ℕ)(memory:ℕ→ℝ):
    let base:=recordBase n bank 1
    let z:=fun i:Fin k=>storedTerm n (recordBase n base i.val) memory
    proxyMatrix E base k memory=E+(weightedRecordedLeft z*recordedRightMatrix z):=by
  intro base z
  rw [nominal_term_product,proxyMatrix]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i=>nominal (storedTerm n (recordBase n base i) memory)) k).symm
end NLARootBatch.Log
end
