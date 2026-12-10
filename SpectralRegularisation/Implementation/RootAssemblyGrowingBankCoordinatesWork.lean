module

public import SpectralRegularisation.Implementation.RootBatchPencilRecordBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log
open scoped BigOperators
def logRight {n h:ℕ} (terms:Fin h→Term n):Matrix (Fin n) (Fin h) ℂ:=fun i j=>(terms j).a i
def logLeft {n h:ℕ} (terms:Fin h→Term n):Matrix (Fin h) (Fin n) ℂ:=fun i j=>(terms i).b j
def logWeight {n h:ℕ} (terms:Fin h→Term n):Matrix (Fin h) (Fin h) ℂ:=diagonal (fun i=>(terms i).t)

theorem bank_coordinate_sum {n h:ℕ} (terms:Fin h→Term n):
    logRight terms*logWeight terms*logLeft terms=∑j,coord (terms j):=by
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [logWeight,Matrix.mul_diagonal]
  change ((terms t).a i*(terms t).t)*(terms t).b j=(terms t).t*((terms t).a i*(terms t).b j)
  ring

/-- The coordinate matrix encoded by the whole physical bank is exactly the
difference of the current updated matrix and the original reference in its
biorthogonal eigenbasis, including the starter record. -/
theorem bank_coordinate_difference {n:ℕ} (X W:CMatrix n) (nodes:Fin n→ℂ) (base k:ℕ) (mem:ℕ→ℝ)
    (wx:W*X=1):
    let head:=storedTerm n base mem
    let actual:=currentMatrix (X*(diagonal nodes+coord head)*W) X W (recordBase n base 1) k mem
    let reference:=X*diagonal nodes*W
    let terms:=fun i:Fin (k+1)=>storedTerm n (recordBase n base i.val) mem
    W*(actual-reference)*X=logRight terms*logWeight terms*logLeft terms:=by
  intro head actual reference terms
  have cur:=ledger_coords nodes head X W (recordBase n base 1) k mem
  have tr:ledgerTerms head (recordBase n base 1) k mem=terms:=bank_terms mem
  rw [tr] at cur
  change W*(currentMatrix (X*(diagonal nodes+coord head)*W) X W (recordBase n base 1) k mem-X*diagonal nodes*W)*X=_
  rw [cur,Matrix.mul_add,Matrix.add_mul]
  have cancel:X*diagonal nodes*W+X*(∑j,coord (terms j))*W-X*diagonal nodes*W=X*(∑j,coord (terms j))*W:=by abel
  rw [cancel,bank_coordinate_sum]
  calc
    W*(X*(∑j,coord (terms j))*W)*X=(W*X)*(∑j,coord (terms j))*(W*X):=by simp only [Matrix.mul_assoc]
    _=∑j,coord (terms j):=by rw [wx,Matrix.one_mul,Matrix.mul_one]
end NLARootBatch.FactoredPerturbation
end
