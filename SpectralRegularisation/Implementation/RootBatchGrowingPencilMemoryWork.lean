module

public import SpectralRegularisation.Implementation.RootBatchFreshPencilReferencePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem copyRead {n B F:ℕ}{u v:ℕ→ℝ}(room:B+2*n≤F)(pre:∀ x,x<F → u x=v x)(i:ℕ)(hi:i<n):
    NLAPolynomialDegree.readComplex u B i=NLAPolynomialDegree.readComplex v B i:=by apply Complex.ext <;> apply pre <;> omega
theorem square_before {n B F:ℕ}{u v:ℕ→ℝ}(live:B+2*n*n≤F)(pre:∀ x,x<F → u x=v x):
    NLALocalIterationStoredReference.squareWords n B u=NLALocalIterationStoredReference.squareWords n B v:=by
  funext i j
  apply copyRead (n:=n*n) (by simpa only [Nat.mul_assoc] using live) pre
  have h:=Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at h
  have:=j.isLt;omega
theorem nodes_before {n B F:ℕ}{u v:ℕ→ℝ}(live:B+2*n≤F)(pre:∀ x,x<F → u x=v x):
    lambdaVector n B u=lambdaVector n B v:=by funext i;exact copyRead live pre i.val i.isLt
theorem stored_before {n B F:ℕ}{u v:ℕ→ℝ}(live:B+(6*n+2)≤F)(pre:∀ x,x<F → u x=v x):
    storedTerm n B u=storedTerm n B v:=by
  unfold storedTerm
  congr 1
  · apply Complex.ext <;> apply pre <;> omega
  · funext i;apply copyRead (n:=n) (by omega) pre i.val i.isLt
  · funext i;apply copyRead (n:=n) (by omega) pre i.val i.isLt
  · funext i;apply pre;have:=i.isLt;omega
  · funext i;apply pre;have:=i.isLt;omega
theorem terms_before {n k B F:ℕ}{u v:ℕ→ℝ}(live:recordBase n B (k+1)≤F)(pre:∀ x,x<F → u x=v x):
    ledgerTerms (storedTerm n B u) (recordBase n B 1) k u=ledgerTerms (storedTerm n B v) (recordBase n B 1) k v:=by
  rw [bank_terms,bank_terms];funext j
  apply stored_before _ pre
  unfold recordBase at live ⊢
  have l:=Nat.mul_le_mul_left (6*n+2) j.isLt
  rw [Nat.mul_succ] at l
  omega
end NLARootBatch.Log.Pack
end
