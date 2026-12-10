module

public import SpectralRegularisation.Implementation.RootAssemblyQRPreviousGramWork
public import SpectralRegularisation.Implementation.RootAssemblyQRAppendedGramWork
public import SpectralRegularisation.Implementation.RootAssemblyQRNewGramEntriesWork
public import SpectralRegularisation.Implementation.RootAssemblyQRNormalizedTwoPassStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
open scoped InnerProduct Matrix.Norms.L2Operator
theorem columnMap_on_basis {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (i:Fin k) :
    columnMap A (EuclideanSpace.basisFun (Fin k) ℂ i)=WithLp.toLp 2 (fun j=>A j i):=by
  rw [EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective
  change A *ᵥ Pi.single i (1:ℂ)=_
  rw [Matrix.mulVec_single_one]
  rfl

/-- Given mixed bounds on all previous upper Gram entries, one genuine
two-pass column appends the next upper Gram column, preserves every old
entry's individual precision and reconstructs x from its actual R values. -/
theorem append_two_pass {n k:ℕ} (hn:1≤n) (hk:k≤n) (A:Matrix (Fin n) (Fin k) ℂ)
    (x y₁ y₂:EuclideanSpace ℂ (Fin n)) (a₁ a₂:EuclideanSpace ℂ (Fin k)) (b:ℕ)
    (budget:(2*n)^4≤2^b) (tol:Fin k→ℝ) (d:ℝ):
    let Q:=columnMap A
    let s:=((2:ℝ)^b)⁻¹
    let u:=x-y₁-y₂
    let q:EuclideanSpace ℂ (Fin n):=(d:ℂ)⁻¹ • u
    let B:=extendColumns A q
    (∀ i:Fin k,tol i≤s^2) → (∀ i j:Fin k,i≤j → ‖(Aᴴ*A-1:Matrix (Fin k) (Fin k) ℂ) i j‖≤tol j) → ‖x‖≤2 →
    ‖a₁-(Q†) x‖≤s^20 → ‖y₁-Q a₁‖≤s^20 →
    ‖a₂-(Q†) (x-y₁)‖≤s^20 → ‖y₂-Q a₂‖≤s^20 → (4/5:ℝ)*s≤‖u‖ →
    ‖u‖≤d → d≤(1+s^10)*‖u‖ →
    0<d ∧ (∀ i j:Fin (k+1), i≤j → ‖(Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i j‖≤Fin.snoc (α:=fun _:Fin (k+1)=>ℝ) tol (s^2) j) ∧
    ‖Q (a₁+a₂)+(d:ℂ) • q-x‖≤s^8:=by
  intro Q s u q B order old normx aa yy ab yz away lower upper
  have gram:=gram_bound_of_entries A (sq_nonneg s) (fun i j ij=>(old i j ij).trans (order j))
  have le:(k:ℝ)≤n:=by exact_mod_cast hk
  have eg:=gram.trans (mul_le_mul_of_nonneg_right le (sq_nonneg s))
  obtain ⟨_,_,_,_,_,pos,overlap,unit,recon⟩:=
    two_pass_normalized_column Q x a₁ a₂ y₁ y₂ n b hn budget d eg normx aa yy ab yz away lower upper
  obtain ⟨cross,diag⟩:=new_gram_entries Q q overlap unit
  have cols (i:Fin k):‖inner ℂ (WithLp.toLp 2 (fun j=>A j i)) q‖≤s^2:=by
    simpa only [Q,columnMap_on_basis] using cross i
  exact ⟨pos,extended_gram_upper A q tol (s^2) old cols diag,recon⟩
end NLARootMixedQR
end
