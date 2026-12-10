module

public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyQRAdjointPassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProduct

theorem prefix_operator_cap {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (h:QRPrefix next.le x b A R) (ordered:∀ i j:Fin n,i<j → b j≤b i) (budget:(2*n)^4≤2^(b ⟨k,next⟩)):‖A‖≤2:=by
  let s:=columnAccuracy (b ⟨k,next⟩)
  have gram:=gram_bound_of_entries A (sq_nonneg s) (fun i j ij=>(h.gram i j ij).trans (previous_tolerance_order next b ordered j))
  have hn:1≤n:=by omega
  obtain ⟨ps,tiny,floor⟩:=precision_floor hn budget
  change 0<s at ps
  change s≤1/16 at tiny
  change 16*(n:ℝ)^2*s≤1 at floor
  have hk:(k:ℝ)≤n:=by exact_mod_cast next.le
  have nn:(1:ℝ)≤n:=by exact_mod_cast hn
  have sn:s≤(n:ℝ):=by linarith only [tiny,nn]
  have tmp:=mul_le_mul_of_nonneg_left sn (by positivity:0≤(n:ℝ)*s)
  have fromGram:=gram.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg s))
  have small:‖(columnMap A)† ∘L columnMap A-ContinuousLinearMap.id ℂ _‖≤1/16:=by nlinarith only [tmp,floor,fromGram]
  have cap:‖columnMap A‖≤5/4:=(adjoint_pass_bounds (columnMap A) small le_rfl).1
  rw [Matrix.l2_opNorm_def]
  change ‖columnMap A‖≤2
  linarith only [cap]
end NLARootMixedQR
end
