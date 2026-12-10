module

public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixCertificateWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatrixColumnStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProduct

def prefixSource {n k:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n))
    (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (i:Fin n):EuclideanSpace ℂ (Fin n):=
  if h:i.val<k then rebuiltColumn A R ⟨i.val,h⟩ else x i

theorem columnMap_rebuilt {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (i:Fin k):
    columnMap A (Matrix.toEuclideanCLM (𝕜:=ℂ) R (EuclideanSpace.basisFun (Fin k) ℂ i))=
    rebuiltColumn A R i:=by
  rw [EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective
  change A *ᵥ (R *ᵥ Pi.single i (1:ℂ))=fun l=>(A*R) l i
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  rfl

theorem prefix_source_hypotheses {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (old:QRPrefix next.le x b A R):
    let j:Fin n:=⟨k,next⟩
    let x':=prefixSource x A R
    (∀ i:Fin n,i<j → ‖x' i-x i‖≤1/(((2^(b i):ℕ):ℝ))^8) ∧
    (∀ i:Fin k,columnMap A (Matrix.toEuclideanCLM (𝕜:=ℂ) R (EuclideanSpace.basisFun (Fin k) ℂ i))∈
      x' '' {l:Fin n | l<j}) :=by
  intro j x'
  constructor
  · intro i lt
    have h:i.val<k:=lt
    have hi:coefficientIndex next.le ⟨i.val,h⟩=i:=by ext;rfl
    have estimate:=old.reconstruction ⟨i.val,h⟩
    rw [hi] at estimate
    simpa [x',prefixSource,h,columnAccuracy,one_div,inv_pow] using estimate
  · intro i
    refine ⟨coefficientIndex next.le i,show i.val<k from i.isLt,?_⟩
    rw [columnMap_rebuilt]
    simp [x',prefixSource,coefficientIndex,i.isLt]

theorem previous_tolerance_order {n k:ℕ} (next:k<n) (b:Fin n→ℕ)
    (ordered:∀ i j:Fin n,i<j → b j≤b i) (i:Fin k):
    (columnAccuracy (b (coefficientIndex next.le i)))^2≤(columnAccuracy (b ⟨k,next⟩))^2:=by
  have bits:=ordered (coefficientIndex next.le i) ⟨k,next⟩ (show i.val<k from i.isLt)
  apply pow_le_pow_left₀ (by unfold columnAccuracy;positivity)
  unfold columnAccuracy
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) bits
end NLARootMixedQR
end
