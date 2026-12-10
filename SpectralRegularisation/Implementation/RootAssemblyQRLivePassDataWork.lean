module

public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixNormalizerWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatrixColumnStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator InnerProduct

def storedColumn {k:ℕ} (s:MachineState) (base:ℕ) (v:EuclideanSpace ℂ (Fin k)):Prop:=
  ∀ i:Fin k,s.memory (base+2*i.val)=(v i).re ∧ s.memory (base+2*i.val+1)=(v i).im

/-- The register contract of the fixed physical pass. The input words
include both actual coefficient vectors before the subsequent R sum. -/
structure CompletedQRPass {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) (s:MachineState) where
  a₁:EuclideanSpace ℂ (Fin k)
  a₂:EuclideanSpace ℂ (Fin k)
  y₁:EuclideanSpace ℂ (Fin n)
  y₂:EuclideanSpace ℂ (Fin n)
  rank:s.indices 178101=k
  bits:s.indices 178103=b ⟨k,next⟩
  dim:s.indices 178100=n
  residual_span:s.indices 178152+2*n≤s.indices 31
  left_span:s.indices 178153+2*k≤s.indices 31
  right_span:s.indices 178151+2*k≤s.indices 31
  residual:storedColumn s (s.indices 178152) (x ⟨k,next⟩-y₁-y₂)
  coeff₁:storedColumn s (s.indices 178153) a₁
  coeff₂:storedColumn s (s.indices 178151) a₂
  qa:‖a₁-((columnMap A)†) (x ⟨k,next⟩)‖≤(columnAccuracy (b ⟨k,next⟩))^20
  qy:‖y₁-columnMap A a₁‖≤(columnAccuracy (b ⟨k,next⟩))^20
  qb:‖a₂-((columnMap A)†) (x ⟨k,next⟩-y₁)‖≤(columnAccuracy (b ⟨k,next⟩))^20
  qz:‖y₂-columnMap A a₂‖≤(columnAccuracy (b ⟨k,next⟩))^20

theorem completed_pass_normalizer {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (w:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (state:MachineState) (data:CompletedQRPass next x b A state) (h:QRPrefix next.le x b A R)
    (biorth:∀ i l,w i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖w i‖≤((2^(b i):ℕ):ℝ)) (budget:(2*n)^4≤2^(b ⟨k,next⟩)) (normalized:‖x ⟨k,next⟩‖≤2):
    let j:Fin n:=⟨k,next⟩
    let u:=x j-data.y₁-data.y₂
    let e:=columnAccuracy (b j)
    (4/5:ℝ)*e≤‖u‖ ∧ ‖u‖≤4 ∧ ∀ d:ℝ,‖u‖≤d → d≤(1+e^10)*‖u‖ →
      QRPrefix next x b (extendColumns A ((d:ℂ)⁻¹ • u)) (extendTriangular R (data.a₁+data.a₂) d):=by
  exact prefix_normalizer next x w b A R data.a₁ data.a₂ data.y₁ data.y₂ biorth ordered dual_bound h budget normalized
    data.qa data.qy data.qb data.qz
end NLARootMixedQR
end
