module

public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixCertificateWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatrixColumnStepWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPackedNormBracketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProduct
/-- Data left by the four packed products before the jth normalization. The
hypotheses refer to the actual approximate coefficients and subtraction vectors. -/
structure PackedPasses {n k:ℕ} (j:Fin n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) where
  a₁:EuclideanSpace ℂ (Fin k)
  a₂:EuclideanSpace ℂ (Fin k)
  y₁:EuclideanSpace ℂ (Fin n)
  y₂:EuclideanSpace ℂ (Fin n)
  state:MachineState
  bits:state.indices 104=b j
  count:state.indices 106=n
  real_words:∀ i:Fin n,state.memory (state.indices 105+2*i.val)=((x j-y₁-y₂) i).re
  imag_words:∀ i:Fin n,state.memory (state.indices 105+2*i.val+1)=((x j-y₁-y₂) i).im
  coefficient₁:‖a₁-((columnMap A)†) (x j)‖≤(columnAccuracy (b j))^20
  product₁:‖y₁-columnMap A a₁‖≤(columnAccuracy (b j))^20
  coefficient₂:‖a₂-((columnMap A)†) (x j-y₁)‖≤(columnAccuracy (b j))^20
  product₂:‖y₂-columnMap A a₂‖≤(columnAccuracy (b j))^20

/-- Each normalization in this finite record is an actual halted execution on
the coordinates for the current prefix. The surrounding product executions
and connections between their states are supplied by the operational caller. -/
inductive QRColumnHistory {n:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ) :
    (k:ℕ) → Matrix (Fin n) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ → ℕ → Prop where
  | nil : QRColumnHistory x b 0 0 0 0
  | append {k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ} {cost:ℕ}
      (old:QRColumnHistory x b k A R cost) (next:k<n)
      (data:PackedPasses (⟨k,next⟩:Fin n) x b A) (t:ℕ) (f:MachineState)
      (run:execute packedNormBracket t {data.state with pc:=0}=some f) (halt:Halted packedNormBracket f)
      (clock:t≤10*n+552*b ⟨k,next⟩+298) (pos:0<f.registers 14) (memory:f.memory=data.state.memory):
      QRColumnHistory x b (k+1)
        (extendColumns A (((f.registers 14:ℂ)⁻¹) • (x ⟨k,next⟩-data.y₁-data.y₂)))
        (extendTriangular R (data.a₁+data.a₂) (f.registers 14)) (cost+t)

theorem history_positive_diagonal {n k cost:ℕ} {x:Fin n→EuclideanSpace ℂ (Fin n)} {b:Fin n→ℕ}
    {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    (h:QRColumnHistory x b k A R cost):
    ∀ i:Fin k,∃ d:ℝ,0<d ∧ R i i=(d:ℂ):=by
  induction h with
  | nil => exact fun i=>Fin.elim0 i
  | @append k A R cost old next data t f run halt clock pos mem ih =>
    intro i
    refine Fin.lastCases ?_ (fun l=>?_) i
    · exact ⟨_,pos,by simp [extendTriangular]⟩
    · simpa [extendTriangular] using ih l
end NLARootMixedQR
end
