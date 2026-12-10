module

public import SpectralRegularisation.Implementation.RootAssemblyQRRecordedColumnsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixNormalizerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

def normalizationBill {n:ℕ} (b:Fin n→ℕ) (k:ℕ):ℕ:=
  ∑ l ∈ Finset.range k,(10*n+552*(if h:l<n then b ⟨l,h⟩ else 0)+298)

/-- The approximate packed products for each current prefix determine the entire
numerical factorization. Every normalization recorded here is the literal scan
and bisection for that column. The displayed tariff charges those normalizations. -/
theorem mixed_qr_full_prefix {n:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n))
    (dual:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (b:Fin n→ℕ)
    (biorth:∀ i l,dual i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖dual i‖≤((2^(b i):ℕ):ℝ)) (budget:∀ i,(2*n)^4≤2^(b i))
    (normalized:∀ i,‖x i‖≤2)
    (products:∀ (k:ℕ) (h:k<n) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
      (t:ℕ),QRColumnHistory x b k A R t → QRPrefix h.le x b A R → Nonempty (PackedPasses ⟨k,h⟩ x b A)):
    ∀ (k:ℕ) (le:k≤n),∃ (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (cost:ℕ),
      QRColumnHistory x b k A R cost ∧ QRPrefix le x b A R ∧ cost≤normalizationBill b k:=by
  intro k
  induction k with
  | zero =>
    intro le
    exact ⟨0,0,0,.nil,empty_qr_prefix x b 0 0,Nat.zero_le _⟩
  | succ k ih =>
    intro next
    obtain ⟨A,R,oldCost,history,cert,price⟩:=ih (Nat.le_of_lt next)
    obtain ⟨data⟩:=products k next A R oldCost history cert
    let j:Fin n:=⟨k,next⟩
    let u:=x j-data.y₁-data.y₂
    obtain ⟨away,cap,publish⟩:=prefix_normalizer next x dual b A R data.a₁ data.a₂ data.y₁ data.y₂
      biorth ordered dual_bound cert (budget j) (normalized j) data.coefficient₁ data.product₁ data.coefficient₂ data.product₂
    obtain ⟨steps,f,run,halt,clock,pos,lower,upperBound,mem,_,_⟩:=
      packed_norm_bracket {data.state with pc:=0} (b j) u rfl data.bits data.count data.real_words data.imag_words away cap
    refine ⟨_,_,_,QRColumnHistory.append history next data steps f run halt clock pos mem,
      publish (f.registers 14) lower upperBound,?_⟩
    unfold normalizationBill at price ⊢
    rw [Finset.sum_range_succ,dif_pos (show k<n from next)]
    exact Nat.add_le_add price clock

theorem mixed_qr_factorization {n:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n))
    (dual:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (b:Fin n→ℕ)
    (biorth:∀ i l,dual i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖dual i‖≤((2^(b i):ℕ):ℝ)) (budget:∀ i,(2*n)^4≤2^(b i))
    (normalized:∀ i,‖x i‖≤2)
    (products:∀ (k:ℕ) (h:k<n) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
      (t:ℕ),QRColumnHistory x b k A R t → QRPrefix h.le x b A R → Nonempty (PackedPasses ⟨k,h⟩ x b A)):
    ∃ (Q R:Matrix (Fin n) (Fin n) ℂ) (cost:ℕ),QRColumnHistory x b n Q R cost ∧ R.IsUpperTriangular ∧
      (∀ i:Fin n,∃ d:ℝ,0<d ∧ R i i=(d:ℂ)) ∧
      (∀ i j:Fin n,i≤j → ‖(Qᴴ*Q-1:Matrix (Fin n) (Fin n) ℂ) i j‖≤(columnAccuracy (b j))^2) ∧
      (∀ i:Fin n,‖rebuiltColumn Q R i-x i‖≤(columnAccuracy (b i))^8) ∧ cost≤normalizationBill b n:=by
  obtain ⟨Q,R,t,history,cert,price⟩:=mixed_qr_full_prefix x dual b biorth ordered dual_bound budget normalized products n le_rfl
  exact ⟨Q,R,t,history,cert.upper,history_positive_diagonal history,cert.gram,cert.reconstruction,price⟩
end NLARootMixedQR
end
