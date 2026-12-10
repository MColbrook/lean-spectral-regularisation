module

public import SpectralRegularisation.Implementation.RootBatchQRSignObservedBasisBoundsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPhysicalTermDirectionsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignObservedTermSizesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignQueryIndicesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
namespace NLARootBatch.Packed
open Matrix WithLp DeterministicSpectralRegularisation NLARootBatch.Gather NLARootLocalStagePotential
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector
  NLARootBatch.PrecisionGroups NLARootBatch.Log
open scoped Matrix.Norms.L2Operator
theorem observed_query_direction_errors {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2)
    (s sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    (∀ j:Fin p.n,s.memory (s.indices 130805+j.val)=sig.memory (nom false+j.val)) →
    (∀ j:Fin p.n,s.memory (s.indices 130806+j.val)=sig.memory (nom true+j.val)) →
    (∀ side part:Bool,∀ i:Fin p.n,s.memory (signPairAt (s.indices (if side then 130804 else 130803)) i+(if part then 1 else 0))=
      signReferenceSum sig nom side part X W level i) →
    ‖nominalLeft (inputTerm p.n s)-termLeft X (inputTerm p.n s)‖≤signEps p.n p.L ∧
    ‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤signEps p.n p.L:=by
  intro X W level nu nv words
  let bits:=fun i:Fin p.n=>(2:ℕ)^(level i)
  have floor (i:Fin p.n) : 42+10*p.L≤7*bits i:=by
    have low:=(precision_bit_window p.L (weight ready i)).1
    change 128+32*p.L+weight ready i≤bits i at low;omega
  have dim : p.n≤2^p.L:=by exact_mod_cast (level_floors p).1
  have cols (i:Fin p.n) : ‖basisColumn X i‖≤2:=((actual_dual_scales obs i).2.1).trans (by norm_num)
  have rows (i:Fin p.n) : ‖basisDualRow W i‖≤(2:ℝ)^(bits i):=by
    obtain ⟨k,hk⟩:=(sortedPermutation level).surjective i
    have d:=((sorted_dual_bounds obs flag).2 k).1
    change rowLength W (sortedPermutation level k) ≤ ((2^(bits (sortedPermutation level k)):ℕ):ℝ) at d
    have same : ‖basisDualRow W i‖=rowLength W i:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [basisDualRow,rowLength,EuclideanSpace.norm_sq_eq]
    rw [same,←hk];simpa using d
  have inv : X*W=1:=by exact mul_eq_one_comm.mp obs.left_inverse
  apply actual_signed_term_directions s sig raw nom sg bits floor dim X W inv cols rows nu nv
  · intro i part;cases part <;> exact words false _ i
  · intro i part;cases part <;> exact words true _ i
end NLARootBatch.Packed
end
