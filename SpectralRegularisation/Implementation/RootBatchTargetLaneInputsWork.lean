module

public import SpectralRegularisation.Implementation.RootBatchTargetLaneLayoutWork
public import SpectralRegularisation.Implementation.RootBatchEstimatedTaxicabScoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLAResolventVectorAlgebra NLAResolventTrueVectors NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
structure TargetLaneInputs {n r s m:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (ids:Fin m→Fin n)
    (side:Bool) (h B:ℕ) (a:MachineState):Prop where
  dimension:a.indices 177003=n
  rightWidth:a.indices 177016=r
  leftWidth:a.indices 177017=s
  exponent:a.indices 140=h*(8*n)+2
  rawR:a.indices 113711+2*(r*n)≤B
  rawL:a.indices 113712+2*(n*s)≤B
  R:∀ k i,rawMatrix a.memory (a.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i)
  L:∀ i k,rawMatrix a.memory (a.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k
  normLive:a.indices (normBasePort side)+2*n≤B
  measured:∀ i:Fin n,let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    squaredNormEstimate (a.memory (a.indices (normBasePort side)+2*i.val)) V
  labelsLive:a.indices 184205+2*m≤B
  labels:∀ j:Fin m,a.memory (a.indices 184205+2*j.val)=((ids j).val:ℝ)
  layout:TargetLaneLayout n m (if side then s else r) B side a
theorem matrix_entry_frame {old new:ℕ→ℝ} {base rows cols B:ℕ} (live:base+2*(rows*cols)≤B)
    (frame:∀ x,x<B → new x=old x) (j:Fin rows) (k:Fin cols):rawMatrix new base rows cols j k=rawMatrix old base rows cols j k:=by
  have q:=Nat.mul_le_mul_right cols (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at q
  apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ frame
  have kl:=k.isLt;omega
theorem TargetLaneInputs.transport {n r s m h B:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n}
    {side:Bool} {a b:MachineState} (data:TargetLaneInputs D z pick ids side h B a)
    (ix:∀ k,k∈targetProtectedPorts → k≠143010 → k≠184200 → b.indices k=a.indices k)
    (mem:∀ x,x<B → b.memory x=a.memory x):TargetLaneInputs D z pick ids side h B b:=by
  have index (k:ℕ) (hk:k∈targetProtectedPorts) (n0:k≠143010) (n1:k≠184200):b.indices k=a.indices k:=ix k hk n0 n1
  have rp:=index 113711 (by decide) (by decide) (by decide)
  have lp:=index 113712 (by decide) (by decide) (by decide)
  have np:=index (normBasePort side) (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
  have lab:=index 184205 (by decide) (by decide) (by decide)
  have row:=index (sourcePort side 177018) (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
  have scale:=index (savedScalePort side) (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
  have top:=index 125 (by decide) (by decide) (by decide)
  have front:=index 31 (by decide) (by decide) (by decide)
  refine ⟨(index _ (by decide) (by decide) (by decide)).trans data.dimension,
    (index _ (by decide) (by decide) (by decide)).trans data.rightWidth,(index _ (by decide) (by decide) (by decide)).trans data.leftWidth,
    (index _ (by decide) (by decide) (by decide)).trans data.exponent,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rp];exact data.rawR
  · rw [lp];exact data.rawL
  · intro k i;rw [rp];exact (matrix_entry_frame data.rawR mem k i).trans (data.R k i)
  · intro i k;rw [lp];exact (matrix_entry_frame data.rawL mem i k).trans (data.L i k)
  · rw [np];exact data.normLive
  · intro i;rw [np,mem _ (by have il:=i.isLt;have l:=data.normLive;omega)];exact data.measured i
  · rw [lab];exact data.labelsLive
  · intro j;rw [lab,mem _ (by have jl:=j.isLt;have l:=data.labelsLive;omega)];exact data.labels j
  · refine ⟨?_,?_,?_,?_⟩
    · rw [row];exact data.layout.guard
    · rw [row,scale];exact data.layout.afterRows
    · rw [scale,top];exact data.layout.afterScales
    · rw [top,front];exact data.layout.live
end NLARootBatch.Packed
end
