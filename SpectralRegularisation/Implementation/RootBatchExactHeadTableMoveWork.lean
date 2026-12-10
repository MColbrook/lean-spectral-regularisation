module

public import SpectralRegularisation.Implementation.RootBatchExactHeadOperandRouteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAGeneralRectangularProductWords NLARootBatch.Gather NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
structure StoredMat {n m:ℕ} (X:Matrix (Fin n) (Fin m) ℂ) (ptr:ℕ) (a:MachineState):Prop where
  data:rawMatrix a.memory (a.indices ptr) n m=X
  span:a.indices ptr+2*(n*m)≤a.indices 31
structure StoredVec {n:ℕ} (x:Fin n→ℂ) (ptr:ℕ) (a:MachineState):Prop where
  data:vectorWords n a.memory (a.indices ptr)=x
  span:a.indices ptr+2*n≤a.indices 31
theorem StoredMat.move {n m ptr:ℕ} {X:Matrix (Fin n) (Fin m) ℂ} {a b:MachineState} (x:StoredMat X ptr a)
    (port:b.indices ptr=a.indices ptr) (up:a.indices 31≤b.indices 31) (memory:∀ i,i<a.indices 31 → b.memory i=a.memory i):StoredMat X ptr b:=by
  constructor
  · rw [port,←x.data];ext i j;apply read_prefix _ _ _ _ _ memory
    exact (left_end _ n m _ _ i.isLt j.isLt).trans (by simpa [Nat.mul_assoc] using x.span)
  · rw [port];exact x.span.trans up
theorem StoredVec.move {n ptr:ℕ} {X:Fin n→ℂ} {a b:MachineState} (x:StoredVec X ptr a)
    (port:b.indices ptr=a.indices ptr) (up:a.indices 31≤b.indices 31) (memory:∀ i,i<a.indices 31 → b.memory i=a.memory i):StoredVec X ptr b:=by
  constructor
  · rw [port,←x.data];funext i;apply read_prefix _ _ _ _ _ memory
    have span:=x.span;have lt:=i.isLt;omega
  · rw [port];exact x.span.trans up
open NLAResolventTrueVectors NLARootGeneralCandidate
theorem adjugates_move {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {a b:MachineState}
    (raw:AbsoluteAdjugateSources D z pick a) (ports:∀ k,k∈[181210,181211,113711,113712] → b.indices k=a.indices k)
    (up:a.indices 31≤b.indices 31) (memory:∀ i,i<a.indices 31 → b.memory i=a.memory i):AbsoluteAdjugateSources D z pick b:=by
  have R:StoredMat (actualRightC D z pick) 113711 a:=⟨by funext k i;exact raw.R k i,raw.rawR⟩
  have L:StoredMat (fun (i:Fin n) (k:Fin l)=>(NLAResolventVectorAlgebra.leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k) 113712 a:=
    ⟨by funext i k;exact raw.L i k,raw.rawL⟩
  have r0:=R.move (ports 113711 (by decide)) up memory
  have l0:=L.move (ports 113712 (by decide)) up memory
  exact ⟨(ports _ (by decide)).trans raw.rightWidth,(ports _ (by decide)).trans raw.leftWidth,r0.span,l0.span,
    fun k i=>congrFun (congrFun r0.data k) i,fun i k=>congrFun (congrFun l0.data i) k⟩
end NLARootBatch.ExactHead
end
