module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetRankZeroHeadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentEmbed NLALocalIterationMixedMomentExecutionData NLARootBatch.Gather
theorem stored_tail_after {a f:MachineState}{n m:ℕ}(side:Bool)(sp:TailSpans side n m a)
    (grow:a.indices 31≤f.indices 31)(keep:∀y,y<a.indices 31 → f.memory y=a.memory y)
    (co:f.indices (187530+planeOffset side)=a.indices (187530+planeOffset side))
    (gr:f.indices (187531+planeOffset side)=a.indices (187531+planeOffset side))
    (head:f.indices (headPort side)=a.indices (headPort side)):
    TailSpans side n m f ∧ ∀t:Fin n,headAndTail side m t.val f=headAndTail side m t.val a:=by
  refine ⟨⟨by rw [co];exact sp.coeff.trans grow,by rw [gr];exact sp.gram.trans grow,by rw [head];exact sp.head.trans grow⟩,?_⟩
  intro t
  have index {w x:ℕ}(xx:x<w):w*t.val+x<n*w:=by
    have h:=Nat.mul_le_mul_left w t.isLt
    rw [Nat.mul_succ,Nat.mul_comm w n] at h
    omega
  have word (B w x:ℕ)(limit:B+2*(n*w)≤a.indices 31)(xx:x<n*w):
      NLAPolynomialDegree.readComplex f.memory B x=NLAPolynomialDegree.readComplex a.memory B x:=
    NLARootBatch.MomentEmbed.read_before keep (by omega)
  have cword (i:Fin m):NLAPolynomialDegree.readComplex f.memory (a.indices (187530+planeOffset side)) (m*t.val+i.val)=
      NLAPolynomialDegree.readComplex a.memory (a.indices (187530+planeOffset side)) (m*t.val+i.val):=word _ m _ sp.coeff (index i.isLt)
  have gword (i j:Fin m):NLAPolynomialDegree.readComplex f.memory (a.indices (187531+planeOffset side)) ((m*m)*t.val+m*i.val+j.val)=
      NLAPolynomialDegree.readComplex a.memory (a.indices (187531+planeOffset side)) ((m*m)*t.val+m*i.val+j.val):=by
    apply word _ (m*m) _ sp.gram
    rw [Nat.add_assoc]
    apply index
    have h:=Nat.mul_le_mul_left m i.isLt
    rw [Nat.mul_succ] at h
    have:=j.isLt
    omega
  have h:=sp.head
  unfold headAndTail
  rw [co,gr,head,keep _ (by have:=t.isLt;omega)]
  congr 2
  unfold rowForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cword,gword,cword]
end NLARootBatch.LocalTarget
end
