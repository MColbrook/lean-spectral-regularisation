module

public import SpectralRegularisation.Implementation.RootBatchFastExactHeadWork
public import SpectralRegularisation.Implementation.RootBatchPairTargetAddressWork
public import SpectralRegularisation.Implementation.RectangularCropRootWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAFFTClientCauchyDenseCanonicalData NLARectangularCropRoot NLARectangularCropRows NLARectangularCropLoop
def trianglePort (left:Bool):ℕ:=if left then 178111 else 178241
def headCropArgs (left:Bool):List Assignment:=[.literal 3 0,.add 1400 180000 3,.add 1401 185150 3,.add 1402 180000 3,
  .add 1403 (trianglePort left) 3,.add 1404 31 3,.add 187416 31 3,.literal 4 2,.mul 5 1400 1401,.mul 5 5 4,.add 31 187416 5]
def gatherHeadTriangle (left:Bool):=sequenceProgram (program (headCropArgs left)) cropProgram
theorem gather_head_triangle (left:Bool) (n d:ℕ) (size:d≤n) (R:CMatrix n) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=n) (rows:a.indices 185150=d) (live:a.indices (trianglePort left)+2*(n*n)≤a.indices 31)
    (bank:∀ i j:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices (trianglePort left)) (j.val*n+i.val)=R i j):
    ∃ t f,execute (gatherHeadTriangle left) t a=some f ∧ Halted (gatherHeadTriangle left) f ∧ t≤n*(12*d+13)+21 ∧
      f.indices 187416=a.indices 31 ∧ f.indices 31=a.indices 31+2*(n*d) ∧
      rawMatrix f.memory (f.indices 187416) n d=(headRows R d size).transpose ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,1420≤k → k≠187416 → f.indices k=a.indices k) ∧
      ∀ k,9≤k → f.registers k=a.registers k:=by
  let b:=run (headCropArgs left) a
  let c:={b with pc:=0}
  obtain ⟨pre,hp,_⟩:=program_correct (headCropArgs left) a pc
  have args:c.indices 1400=n ∧ c.indices 1401=d ∧ c.indices 1402=n ∧ c.indices 1403=a.indices (trianglePort left) ∧
      c.indices 1404=a.indices 31 ∧ c.indices 187416=a.indices 31 ∧ c.indices 31=a.indices 31+2*(n*d):=by
    cases left <;> simp [c,b,headCropArgs,trianglePort,run,applyAssignment,value,destination,dim,rows,Nat.mul_comm]
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  obtain ⟨v,g,go,hg,_,tariff,words,frame,_,ix,rr⟩:=cropProgram_correct n n d _ _ c rfl args.1 args.2.1 args.2.2.1 args.2.2.2.1
    args.2.2.2.2.1 size (Or.inl (by simpa only [Nat.mul_assoc] using live))
  have out:g.indices 187416=a.indices 31:=(ix _ (by decide)).trans args.2.2.2.2.2.1
  have front:g.indices 31=c.indices 31:=by
    apply execute_keeps_index _ _ _ _ _ _ go;unfold programKeepsIndex;decide +kernel
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp go,halted_sequence _ _ _ hg,?_,out,front.trans args.2.2.2.2.2.2,?_,?_,?_,?_⟩
  · have len:(headCropArgs left).length=11:=rfl;omega
  · change rawMatrix g.memory (g.indices 187416) n d=_;rw [out]
    have rect:=cropProgram_rectangular_values n n d (a.indices (trianglePort left)) (a.indices 31) c.memory g.memory words
    ext j i
    have cell:=congrFun (congrFun rect j) i
    rw [cm] at cell
    change NLAPolynomialDegree.readComplex g.memory (a.indices 31) (j.val*d+i.val)=R ⟨i.val,i.isLt.trans_le size⟩ j
    rw [←bank ⟨i.val,i.isLt.trans_le size⟩ j]
    simpa [readRect,NLAPolynomialDegree.readComplex,Nat.mul_comm] using cell
  · intro x hx;exact (frame x (Or.inl hx)).trans (congrFun cm x)
  · intro k hi ne
    apply (ix k hi).trans
    change (run (headCropArgs left) a).indices k=a.indices k
    apply run_index_outside
    cases left <;> simp [headCropArgs,destination] <;> omega
  · intro k hi;exact (rr k hi).trans (congrFun cr k)
end NLARootBatch.ExactHead
end
