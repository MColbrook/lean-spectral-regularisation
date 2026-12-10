module

public import SpectralRegularisation.Implementation.RootBatchPrepareActualTargetLabelSourceWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def originalMarkedLabelArray:=sequenceProgram targetLabelSource coefficientRowProgram
theorem physical_marked_labels_and_nodes (n:ℕ) (z:Fin n→ℂ) (score:Fin n→ℝ) (T:ℝ)
    (a:MachineState) (pc:a.pc=0) (dim:a.indices 177003=n)
    (nodesLive:a.indices 114001+2*n≤a.indices 31) (scoresLive:a.indices 114011+2*n≤a.indices 31)
    (threshold:a.registers 114001=4*T) (tp:0≤T) (nonneg:∀ i,0≤score i)
    (scores:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=((score i^2:ℝ):ℂ))
    (enough:a.indices 107700≤(markedLabels score T).length)
    (nodes:∀ i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 114001) i.val=z i):
    ∃ (t:ℕ) (f:MachineState) (ids:Fin (a.indices 107700)→Fin n),execute originalMarkedLabelArray t a=some f ∧ Halted originalMarkedLabelArray f ∧
      t≤17*n+57*a.indices 107700+32 ∧ Function.Injective ids ∧ f.indices 130857=a.indices 31+2*n ∧
      f.indices 130858=a.indices 31+2*n+2*a.indices 107700 ∧ f.indices 31=a.indices 31+2*n+4*a.indices 107700 ∧
      (∀ i,4*T<score (ids i) ∧ NLAPolynomialDegree.readComplex f.memory (f.indices 130857) i.val=((ids i).val:ℝ) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 130858) i.val=z (ids i)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨u,b,go,hb,bill,sz,w,src,q,front,allow,scorePtr,th,lab,keep⟩:=prep_original_target_labels a pc n dim
  let c:={b with pc:=0}
  have labLive:c.indices 131604+2*n≤c.indices 31:=by change b.indices _+2*n≤b.indices _;rw [src,front]
  have nLive:c.indices 131605+2*n≤c.indices 31:=by change b.indices _+2*n≤b.indices _;rw [q,front];omega
  have sLive:c.indices 114011+2*n≤c.indices 31:=by change b.indices _+2*n≤b.indices _;rw [scorePtr,front];omega
  have scoreWord (i:Fin n):NLAPolynomialDegree.readComplex c.memory (c.indices 114011) i.val=((score i^2:ℝ):ℂ):=by
    change NLAPolynomialDegree.readComplex b.memory (b.indices 114011) _=_
    rw [scorePtr];apply Eq.trans _ (scores i);apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ keep;omega
  have node (i:Fin n):NLAPolynomialDegree.readComplex c.memory (c.indices 131605) i.val=z i:=by
    change NLAPolynomialDegree.readComplex b.memory (b.indices 131605) _=_
    rw [q];apply Eq.trans _ (nodes i);apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ keep;omega
  obtain ⟨v,f,ids,ex,hh,ct,inj,ip,np,ft,selected,old⟩:=collect_original_labels_with_nodes n z score T c rfl sz w labLive nLive sLive (th.trans threshold) tp nonneg scoreWord
    (allow.symm ▸ enough) (fun i=>lab i.val i.isLt) node
  let out:=fun i:Fin (a.indices 107700)=>ids (Fin.cast allow.symm i)
  have same:Function.Injective out:=fun i j e=>Fin.ext (congrArg (fun x:Fin (b.indices 107700)=>x.val) (inj e))
  have count:c.indices 107700=a.indices 107700:=allow
  rw [count] at ct ft np
  have top:c.indices 31=a.indices 31+2*n:=front
  rw [top] at ft ip np
  refine ⟨_,_,out,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hh,by omega,same,ip,np,ft,fun i=>selected (Fin.cast allow.symm i),?_⟩
  intro x hx;exact (old x (by rw [top];omega)).trans (keep x hx)
end NLARootBatch.Gather
end
