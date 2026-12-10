module

public import SpectralRegularisation.Implementation.RootBatchMomentCountCoefficientFrameWork

@[expose] public section

/-! Extends moment_count_frame by retaining the two original measured norm tables after ratio normalization; the implementation and the cofactor evaluator are reused. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentExecutionData
open scoped Matrix.Norms.L2Operator

/-- Two contracted norm tables feed the physical normalization, four nearest
sweeps and final strict count in a single execution. -/
theorem moment_count_retains_raw_norms {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (near : ∀ i, ‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (inj : Function.Injective z)
    (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n) (radius : 0 < a.registers 106180)
    (m : ℕ) (width : a.indices 1=m)
    (rc : a.indices 15+2*(n*m)≤a.indices 31) (rg : a.indices 16+2*(n*(m*m))≤a.indices 31)
    (lc : a.indices 140015+2*(n*m)≤a.indices 31) (lg : a.indices 140016+2*(n*(m*m))≤a.indices 31)
    (nodes : a.indices 113707+2*n≤a.indices 31) (span : a.indices 140017+2*n≤a.indices 31)
    (words : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i)
    (pairs : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (right : ∀ i : Fin n, squaredNormEstimate (rowForm m (a.indices 15) (a.indices 16) i.val a.memory).re ‖sourceRight D (z i) (pick.rc i)‖)
    (left : ∀ i : Fin n, squaredNormEstimate (rowForm m (a.indices 140015) (a.indices 140016) i.val a.memory).re ‖sourceLeft D (z i) (pick.lr i)‖) :
    let U := fun i : Fin n=>(rowForm m (a.indices 15) (a.indices 16) i.val a.memory).re
    let V := fun i : Fin n=>(rowForm m (a.indices 140015) (a.indices 140016) i.val a.memory).re
    let M := (2:ℝ)^20*(n:ℝ)/a.registers 106180
    ∃ (t u v : ℕ) (c b f : MachineState),execute pairedMomentInputs t a=some c ∧
      execute Normalize.normalizeProgram u {c with pc:=0}=some b ∧
      execute momentCountProgram (t+1+(u+1+v)) a=some f ∧ Halted momentCountProgram f ∧
      t+1+(u+1+v)≤2000*(n+1)*(m+1)^2+15*n+5017*(n+1)*(Nat.clog 2 (n+1)+1)+30 ∧
      f.indices 31=a.indices 31+136*n+8*m+4 ∧
      f.indices 114013=(markedLabels (estimatedRatio D z pick U V b) M).length ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ f.indices 114011+2*n=f.indices 31 ∧
      f.indices 107700=a.indices 107700 ∧ f.registers 114001=4*M ∧
      (∀ i : Fin n,f.memory (a.indices 31+2*i.val)=U i ∧ f.memory (a.indices 31+2*n+4*m+2+2*i.val)=V i) ∧
      ∀ i : Fin n, let x:=estimatedRatio D z pick U V b i
        NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=((x^2:ℝ):ℂ) ∧ trueRatio D i/4≤x ∧ x≤4*trueRatio D i := by
  intro U V M
  obtain ⟨t,c,ex,hx,ct,cn,alpha,beta,pair,node,front,vals,mem,keptCap,rad⟩:=paired_moment_inputs a pc n m dim width rc rg lc lg
  let d:={c with pc:=0}
  have nodeWords (i : Fin n) : NLAPolynomialDegree.readComplex d.memory (d.indices 113707) i.val=z i:=by
    change NLAPolynomialDegree.readComplex c.memory (c.indices 113707) i.val=z i
    rw [node]
    exact (NLALocalIterationMixedMomentGeometry.complex_prefix a.memory c.memory (a.indices 31) _ _
      (fun x hx=>mem x (Or.inl hx)) (by have:=i.isLt; omega)).trans (words i)
  have pairWords (i : Fin n) : NLAPolynomialDegree.readComplex d.memory (d.indices 17) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i):=by
    change NLAPolynomialDegree.readComplex c.memory (c.indices 17) i.val=_
    rw [pair]
    exact (NLALocalIterationMixedMomentGeometry.complex_prefix a.memory c.memory (a.indices 31) _ _
      (fun x hx=>mem x (Or.inl hx)) (by have:=i.isLt; omega)).trans (pairs i)
  obtain ⟨u,v,b,last,normalize,_,eu,hu,cu,cv,fr,count,frame,ends,kept,threshold,vs⟩:=fast_count_estimate_frame D z pick near inj d rfl cn
    (by change 0<c.registers 106180;rw [rad];exact radius)
    (by change c.indices 113707+2*n≤c.indices 31;omega)
    (by change c.indices 15+2*n≤c.indices 31;omega)
    (by change c.indices 16+2*n≤c.indices 31;omega)
    (by change c.indices 17+2*n≤c.indices 31;omega) nodeWords pairWords U V
    (fun i=>(vals i i.isLt).1) (fun i=>(vals i i.isLt).2) right left
  change last.indices 31=c.indices 31+132*n at fr
  change last.indices 114013=(markedLabels (estimatedRatio D z pick U V b) ((2:ℝ)^20*(n:ℝ)/c.registers 106180)).length at count
  rw [rad] at count
  refine ⟨t,u,v,c,b,_,ex,normalize,execute_sequence _ _ _ _ _ _ _ ex hx eu,halted_sequence _ _ _ hu,by omega,
    (by omega : last.indices 31=a.indices 31+136*n+8*m+4),count,?_,ends,kept.trans keptCap,?_,?_,vs⟩
  · intro x hx
    have h : x<d.indices 31:=by change x<c.indices 31;omega
    exact (frame x h).trans (mem x (Or.inl hx))
  · change last.registers 114001=4*((2:ℝ)^20*(n:ℝ)/a.registers 106180)
    change last.registers 114001=4*((2:ℝ)^20*(n:ℝ)/c.registers 106180) at threshold
    rwa [rad] at threshold
  · intro i
    obtain ⟨ur,vl⟩:=vals i i.isLt
    rw [alpha] at ur;rw [beta] at vl
    constructor
    · exact (frame _ (by change a.indices 31+2*i.val<c.indices 31;rw [front];have:=i.isLt;omega)).trans ur
    · exact (frame _ (by change a.indices 31+2*n+4*m+2+2*i.val<c.indices 31;rw [front];have:=i.isLt;omega)).trans vl

end NLARootBatch
end


