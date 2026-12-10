module

public import SpectralRegularisation.Implementation.RootBatchNormalizeMatchedTargetWork
public import SpectralRegularisation.Implementation.RootBatchGatherTargetNumericalPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def gatherNormalizedTarget (side:Bool):=sequenceProgram (gatherSelectedCofactor side) (normalizeMatchedTarget side)
theorem gather_and_normalize_target {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (near:‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (h:ℕ) (H:D.H≤(2:ℝ)^h) (side:Bool) (w:ℕ)
    (a:MachineState) (pc:a.pc=0) (label:a.indices 184200=i.val) (width:a.indices 143000=w) (dim:a.indices 177003=n)
    (exp:a.indices 140=h*(8*n)+2) (sep:cofactorGatherOrigin a side+w*(2*cofactorGatherStride a side)≤cofactorGatherDest a side)
    (span:cofactorGatherDest a side+2*w≤a.indices 125) (live:a.indices 125≤a.indices 31) (cell:a.indices 132699<cofactorGatherDest a side):
    let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
    let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    19*V^2/20≤a.memory (a.indices 132699) → a.memory (a.indices 132699)≤21*V^2/20 →
    ∃ t f P,execute (gatherNormalizedTarget side) t a=some f ∧ Halted (gatherNormalizedTarget side) f ∧
      t≤56*(Nat.clog 2 (h*(8*n)+8)+1)+95*w+149 ∧ f.registers 132605=P ∧ isBinaryScale P ∧
      0<P ∧ V/P≤2 ∧ P≤4*N ∧
      (∀ k<w,NLAPolynomialDegree.readComplex f.memory (cofactorGatherDest a side) k=
        orientedCompact side (NLAPolynomialDegree.readComplex a.memory (a.indices (cofactorMatrixPort side)) (cofactorGatherCoordinate side n w i.val k))/(P:ℂ)) ∧
      ∀ x,x<a.indices 125 → (x<cofactorGatherDest a side ∨ cofactorGatherDest a side+2*w≤x) → f.memory x=a.memory x:=by
  intro N V lo hi
  obtain ⟨u,b,go,hb,ct,words,keep,ix,reg⟩:=copy_actual_selected_cofactor a pc side n w width dim (Nat.zero_lt_of_lt i.isLt) sep
  obtain ⟨floor,B,ptr,top,w0,ord,panel⟩:=target_gather_header go
  let c:={b with pc:=0}
  have base:compactRowBase c side=cofactorGatherDest a side:=by
    unfold compactRowBase cofactorGatherDest; change b.indices _+2*(b.indices _*b.indices _)=_; rw [panel,ord,w0]
  have num:c.indices 143000=w:=w0.trans width
  have clive:c.indices 125≤c.indices 31:=by change b.indices 125≤b.indices 31; rwa [floor,top]
  have vspan:compactRowBase c side+2*c.indices 143000≤c.indices 125:=by rw [base,num];change _≤b.indices 125; rwa [floor]
  have before:c.indices 132699<compactRowBase c side:=by rw [base];exact ptr.trans_lt cell
  have stored:c.memory (c.indices 132699)=a.memory (a.indices 132699):=by
    change b.memory (b.indices 132699)=_; rw [ptr]; exact keep _ (Or.inl cell)
  obtain ⟨v,f,P,ex,hh,vc,read,dy,pp,vn,pn,vals,rm⟩:=
    normalize_matched_target D z pick i near h H side c rfl (B.trans exp) vspan clive before (by rw [stored];exact lo) (by rw [stored];exact hi)
  rw [num] at vc
  refine ⟨_,_,P,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hh,by omega,read,dy,pp,vn,pn,?_,?_⟩
  · intro k len;have line:=vals k (num.symm ▸ len)
    unfold compactValue at line;rw [base] at line
    have value:NLAPolynomialDegree.readComplex c.memory (cofactorGatherDest a side) k=_:=words k len
    rw [label] at value; rw [value] at line;exact line
  · intro x hx out;have hz:x<c.indices 125:=by change x<b.indices 125;rwa [floor]
    exact (rm x hz (by rw [base,num];exact out)).trans (keep x out)
end NLARootBatch.Packed
end
