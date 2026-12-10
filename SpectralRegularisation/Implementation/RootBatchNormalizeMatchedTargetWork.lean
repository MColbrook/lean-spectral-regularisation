module

public import SpectralRegularisation.Implementation.RootBatchTrueTargetNormParametersWork
public import SpectralRegularisation.Implementation.RootBatchOrientSelectedTargetWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def normalizeMatchedTarget (side:Bool):=sequenceProgram (orientTarget side) (scaleAndDivide side)
theorem normalize_matched_target {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (near:‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (h:ℕ) (cap:D.H≤(2:ℝ)^h) (side:Bool) (a:MachineState) (pc:a.pc=0)
    (exp:a.indices 140=h*(8*n)+2) (arena:compactRowBase a side+2*a.indices 143000≤a.indices 125)
    (room:a.indices 125≤a.indices 31) (cell:a.indices 132699<compactRowBase a side):
    let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
    let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    19*V^2/20≤a.memory (a.indices 132699) → a.memory (a.indices 132699)≤21*V^2/20 →
    ∃ t f P,execute (normalizeMatchedTarget side) t a=some f ∧ Halted (normalizeMatchedTarget side) f ∧
      t≤56*(Nat.clog 2 (h*(8*n)+8)+1)+67*a.indices 143000+104 ∧
      f.registers 132605=P ∧ isBinaryScale P ∧ 0<P ∧ V/P≤2 ∧ P≤4*N ∧
      (∀ j<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (compactRowBase a side) j=orientedCompact side (compactValue a side j)/(P:ℂ)) ∧
      ∀ x,x<a.indices 125 → (x<compactRowBase a side ∨ compactRowBase a side+2*a.indices 143000≤x) → f.memory x=a.memory x:=by
  intro N V lower upper
  obtain ⟨np,close,span⟩:=matched_selected_norm_parameters D z pick i near h cap side (a.memory (a.indices 132699)) lower upper
  obtain ⟨u,b,go,hb,ct,words,keep,top,ord,width,src,floor,B,ptr⟩:=orient_target_row side a pc (arena.trans room)
  let c:={b with pc:=0}
  have base:compactRowBase c side=compactRowBase a side:=by
    unfold compactRowBase;change b.indices _+2*(b.indices _*b.indices _)=_;rw [src,ord,width]
  have stored:c.memory (c.indices 132699)=a.memory (a.indices 132699):=by
    change b.memory (b.indices 132699)=_; rw [ptr];exact keep _ (by omega) (Or.inl cell)
  have estimate:19*V^2/20≤c.memory (c.indices 132699) ∧ c.memory (c.indices 132699)≤21*V^2/20:=by rw [stored];exact ⟨lower,upper⟩
  have live:compactRowBase c side+2*c.indices 143000≤c.indices 125:=by
    rw [base]; change _+2*b.indices 143000≤b.indices 125; rwa [width,floor]
  obtain ⟨v,f,P,ex,hh,vc,read,dy,pp,vn,pn,out,old⟩:=
    divide_and_normalize_selected side c rfl _ (B.trans exp) N V np close estimate (by rw [stored];exact span) live
  change v≤56*(Nat.clog 2 (_+6)+1)+18*b.indices 143000+56 at vc;rw [width,show h*(8*n)+2+6=h*(8*n)+8 by omega] at vc
  refine ⟨_,_,P,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hh,by omega,read,dy,pp,vn,pn,?_,?_⟩
  · intro j hj;have hj':j<c.indices 143000:=by change j<b.indices 143000;rwa [width]
    have here:=out j hj'; rw [base] at here
    have val:=words j hj;unfold compactValue at val
    have bp:compactRowBase b side=compactRowBase a side:=base
    rw [bp] at val
    exact here.trans (congrArg (fun x:ℂ=>x/(P:ℂ)) val)
  · intro x hx away
    have hz:x<c.indices 125:=by change x<b.indices 125;rwa [floor]
    have outside:x<compactRowBase c side ∨ compactRowBase c side+2*c.indices 143000≤x:=by rw [base];change _ ∨ _+2*b.indices 143000≤_;rwa [width]
    exact (old x hz outside).trans (keep x (hx.trans_le room) away)
end NLARootBatch.Packed
end
