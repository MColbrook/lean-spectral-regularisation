module

public import SpectralRegularisation.Implementation.RootAssemblyMomentBothIntegerGramsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIntegerBankFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
theorem both_integer_gram_locations (s:MachineState)(pc:s.pc=0)(n d p:ℕ)(R:Bool→ℕ→ℕ→ℂ)
    (dim:s.indices 180000=n) (cut:s.indices 185150=d) (req:s.indices 186203=p) (n1:1≤n)
    (banks:∀ side,MeasuredTailGram n d p (R side) (s.indices (gramResultPort side)) s)
    (norm:∀ side,∀ i j:Fin (n-d),‖((tailMatrix d n (R side))ᴴ*tailMatrix d n (R side)) i j‖≤16):
    let b:=momentPackingBits n p
    ∃t f,execute quantizeBothGrams t s=some f ∧ Halted quantizeBothGrams f ∧ t≤ integerBankClock n d p ∧
      (∀ side,IntegerGramBank n d p (R side) (f.indices (mantissaPort side)) f) ∧
      f.indices 187462=n-d ∧ f.indices 187463=b ∧ f.registers 187464=groupMesh b ∧
      f.registers 187465=(groupMantissa b:ℝ) ∧ f.registers 187466=((2^(26*b):ℕ):ℝ) ∧
      f.indices 31=s.indices 31+4*((n-d)*(n-d)) ∧ (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      f.indices 185150=d ∧ f.indices 180000=n ∧ (∀ side,f.indices (gramResultPort side)=s.indices (gramResultPort side)) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧ f.indices (mantissaPort false)=s.indices 31 ∧ f.indices (mantissaPort true)=s.indices 31+2*((n-d)*(n-d)):=by
  intro b
  obtain ⟨u,a,first,ha,prep,q,nb,bits,mesh,shift,radix,sm,sh,sr,top,mem,ix,rr⟩:=
    gram_mantissa_parameters s pc n d p dim cut req
  let a0:MachineState:={a with pc:=0}
  have keep0(side:Bool):a.indices (gramResultPort side)=s.indices (gramResultPort side):=ix _ (by cases side <;>decide) (by cases side <;>decide)
  have src0(side:Bool):MeasuredTailGram n d p (R side) (a0.indices (gramResultPort side)) a0:=by
    change MeasuredTailGram n d p (R side) (a.indices (gramResultPort side)) a0;rw [keep0]
    exact (banks side).copy top.ge (fun x _=>congrFun mem x)
  have Nd:a0.indices 180000=n:=(ix _ (by decide) (by decide)).trans dim
  have Dd:a0.indices 185150=d:=(ix _ (by decide) (by decide)).trans cut
  obtain ⟨v,h,right,hh,pc1,pr,tr,bankR,oldR,ixR,reR,br,mr,srR,rrR⟩:=measured_integer_bank false a0 rfl n d p (R false)
    Nd Dd n1 (src0 false) (norm false) bits mesh shift radix
  let h0:MachineState:={h with pc:=0}
  have leftPtr:h0.indices (gramResultPort true)=a0.indices (gramResultPort true):=ixR _ (by decide) (by decide) (by decide)
  have grow:a0.indices 31≤h0.indices 31:=by change a0.indices 31≤h.indices 31;rw [tr];omega
  have srcL:MeasuredTailGram n d p (R true) (h0.indices (gramResultPort true)) h0:=by
    rw [leftPtr];exact (src0 true).copy grow oldR
  obtain ⟨w,g,left,hg,pc2,pl,tl,bankL,oldL,ixL,reL,_,_,_,_⟩:=measured_integer_bank true h0 rfl n d p (R true)
    ((ixR _ (by decide) (by decide) (by decide)).trans Nd) ((ixR _ (by decide) (by decide) (by decide)).trans Dd) n1
    srcL (norm true) (br.trans bits) (mr.trans mesh) (srR.trans shift) (rrR.trans radix)
  have grows:h.indices 31≤g.indices 31:=by change g.indices 31=h.indices 31+_ at tl;omega
  let out:=relocateState setupMantissas.length (relocateState (quantizeGramSide false).length g)
  have fk(i:ℕ)(hi:178216≤ i)(no:i∉[187460,187461,187467,187468,187469]):out.indices i=a.indices i:=by
    simp at no;apply (ixL _ (by omega) (by simp [mantissaPort];omega) (by simp;omega)).trans
    exact ixR _ (by omega) (by simp [mantissaPort];omega) (by simp;omega)
  have fr(i:ℕ)(hi:178216≤ i)(ne:i≠187469):out.registers i=a.registers i:=(reL i (by omega) ne).trans (reR i (by omega) ne)
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ first ha (execute_sequence _ _ _ _ _ _ _ right hh left),
    halted_sequence _ _ _ (halted_sequence _ _ _ hg),?_,?_,(fk _ (by decide) (by decide)).trans q,
    (fk _ (by decide) (by decide)).trans nb,(fr _ (by decide) (by decide)).trans sm,
    (fr _ (by decide) (by decide)).trans sh,(fr _ (by decide) (by decide)).trans sr,?_,?_,
    (fk _ (by decide) (by decide)).trans Dd,(fk _ (by decide) (by decide)).trans Nd,?_,?_,?_,?_⟩
  · let z:ℕ:=((n-d)*(n-d))*(7*(26*momentPackingBits n p)+26)
    have pv:v≤2*z+19:=by exact pc1.trans_eq (by dsimp [z];ring)
    have pw:w≤2*z+19:=by exact pc2.trans_eq (by dsimp [z];ring)
    have goal:integerBankClock n d p=3*Nat.clog 2 (2*n)+9*momentPackingBits n p+98+4*z:=by unfold integerBankClock z;ring
    change u+1+(v+1+w)≤_;rw [goal];omega
  · intro side;cases side
    · change IntegerGramBank n d p (R false) (g.indices (mantissaPort false)) out
      rw [ixL _ (by decide) (by decide) (by decide)];exact bankR.copy grows oldL
    · exact bankL.copy le_rfl (fun _ _=>rfl)
  · change g.indices 31=s.indices 31+_;change g.indices 31=h.indices 31+_ at tl
    change h.indices 31=a.indices 31+_ at tr;rw [tl,tr,top];ring
  · intro x hx;have ha':x<a0.indices 31:=top ▸ hx
    exact (oldL x (ha'.trans_le grow)).trans ((oldR x ha').trans (congrFun mem x))
  · intro side;exact (fk _ (by cases side <;>decide) (by cases side <;>decide)).trans (keep0 side)
  · intro i low high
    exact ⟨(fk i (by omega) (by simp;omega)).trans (ix i (by omega) (by simp;omega)),
      (fr i (by omega) (by omega)).trans (rr i (by omega) (by simp;omega))⟩
  · exact (ixL _ (by decide) (by decide) (by decide)).trans (pr.trans top)
  · change g.indices (mantissaPort true)=_;rw [pl];change h.indices 31=_;rw [tr];change a.indices 31+_= _;rw [top]
end NLARootBatch.MomentConstruction
end
