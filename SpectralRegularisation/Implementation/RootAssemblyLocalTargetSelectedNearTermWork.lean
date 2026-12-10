module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetNearCoefficientWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSearchNearWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLARootBatch.MomentConstruction
def selectedNearTerm(side:Bool):=IndexTest.code 193221 190565 (nearCoefficient side) [.halt]
def nearValue (side:Bool)(a:MachineState)(n r tgt i:ℕ):ℂ:=
  (∑ j∈Finset.range r,NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+1)) (i*r+j)*
      NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+4)) (j*n+tgt))/(targetNode side a-localPole side a)
theorem write_selected_near {k T:ℕ}(x:Fin k→ℂ)(z:ℂ)(side:Bool)(n r tgt:ℕ)(a:MachineState)(pc:a.pc=0)
    (choice:NearChoice x z T a)(zero:a.indices 193221=0)(dim:a.indices 180000=n)(rank:a.indices (lowSlotBase side)=r)
    (tgtAt:a.indices 190453=tgt)(zr:NLAPolynomialDegree.readComplex a.memory (a.indices 193185) 0=0)
    (nodeRoom:a.indices 113707+2*a.indices 190453+2≤a.indices 31)
    (poleRoom:a.indices (lowSlotBase side+3)+2*k≤a.indices 31)
    (apart:a.indices 190565=1 → targetNode side a≠localPole side a):
    ∃ t f,execute (selectedNearTerm side) t a=some f ∧ Halted (selectedNearTerm side) f ∧ t≤18*r+70 ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2 ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0 =
        (if a.indices 190565=1 then nearValue side a n r tgt (a.indices 190566) else 0) ∧
      (∀ i,firstFar z (x i) T=none → a.indices 190566=i.val ∧
        NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=nearValue side a n r tgt i.val) ∧
      (∀ j,j<a.indices 31 → j≠a.indices 193185 → j≠a.indices 193185+1 → f.memory j=a.memory j) ∧
      (∀ j,32≤j → j<193180 ∨ 193194<j → f.indices j=a.indices j) ∧
      ∀ j,8≤j → j∉[190401,190402,190403,190404,190410,190411,190412,190413,190415,190416,190417,190418,190419,190420,193199] → f.registers j=a.registers j:=by
  let c:MachineState:={a with pc:=0}
  rcases choice.1 with off|on
  · have halt:Halted ([.halt]:Program) c:=rfl
    have ex:execute ([.halt]:Program) 0 c=some c:=rfl
    obtain ⟨run,hf⟩:=IndexTest.take_false 193221 190565 (nearCoefficient side) [.halt] a c 0 pc (by omega) ex halt
    refine ⟨_,_,run,hf,by omega,le_rfl,by change a.indices 31≤_;omega,?_,?_,fun _ _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
    · change NLAPolynomialDegree.readComplex a.memory _ 0=_
      simp only [off,Nat.zero_ne_one,ite_false];exact zr
    · intro i unresolved
      have one: a.indices 190565=1:=(choice.2.1 i).mp unresolved |>.1
      omega
  · obtain ⟨i,hit⟩:=choice.2.2 on
    have bound:a.indices 190566<k:=by rw [hit];exact i.isLt
    obtain ⟨f,ex,hf,top,word,frame,ix,re⟩:=write_near_coefficient side c rfl n r (a.indices 190566) tgt dim rank rfl tgtAt
      nodeRoom (by change a.indices (lowSlotBase side+3)+2*a.indices 190566+2≤a.indices 31;omega) (apart on)
    obtain ⟨run,halt⟩:=IndexTest.take_true 193221 190565 (nearCoefficient side) [.halt] a f _ pc (by omega) ex hf
    have val:NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=nearValue side a n r tgt (a.indices 190566):=word
    refine ⟨_,_,run,halt,by omega,by change _≤f.indices 31;change f.indices 31=a.indices 31+2 at top;omega,
      by change f.indices 31≤_;exact top.le,?_,?_,frame,ix,re⟩
    · change NLAPolynomialDegree.readComplex f.memory _ 0=_
      simpa only [on,ite_true] using val
    · intro j unresolved
      have ord:=((choice.2.1 j).mp unresolved).2
      exact ⟨ord,ord ▸ val⟩
end NLARootBatch.LocalTarget
end
