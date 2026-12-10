module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetNearNumeratorWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetNearQuotientWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def nearCoefficient(side:Bool):=sequenceProgram (nearNumerator side) (resolveNearTerm side)
theorem read_below {a b:MachineState}(F p j:ℕ)(room:p+2*j+2≤F)
    (mem:∀ x,x < F → b.memory x=a.memory x):
    NLAPolynomialDegree.readComplex b.memory p j=NLAPolynomialDegree.readComplex a.memory p j:=by
  apply Complex.ext
  · exact mem _ (by omega)
  · exact mem _ (by omega)
theorem write_near_coefficient (side:Bool)(a:MachineState)(pc:a.pc=0)(n r low target:ℕ)
    (dim:a.indices 180000=n)(rank:a.indices (lowSlotBase side)=r)
    (src:a.indices 190566=low)(tgt:a.indices 190453=target)
    (targetRoom:a.indices 113707+2*a.indices 190453+2≤a.indices 31)
    (poleRoom:a.indices (lowSlotBase side+3)+2*a.indices 190566+2≤a.indices 31)
    (away:targetNode side a≠localPole side a):
    ∃ f,execute (nearCoefficient side) (18*r+69) a=some f ∧ Halted (nearCoefficient side) f ∧
      f.indices 31=a.indices 31+2 ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=
      (∑ j∈Finset.range r, NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+1)) (low*r+j)*
          NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+4)) (j*n+target))/(targetNode side a-localPole side a) ∧
      (∀ x,x<a.indices 31 → x≠a.indices 193185 → x≠a.indices 193185+1 → f.memory x=a.memory x) ∧
      (∀ j,32≤j → j<193180 ∨ 193194<j → f.indices j=a.indices j) ∧
      ∀ j,8≤j → j∉[190401,190402,190403,190404,190410,190411,190412,190413,190415,190416,190417,190418,190419,190420,193199] →
        f.registers j=a.registers j:=by
  obtain ⟨b,dot,hb,tmp,top,word,frame,ix,regs⟩:=near_numerator side a pc n r low target dim rank src tgt
  let c:MachineState:={b with pc:=0}
  have keep(x:ℕ)(lt:x<a.indices 31):c.memory x=a.memory x:=frame x (by omega) (by omega)
  have raw:c.indices 113707=a.indices 113707:=ix _ (by decide) (by decide) (by decide)
  have ti:c.indices 190453=a.indices 190453:=ix _ (by decide) (by decide) (by decide)
  have pi:c.indices 190566=a.indices 190566:=ix _ (by decide) (by decide) (by decide)
  have ps:c.indices (lowSlotBase side+3)=a.indices (lowSlotBase side+3):=ix _ (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide)
  have ct:targetNode side c=targetNode side a:=by unfold targetNode;rw [raw,ti,read_below _ _ _ targetRoom keep]
  have cp:localPole side c=localPole side a:=by unfold localPole;rw [ps,pi,read_below _ _ _ poleRoom keep]
  have dest:c.indices 193185=a.indices 193185:=ix _ (by decide) (by decide) (by decide)
  obtain ⟨f,div,hf,val,mem,idx,reg⟩:=resolve_near_term side c rfl (by rwa [ct,cp])
  have joint:=execute_sequence _ _ _ _ _ _ _ dot hb div
  refine ⟨_,?_,halted_sequence _ _ _ hf,(idx _ (by decide)).trans top,?_,?_,?_,?_⟩
  · rw [show 18*r+69=(18*r+25)+1+43 by omega];exact joint
  · change NLAPolynomialDegree.readComplex f.memory _ 0=_
    rw [←dest,val,ct,cp,show c.indices 193184=a.indices 31 from tmp];exact congrArg (·/(targetNode side a-localPole side a)) word
  · intro x lt v w;exact (mem x (by rwa [dest]) (by rwa [dest])).trans (keep x lt)
  · intro j lo out;exact (idx j (by omega)).trans (ix j (by omega) (by omega) (by omega))
  · intro j lo safe;exact (reg j safe).trans (regs j lo)
end NLARootBatch.LocalTarget
end
