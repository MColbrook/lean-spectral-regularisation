module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetTrueNearSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def computedNearWord(side:Bool):=sequenceProgram initializeNearWord (selectedNearTerm side)
def computedNearI(j:ℕ):Prop:=32≤j ∧ (j<193180 ∨ 193194<j) ∧ j≠193221
instance(j:ℕ):Decidable (computedNearI j):=inferInstanceAs (Decidable (_∧_∧_))
def computedNearR(j:ℕ):Prop:=8≤j ∧ j∉[190401,190402,190403,190404,190410,190411,190412,190413,190415,190416,190417,190418,190419,190420,193199]
instance(j:ℕ):Decidable (computedNearR j):=inferInstanceAs (Decidable (_∧_))
theorem compute_near_word {k n r T floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}
    (a:MachineState)(pc:a.pc=0)(v:NearSource side x U cf z tgt floor a)
    (choice:NearChoice x (if side then star z else z) T a)
    (fit:floor≤a.indices 193185)(allocated:a.indices 193185+2≤a.indices 31)
    (apart:∀i:Fin k,(if side then star z else z)≠x i):
    ∃ t f,execute (computedNearWord side) t a=some f ∧ Halted (computedNearWord side) f ∧
      t≤18*r+77 ∧ a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2 ∧
      (a.indices 190565=0 → NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=0) ∧
      (∀i:Fin k,firstFar (if side then star z else z) (x i) T=none →
        NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=singletonCoefficient x U cf (if side then star z else z) i) ∧
      (∀y,y<a.indices 31 → y≠a.indices 193185 → y≠a.indices 193185+1 → f.memory y=a.memory y) ∧
      (∀j,computedNearI j → f.indices j=a.indices j) ∧ ∀j,computedNearR j → f.registers j=a.registers j:=by
  obtain ⟨init,hi,bzero,word,mem,ix,re⟩:=initialize_near_word a pc
  let c:MachineState:={clearedNearState a with pc:=0}
  have cb:c.indices 190565=a.indices 190565:=ix 190565 (by decide) (by decide) (by decide)
  have sel:c.indices 190566=a.indices 190566:=ix 190566 (by decide) (by decide) (by decide)
  have dest:c.indices 193185=a.indices 193185:=ix 193185 (by decide) (by decide) (by decide)
  have top:c.indices 31=a.indices 31:=ix 31 (by decide) (by decide) (by decide)
  have near:NearChoice x (if side then star z else z) T c:=by unfold NearChoice;rw [cb,sel];exact choice
  have cv:NearSource side x U cf z tgt floor c:=v.move (f:=c) (by
    intro j used;exact ix j (by cases side <;>simp [nearPorts,lowSlotBase] at used <;>omega) (by cases side <;>simp [nearPorts,lowSlotBase] at used <;>omega) (by cases side <;>simp [nearPorts,lowSlotBase] at used <;>omega))
    (fun j low=>mem j (by omega) (by omega))
  have sep:c.indices 190565=1 → targetNode side c≠localPole side c:=by
    intro one;obtain ⟨i,tag⟩:=near.2.2 one
    unfold targetNode localPole;rw [cv.target,cv.zword,tag,cv.poles];exact apart i
  obtain ⟨u,f,op,hf,fee,grow,ceiling,v0,v1,rm,fi,fr⟩:=write_selected_near x (if side then star z else z) side n r tgt.val c rfl near bzero cv.dim cv.rank cv.target
    (by rw [dest];exact word)
    (by rw [cv.target,top];have:=cv.nspan;have:=tgt.isLt;omega)
    (by rw [top];have:=cv.pspan;omega) sep
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init hi op,halted_sequence _ _ _ hf,by change 6+1+u≤_;omega,
    top ▸ grow,top ▸ ceiling,?_,?_,?_,?_,?_⟩
  · intro off;change NLAPolynomialDegree.readComplex f.memory _ 0=_
    rw [←dest,v0,cb,off];simp
  · intro i hit;obtain ⟨ord,ok⟩:=v1 i hit
    change NLAPolynomialDegree.readComplex f.memory _ 0=_
    rw [←dest,ok,source_near_value cv i ord]
  · intro y low p q;exact (rm y (top.symm ▸ low) (by rwa [dest]) (by rwa [dest])).trans (mem y p q)
  · intro j safe
    exact (fi j safe.1 safe.2.1).trans (ix j safe.2.2 (by rcases safe.2.1 with h|h <;>omega) (by rcases safe.2.1 with h|h <;>omega))
  · intro j safe
    exact (fr j safe.1 safe.2).trans (re j (by have f:=safe.2;simp at f;tauto))
end NLARootBatch.LocalTarget
end
