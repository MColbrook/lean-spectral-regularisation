module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSelectedRowLayoutWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSelectedCoefficientsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPublishedWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def fillSelectedWords(side:Bool):=sequenceProgram (allTargetGram side) (selectedCoefficients side)
def filledIndex(side:Bool)(j:ℕ):Prop:=gramRowKept side j ∧ selectedCoefI j
instance(side:Bool)(j:ℕ):Decidable (filledIndex side j):=inferInstanceAs (Decidable (_∧_))
def filledReal(j:ℕ):Prop:=gramRealKept j ∧ selectedCoefR j
instance(j:ℕ):Decidable (filledReal j):=inferInstanceAs (Decidable (_∧_))
theorem fill_selected_words {k n r T M s out dst raw atlas floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}(a:MachineState)(pc:a.pc=0)
    (layout:SelectedLayout side k r T M s dst out raw atlas a)
    (src:NearSource side x U cf z tgt floor a)(rec:TargetRecordsAt x (if side then star z else z) T raw (T+1) a)
    (choice:NearChoice x (if side then star z else z) T a)(below:floor≤dst)
    (banks:levelOutput dst M s (T+1)+2≤out)(areafit:out+2*((T+1)*1681*(M*s)+1)^2≤raw)
    (dictionary:atlas+2*((T+1)*k*(r*s)+k+1)^2≤out)(alloc:raw≤a.indices 31)
    (apart:∀i:Fin k,(if side then star z else z)≠x i):
    let pt:=if side then star z else z
    let m:=(T+1)*1681*(M*s)+1
    ∃ t f axes,execute (fillSelectedWords side) t a=some f ∧ Halted (fillSelectedWords side) f ∧
      t≤allGramFee ((T+1)*1681) (M*s) T k+(T+1)*(1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+20)+18*r+86 ∧
      PublishedTargetWords x U cf pt T M s dst out atlas a.memory a axes f.memory ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2 ∧
      (∀y,y<a.indices 31 → (y<dst ∨ levelOutput dst M s (T+1)+2≤y) → (y<out ∨ out+2*m^2≤y) → f.memory y=a.memory y) ∧
      (∀j,filledIndex side j → f.indices j=a.indices j) ∧ ∀j,filledReal j → f.registers j=a.registers j:=by
  intro pt m
  obtain ⟨t,b,axes,op,hb,cost,model,w,records,near,mem,ix,re⟩:=gram_from_selection a pc rec choice layout.actualK layout.precision layout.padded
    layout.groups layout.records layout.depth layout.atlasSize layout.dstGram layout.width layout.atlasBase layout.atlasDim dictionary areafit
    layout.row layout.col layout.lim
  let c:MachineState:={b with pc:=0}
  have ci(j:ℕ)(ok:gramRowKept side j):c.indices j=a.indices j:=ix j ok
  have top:c.indices 31=a.indices 31:=ci 31 (by cases side <;>decide)
  have room:dst≤out:=by
    have here:dst≤levelOutput dst M s (T+1):=by unfold levelOutput;omega
    omega
  have sc:NearSource side x U cf z tgt floor c:=src.move (fun j member=>ci j (by
    cases side <;>simp [nearPorts,lowSlotBase] at member <;>rcases member with h|h|h|h|h|h|h <;>subst j <;>decide))
    (fun y small=>mem y (Or.inl (by omega)))
  obtain ⟨v,f,cr,hf,price,words,zero,one,lo,hi,after,fi,fr⟩:=fill_selected_coefficients c rfl sc records near
    ((ci 190379 (by cases side <;>decide)).trans layout.term) ((ci 191410 (by cases side <;>decide)).trans layout.maximum)
    ((ci 193229 (by cases side <;>decide)).trans layout.coefficient) ((ci 193170 (by cases side <;>decide)).trans layout.savedRaw)
    below ((ci 193185 (by cases side <;>decide)).trans layout.singleton) (by omega) (top.symm ▸ alloc) ((ci 190302 (by cases side <;>decide)).trans layout.depth) apart
  have published:PublishedTargetWords x U cf pt T M s dst out atlas a.memory a axes f.memory:=by
    refine ⟨choice,model,words,fun off=>zero ((ci 190565 (by cases side <;>decide)).trans off),one,?_⟩
    intro e valid
    let addr:=localWord out ((T+1)*1681) (M*s) e
    have ext:=local_word_extent (out:=out) valid
    change out≤addr ∧ addr+2≤out+2*m^2 at ext
    have old(y:ℕ)(low:addr≤y)(small:y<addr+2):f.memory y=c.memory y:=after y (by rw [top];dsimp only [m] at ext;omega) (Or.inr (by omega))
    have eq:NLAPolynomialDegree.readComplex f.memory addr 0=NLAPolynomialDegree.readComplex c.memory addr 0:=by
      apply Complex.ext
      · change f.memory (addr+2*0)=c.memory (addr+2*0);apply old <;>omega
      · change f.memory (addr+2*0+1)=c.memory (addr+2*0+1);apply old <;>omega
    exact eq.trans (w.done e valid)
  refine ⟨_,_,axes,execute_sequence _ _ _ _ _ _ _ op hb cr,halted_sequence _ _ _ hf,by omega,published,
    top ▸ lo,top ▸ hi,?_,fun j ok=>(fi j ok.2).trans (ci j ok.1),fun j ok=>(fr j ok.2).trans (re j ok.1)⟩
  intro y sm oc og;exact (after y (top.symm ▸ sm) oc).trans (mem y og)
end NLARootBatch.LocalTarget
end
