module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllLocalCoefficientsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCoefficientSearchContextWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetResetLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def selectedCoefficients(side:Bool):=sequenceProgram resetTargetLoop (coefficientsAndNear side)
def selectedCoefI(j:ℕ):Prop:=finalCoefficientI j ∧ j∉[190345,193233,193227]
instance(j:ℕ):Decidable (selectedCoefI j):=inferInstanceAs (Decidable (_∧_))
def selectedCoefR(j:ℕ):Prop:=finalCoefficientR j ∧ j≠190368
instance(j:ℕ):Decidable (selectedCoefR j):=inferInstanceAs (Decidable (_∧_))
theorem fill_selected_coefficients {k n r T M s out raw floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}(a:MachineState)(pc:a.pc=0)
    (src:NearSource side x U cf z tgt floor a)(rec:TargetRecordsAt x (if side then star z else z) T raw (T+1) a)
    (choice:NearChoice x (if side then star z else z) T a)
    (trm:a.indices 190379=s)(maximum:a.indices 191410=M)(output:a.indices 193229=out)(base:a.indices 193170=raw)
    (below:floor≤out)(outNear:a.indices 193185=levelOutput out M s (T+1))
    (space:levelOutput out M s (T+1)+2≤raw)(allocated:raw≤a.indices 31)(dep:a.indices 190302=T)
    (apart:∀i:Fin k,(if side then star z else z)≠x i):
    let pt:=if side then star z else z
    let key:=queryLevelCell pt
    let B:=levelOutput out M s
    let last:=B (T+1)
    ∃ t f,execute (selectedCoefficients side) t a=some f ∧ Halted (selectedCoefficients side) f ∧
      t≤(T+1)*(1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+20)+18*r+85 ∧
      (∀ h,h≤T → ∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (blockOffset (B h) j M s+2*(i*s)) e=
        paddedCoefficient x cf pt T h (key h j) i e) ∧
      (a.indices 190565=0 → NLAPolynomialDegree.readComplex f.memory last 0=0) ∧
      (∀ i:Fin k,firstFar pt (x i) T=none → NLAPolynomialDegree.readComplex f.memory last 0=singletonCoefficient x U cf pt i) ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2 ∧
      (∀y,y<a.indices 31 → y<out ∨ last+2≤y → f.memory y=a.memory y) ∧
      (∀j,selectedCoefI j → f.indices j=a.indices j) ∧ ∀j,selectedCoefR j → f.registers j=a.registers j:=by
  intro pt key B last
  obtain ⟨b,ex,hb,first,limit,rad,mem,idx,reg⟩:=reset_target_loop a pc
  let c:MachineState:={b with pc:=0}
  have cm:c.memory=a.memory:=mem
  have ci(j:ℕ)(ok:j∉[190345,193233,193227]):c.indices j=a.indices j:=idx j ok
  have sc:NearSource side x U cf z tgt floor c:=src.move (fun j member=>ci j (by
    cases side <;>simp [nearPorts,lowSlotBase] at member <;>simp <;>omega)) (fun j _=>congrFun cm j)
  have rc:TargetRecordsAt x pt T raw (T+1) c:=by
    intro h hh j hj;change StoredCandidate _ _ _ _ _ _ c.memory
    rw [cm];exact rec h hh j hj
  have nc:NearChoice x pt T c:=by
    unfold NearChoice;rw [ci 190565 (by decide),ci 190566 (by decide)];exact choice
  have cc:=coefficient_context_from_search sc rc ((ci _ (by decide)).trans trm) ((ci _ (by decide)).trans maximum)
    ((ci _ (by decide)).trans output) ((ci _ (by decide)).trans base) below (by omega)
  obtain ⟨u,f,op,hf,fee,words,zero,one,lo,hi,frame,ix,re⟩:=all_local_coefficients c rfl cc sc nc below
    ((ci 193185 (by decide)).trans outNear) space (by rw [ci 31 (by decide)];exact allocated) apart first rad
    (limit.trans (congrArg (·+1) dep))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb op,halted_sequence _ _ _ hf,by change 5+1+u≤_;omega,
    words,fun hz=>zero ((ci 190565 (by decide)).trans hz),one,?_,?_,?_,
    fun j hj=>(ix j hj.1).trans (ci j hj.2),fun j hj=>(re j hj.1).trans (reg j hj.2)⟩
  · change a.indices 31≤f.indices 31;simpa only [ci 31 (by decide)] using lo
  · change f.indices 31≤a.indices 31+2;simpa only [ci 31 (by decide)] using hi
  · intro y small outside;exact (frame y (by rwa [ci 31 (by decide)]) outside).trans (congrFun cm y)
end NLARootBatch.LocalTarget
end
