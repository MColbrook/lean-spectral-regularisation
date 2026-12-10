module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetComputeNearWordWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllCoefficientsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def coefficientsAndNear(side:Bool):=sequenceProgram (allCoefficientLevels side) (computedNearWord side)
def finalCoefficientI(j:ℕ):Prop:=coefficientStepI j ∧ computedNearI j
def finalCoefficientR(j:ℕ):Prop:=coefficientStepR j ∧ computedNearR j
instance(j:ℕ):Decidable (finalCoefficientI j):=inferInstanceAs (Decidable (_∧_))
instance(j:ℕ):Decidable (finalCoefficientR j):=inferInstanceAs (Decidable (_∧_))
theorem all_local_coefficients {n r k T M s out raw floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}
    {key:ℕ→ℕ→GridKey}(a:MachineState)(pc:a.pc=0)(ctx:CoefficientContext side x cf z tgt T M s out raw key a)
    (source:NearSource side x U cf z tgt floor a)(choice:NearChoice x (if side then star z else z) T a)
    (below:floor≤out)(outNear:a.indices 193185=levelOutput out M s (T+1))
    (space:levelOutput out M s (T+1)+2≤raw)(allocated:raw≤a.indices 31)
    (apart:∀i:Fin k,(if side then star z else z)≠x i)
    (level:a.indices 190345=0)(radix:a.registers 190368=1)(limit:a.indices 193227=T+1):
    let pt:=if side then star z else z
    let B:=levelOutput out M s
    let last:=B (T+1)
    ∃ t f,execute (coefficientsAndNear side) t a=some f ∧ Halted (coefficientsAndNear side) f ∧
      t≤(T+1)*(1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+20)+18*r+79 ∧
      (∀ h,h≤T → ∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (blockOffset (B h) j M s+2*(i*s)) e=
        paddedCoefficient x cf pt T h (key h j) i e) ∧
      (a.indices 190565=0 → NLAPolynomialDegree.readComplex f.memory last 0=0) ∧
      (∀ i:Fin k,firstFar pt (x i) T=none → NLAPolynomialDegree.readComplex f.memory last 0=singletonCoefficient x U cf pt i) ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+2 ∧
      (∀y,y<a.indices 31 → y<out ∨ last+2≤y → f.memory y=a.memory y) ∧
      (∀j,finalCoefficientI j → f.indices j=a.indices j) ∧ ∀j,finalCoefficientR j → f.registers j=a.registers j:=by
  intro pt B last
  obtain ⟨u,b,ex,hb,fee,_,_,_,taylor,mem,bi,br⟩:=all_target_coefficients a pc ctx level radix limit
  let c:MachineState:={b with pc:=0}
  have src:NearSource side x U cf z tgt floor c:=source.move (f:=c) (by
    intro j used;cases side <;>simp [nearPorts,lowSlotBase] at used <;>rcases used with h|h|h|h|h|h|h <;>subst j <;>exact bi _ (by decide))
    (fun y low=>mem y (Or.inl (low.trans_le below)))
  have flag:c.indices 190565=a.indices 190565:=bi _ (by decide)
  have label:c.indices 190566=a.indices 190566:=bi _ (by decide)
  have dest:c.indices 193185=last:=(bi _ (by decide)).trans outNear
  have front:c.indices 31=a.indices 31:=bi _ (by decide)
  have cert:NearChoice x pt T c:=by unfold NearChoice;rw [flag,label];exact choice
  have monoton:out≤last:=by dsimp [last,B,levelOutput];omega
  obtain ⟨v,f,run,hf,cost,grow,cap,missing,present,frame,ix,re⟩:=compute_near_word c rfl src cert
    (by rw [dest];exact below.trans monoton) (by rw [dest,front];exact space.trans allocated) apart
  have rm(y:ℕ)(small:y<last):f.memory y=c.memory y:=frame y (by rw [front];change levelOutput out M s (T+1)+2≤raw at space;change y<levelOutput out M s (T+1) at small;omega)
    (by rw [dest];omega) (by rw [dest];omega)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb run,halted_sequence _ _ _ hf,by change u+1+v≤_;omega,
    ?_,?_,?_,front ▸ grow,front ▸ cap,?_,fun j ok=>(ix j ok.2).trans (bi j ok.1),fun j ok=>(re j ok.2).trans (br j ok.1)⟩
  · intro h hh j hj i hi e he
    have fits:=coefficient_fits_level (h:=h) (out:=out) hj hi he
    have mono:B (h+1)≤last:=level_output_mono (Nat.succ_le_succ hh)
    have bound:blockOffset (B h) j M s+2*(i*s)+2*e+2≤last:=fits.trans mono
    exact (read_below last _ e bound rm).trans (taylor h hh j hj i hi e he)
  · intro off;rw [←dest];exact missing (flag.trans off)
  · intro i hit;rw [←dest];exact present i hit
  · intro y small outside
    have clear:y≠c.indices 193185 ∧ y≠c.indices 193185+1:=by rw [dest];omega
    exact (frame y (front.symm ▸ small) clear.1 clear.2).trans (mem y (by change y<out ∨ last≤y;omega))
end NLARootBatch.LocalTarget
end
