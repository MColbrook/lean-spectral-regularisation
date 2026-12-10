module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCoefficientContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
def allCoefficientLevels(side:Bool):=Scan.code 190345 193227 (coefficientLevelStep side)
theorem next_level_output (out M s h:ℕ):levelOutput out M s (h+1)=levelOutput out M s h+2*(1681*(M*s)):=by
  unfold levelOutput;ring
theorem coefficient_fits_level {h j i e out M s:ℕ}(block:j<1681)(col:i<M)(exp:e<s):
    blockOffset (levelOutput out M s h) j M s+2*(i*s)+2*e+2≤levelOutput out M s (h+1):=by
  have r:=Nat.mul_le_mul_right s col;rw [Nat.succ_mul] at r
  have z:=Nat.mul_le_mul_right (M*s) block;rw [Nat.succ_mul] at z
  rw [next_level_output];unfold blockOffset
  have same:j*M*s=j*(M*s):=by ring
  omega
theorem all_target_coefficients {n r k T M s out raw:ℕ}{side:Bool}{x:Fin k→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}
    {key:ℕ→ℕ→GridKey}(a:MachineState)(pc:a.pc=0)(init:CoefficientContext side x cf z tgt T M s out raw key a)
    (level:a.indices 190345=0)(radix:a.registers 190368=1)(limit:a.indices 193227=T+1):
    let B:=levelOutput out M s
    ∃ t f,execute (allCoefficientLevels side) t a=some f ∧ Halted (allCoefficientLevels side) f ∧
      t≤(T+1)*(1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+20)+1 ∧
      f.indices 190345=T+1 ∧ f.registers 190368=(2:ℝ)^(T+1) ∧
      CoefficientContext side x cf z tgt T M s out raw key f ∧
      (∀ h,h≤T → ∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s →
        NLAPolynomialDegree.readComplex f.memory (blockOffset (B h) j M s+2*(i*s)) e=
        paddedCoefficient x cf (if side then star z else z) T h (key h j) i e) ∧
      (∀ y,y<out ∨ B (T+1)≤y → f.memory y=a.memory y) ∧
      (∀ j,coefficientStepI j → f.indices j=a.indices j) ∧ ∀ j,coefficientStepR j → f.registers j=a.registers j:=by
  intro B
  let fee:=1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+18
  let F:=fun h j i e=>paddedCoefficient x cf (if side then star z else z) T h (key h j) i e
  let I:=fun (u:ℕ)(b:MachineState)=>b.registers 190368=(2:ℝ)^u ∧ CoefficientContext side x cf z tgt T M s out raw key b ∧
    (∀ h,h<u → ∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex b.memory (blockOffset (B h) j M s+2*(i*s)) e=F h j i e) ∧
    (∀ y,y<out ∨ B u≤y → b.memory y=a.memory y) ∧
    (∀ j,coefficientStepI j → b.indices j=a.indices j) ∧ ∀ j,coefficientStepR j → b.registers j=a.registers j
  have first:I 0 a:=⟨by simpa using radix,init,fun _ h=>by omega,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have step(h:ℕ)(p:MachineState)(bound:h<T+1)(old:I h p)(lev:p.indices 190345=h)(lim:p.indices 193227=T+1):
      ∃ ticks f,execute (coefficientLevelStep side) ticks {p with pc:=0}=some f ∧ Halted (coefficientLevelStep side) f ∧
      ticks≤fee ∧ I (h+1) f ∧ f.indices 190345=h+1 ∧ f.indices 193227=T+1:=by
    let c:MachineState:={p with pc:=0}
    obtain ⟨rx,ctx,written,frame,pi,pr⟩:=old
    have cc:CoefficientContext side x cf z tgt T M s out raw key c:=ctx.transfer (fun _ _=>rfl) (fun _ _=>rfl)
    obtain ⟨u,f,go,hf,cost,next,dbl,new,now,mem,ix,re⟩:=context_write_coefficient_level c rfl cc (show h≤T by omega) lev rx
    refine ⟨u,f,go,hf,cost,⟨dbl,new,?_,?_,fun j ok=>(ix j ok).trans (pi j ok),fun j ok=>(re j ok).trans (pr j ok)⟩,next,(ix _ (by decide)).trans lim⟩
    · intro h' cap j block i col e exp
      by_cases eq:h'=h
      · subst h';exact now j block i col e exp
      · have before:h'<h:=by omega
        have fits:=coefficient_fits_level (h:=h') (out:=out) block col exp
        have mono:B (h'+1)≤B h:=level_output_mono before
        have endWord:blockOffset (B h') j M s+2*(i*s)+2*e+2≤B h:=fits.trans mono
        exact (read_below (B h) _ e endWord (fun y low=>mem y (Or.inl low))).trans (written h' before j block i col e exp)
    · intro y outside
      have grow:out≤B h:=by dsimp [B,levelOutput];omega
      have inc:B h≤B (h+1):=level_output_mono (Nat.le_succ _)
      exact (mem y (by change y<B h ∨ B (h+1)≤y;omega)).trans (frame y (by omega))
  obtain ⟨t,f,ex,hf,cost,result,done,_⟩:=scan_by_local_price 190345 193227 (T+1) (coefficientLevelStep side) I (fun _=>fee) step a first level limit
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at ex
  have feeEq:fee+2=1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+20:=by dsimp [fee]
  have finalCtx:CoefficientContext side x cf z tgt T M s out raw key {f with pc:=Scan.finish (coefficientLevelStep side)}:=
    result.2.1.transfer (fun _ _=>rfl) (fun _ _=>rfl)
  exact ⟨_,_,ex,hf,by simpa [feeEq] using cost,done,result.1,finalCtx,fun h hh=>result.2.2.1 h (by omega),
    result.2.2.2.1,result.2.2.2.2.1,result.2.2.2.2.2⟩
end NLARootBatch.LocalTarget
end
