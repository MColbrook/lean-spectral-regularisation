module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGramFromSelectionWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCoefficientSearchContextWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllCoefficientsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
structure PublishedTargetWords {k r:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(cf:Fin r→ℂ)(pt:ℂ)
    (T M s dst out atlas:ℕ)(ref:ℕ→ℝ)(chosen:MachineState)(axes:ℕ→Axis)(mem:ℕ→ℝ):Prop where
  nearChoice:NearChoice x pt T chosen
  axesData:TargetAxisData x pt T (r*s) (M*s) ((T+1)*k*(r*s)) (chosen.indices 190565) (chosen.indices 190566) axes
  coefficients:∀ h,h≤T → ∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s →
    NLAPolynomialDegree.readComplex mem (blockOffset (levelOutput dst M s h) j M s+2*(i*s)) e=
      paddedCoefficient x cf pt T h (queryLevelCell pt h j) i e
  noSingleton:chosen.indices 190565=0 → NLAPolynomialDegree.readComplex mem (levelOutput dst M s (T+1)) 0=0
  singleton:∀ i:Fin k,firstFar pt (x i) T=none → NLAPolynomialDegree.readComplex mem (levelOutput dst M s (T+1)) 0=singletonCoefficient x U cf pt i
  gram:∀ e:LocalEntry,e.valid ((T+1)*1681) (M*s) →
    NLAPolynomialDegree.readComplex mem (localWord out ((T+1)*1681) (M*s) e) 0=
    modelWord out ((T+1)*1681) (M*s) atlas ((T+1)*k*(r*s)+k+1) axes ref e
theorem PublishedTargetWords.copy {k r T M s dst out atlas:ℕ}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin r→ℂ}
    {pt:ℂ}{ref old new:ℕ→ℝ}{chosen:MachineState}{axes:ℕ→Axis}
    (w:PublishedTargetWords x U cf pt T M s dst out atlas ref chosen axes old)
    (coef:∀y,dst≤y → y<levelOutput dst M s (T+1)+2 → new y=old y)
    (mat:∀y,out≤y → y<out+2*(((T+1)*1681)*(M*s)+1)^2 → new y=old y):
    PublishedTargetWords x U cf pt T M s dst out atlas ref chosen axes new:=by
  let last:=levelOutput dst M s (T+1)
  have near:NLAPolynomialDegree.readComplex new last 0=NLAPolynomialDegree.readComplex old last 0:=by
    have below:dst≤last:=by dsimp [last,levelOutput];omega
    apply Complex.ext
    · change new (last+2*0)=old (last+2*0);apply coef <;>omega
    · change new (last+2*0+1)=old (last+2*0+1);apply coef <;>omega
  refine ⟨w.nearChoice,w.axesData,?_,fun z=>near.trans (w.noSingleton z),fun i h=>near.trans (w.singleton i h),?_⟩
  · intro h hh j hj i hi e he
    let atWord:=blockOffset (levelOutput dst M s h) j M s+2*(i*s)
    have high:atWord+2*e+2≤last:=(coefficient_fits_level (h:=h) (out:=dst) hj hi he).trans (level_output_mono (Nat.succ_le_succ hh))
    have low:dst≤atWord:=by dsimp [atWord,blockOffset,levelOutput];omega
    have eq:NLAPolynomialDegree.readComplex new atWord e=NLAPolynomialDegree.readComplex old atWord e:=by
      apply Complex.ext
      · change new (atWord+2*e)=old (atWord+2*e);apply coef <;>omega
      · change new (atWord+2*e+1)=old (atWord+2*e+1);apply coef <;>omega
    exact eq.trans (w.coefficients h hh j hj i hi e he)
  · intro e valid
    let address:=localWord out ((T+1)*1681) (M*s) e
    have range:=local_word_extent (out:=out) valid
    change out≤address ∧ address+2≤_ at range
    have eq:NLAPolynomialDegree.readComplex new address 0=NLAPolynomialDegree.readComplex old address 0:=by
      apply Complex.ext
      · change new (address+2*0)=old (address+2*0);apply mat <;>omega
      · change new (address+2*0+1)=old (address+2*0+1);apply mat <;>omega
    exact eq.trans (w.gram e valid)
end NLARootBatch.LocalTarget
end
