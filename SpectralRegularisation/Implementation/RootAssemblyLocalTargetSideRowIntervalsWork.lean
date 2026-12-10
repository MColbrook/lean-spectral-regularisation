module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPublishedWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAtlasWordFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
def queryWidth(T M s:ℕ):ℕ:=(T+1)*1681*(M*s)+1
def targetCBase(base m j:ℕ):ℕ:=base+2*(j*m)
def targetGBase(base m j:ℕ):ℕ:=base+2*(j*m*m)
theorem last_coefficient_bound (base T M s i:ℕ):
    levelOutput (targetCBase base (queryWidth T M s) i) M s (T+1)+2=targetCBase base (queryWidth T M s) (i+1):=by
  unfold targetCBase queryWidth levelOutput;ring
theorem last_gram_bound (base m i:ℕ):targetGBase base m i+2*m^2=targetGBase base m (i+1):=by unfold targetGBase;ring
theorem cbase_mono {a b:ℕ}(base m:ℕ)(le:a≤b):targetCBase base m a≤targetCBase base m b:=by unfold targetCBase;gcongr
theorem gbase_mono {a b:ℕ}(base m:ℕ)(le:a≤b):targetGBase base m a≤targetGBase base m b:=by unfold targetGBase;gcongr
theorem PublishedTargetWords.atlas_snapshot {k r T M s dest out atlas:ℕ}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin r→ℂ}{pt:ℂ}{old new mem:ℕ→ℝ}{chosen:MachineState}{axes:ℕ→Axis}
    (w:PublishedTargetWords x U cf pt T M s dest out atlas old chosen axes mem)
    (frame:∀y,y<atlas+2*((T+1)*k*(r*s)+k+1)^2 → old y=new y):
    PublishedTargetWords x U cf pt T M s dest out atlas new chosen axes mem:=by
  refine ⟨w.nearChoice,w.axesData,w.coefficients,w.noSingleton,w.singleton,?_⟩
  intro e valid
  exact (w.gram e valid).trans (model_word_from_atlas w.axesData e valid frame)
theorem PublishedTargetWords.next_target {k n r T M s C G i j atlas:ℕ}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin r→ℂ}{pt:ℂ}{ref old new:ℕ→ℝ}{chosen:MachineState}{axes:ℕ→Axis}
    (w:PublishedTargetWords x U cf pt T M s (targetCBase C (queryWidth T M s) i)
      (targetGBase G (queryWidth T M s) i) atlas ref chosen axes old)
    (before:i<j)(fit:j<n)(apart:targetCBase C (queryWidth T M s) n≤G)
    (frame:∀y,y<targetGBase G (queryWidth T M s) n →
      (y<targetCBase C (queryWidth T M s) j ∨ targetCBase C (queryWidth T M s) (j+1)≤y) →
      (y<targetGBase G (queryWidth T M s) j ∨ targetGBase G (queryWidth T M s) (j+1)≤y) → new y=old y):
    PublishedTargetWords x U cf pt T M s (targetCBase C (queryWidth T M s) i)
      (targetGBase G (queryWidth T M s) i) atlas ref chosen axes new:=by
  let m:=queryWidth T M s
  change ∀y,y<targetGBase G m n → (y<targetCBase C m j ∨ targetCBase C m (j+1)≤y) → (y<targetGBase G m j ∨ targetGBase G m (j+1)≤y) → new y=old y at frame
  have c1:=cbase_mono C m (show i+1≤j from before)
  have c2:=cbase_mono C m (show j+1≤n from fit)
  have g1:=gbase_mono G m (show i+1≤j from before)
  have g2:=gbase_mono G m (show j≤n by omega)
  have gz:∀t,G≤targetGBase G m t:=by intro t;unfold targetGBase;omega
  apply w.copy
  · intro y _ hi;rw [last_coefficient_bound] at hi
    change y<targetCBase C m (i+1) at hi
    change targetCBase C m n≤G at apart
    have c3:=cbase_mono C m (show j≤n by omega)
    have h0:=gz j;apply frame <;>first | exact Or.inl (by omega) | omega
  · intro y lo hi
    change y<targetGBase G m i+2*m^2 at hi
    rw [last_gram_bound] at hi
    change targetGBase G m i≤y at lo
    change targetCBase C m n≤G at apart
    have h0:=gz i
    exact frame y (by omega) (Or.inr (by omega)) (Or.inl (by omega))
end NLARootBatch.LocalTarget
end

