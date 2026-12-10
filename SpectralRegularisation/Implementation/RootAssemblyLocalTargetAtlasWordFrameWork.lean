module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGramFromSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation
theorem Block.entry_from_atlas (b:Block)(i j:ℕ){s f:ℕ→ℝ}
    (row:b.rowActive=0 ∨ b.rowId+b.rowActive≤b.stride)(col:b.colActive=0 ∨ b.colId+b.colActive≤b.stride)
    (old:∀ z,z<b.atlas+2*b.stride^2 → f z=s z):b.entry f i j=b.entry s i j:=by
  let narrow:Block:={b with out:=b.atlas+2*(b.stride*b.stride),width:=b.col0+b.cols}
  have live:narrow.Live:=⟨le_rfl,row,col,le_rfl⟩
  exact narrow.entry_before live i j (by intro y fits;apply old;simpa only [narrow,pow_two] using fits)
theorem model_word_from_atlas {k T q cap bit label out atlas:ℕ}{x:Fin k→ℂ}{z:ℂ}{axes:ℕ→Axis}
    (v:TargetAxisData x z T q cap ((T+1)*k*q) bit label axes)(e:LocalEntry)(valid:e.valid ((T+1)*1681) cap)
    {m m':ℕ→ℝ}(eq:∀y,y<atlas+2*((T+1)*k*q+k+1)^2 → m y=m' y):
    modelWord out ((T+1)*1681) cap atlas ((T+1)*k*q+k+1) axes m e=
    modelWord out ((T+1)*1681) cap atlas ((T+1)*k*q+k+1) axes m' e:=
  Block.entry_from_atlas _ _ _ (v.live _ valid.1) (v.live _ valid.2.1) eq
end NLARootBatch.LocalTarget
end
