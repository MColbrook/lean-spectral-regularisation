module

public import SpectralRegularisation.Implementation.RootBatchReferenceMixedAtlasWordRegionsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFullAtlasLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
theorem taylor_word_region {A D k q g h i j alpha beta off:ℕ} (row:(g*k+j)*q+alpha<D)(col:beta<q)(part:off<2):
    atlasColumnRegion A D k q h i (measuredPairAddress A D k q g j h i alpha beta+off):=
  ⟨⟨_,row⟩,⟨beta,col⟩,⟨off,part⟩,rfl⟩
theorem near_word_region {A D W k q h i alpha label off:ℕ} (cap:W+k≤D)(l:label<k)(co:alpha<q)(part:off<2):
    atlasColumnRegion A D k q h i (trueNearAddress A D W k q h i alpha label+off):=
  ⟨⟨_,show W+label<D by omega⟩,⟨alpha,co⟩,⟨off,part⟩,rfl⟩
theorem coarse_touch_in_column {A D k q T h i z:ℕ} (room:(T+1)*k*q≤D)(hit:atlasCoarseTouch A D k q T h i z):
    atlasColumnRegion A D k q h i z:=by
  obtain ⟨g,_,hg,j,l,b,word⟩:=hit
  have r:=atlas_coarse_fits (T:=T) (h:=g) (by omega) j.isLt room
  have lim:=l.isLt
  rcases word with eq|eq
  · rw [eq];exact taylor_word_region (off:=0) (by omega) b.isLt (by decide)
  · rw [eq];exact taylor_word_region (off:=1) (by omega) b.isLt (by decide)
theorem different_cell_ordinal {k h h':ℕ}(i j:Fin k)(ne:h≠h' ∨ i≠j):h*k+i.val≠h'*k+j.val:=by
  intro eq
  obtain ⟨a,b⟩:=word_digits i.isLt j.isLt eq
  exact ne.elim (fun no=>no a) (fun no=>no (Fin.ext b))
end NLARootBatch.MomentGeometry
end
