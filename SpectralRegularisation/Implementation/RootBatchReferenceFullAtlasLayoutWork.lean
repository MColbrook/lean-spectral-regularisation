module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentAtlasInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOccupiedNeighborhoodMassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
def atlasGeometryBill {k:ℕ}(x:Fin k → ℂ)(T top q h j:ℕ):ℕ:=
    (T+1-h)*((if hp:j<k then neighborhoodDegree x h ⟨j,hp⟩ else 0)*ticketRowRate k top q+10)+99*Nat.clog 2 (top+1)+250
def atlasCoarseTouch (A D k q T h j z:ℕ):Prop:=∃g,h≤g ∧ g≤T ∧ coarsePairTouch A D k q g h j z
def fullGeometryScene {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d) → ℂ}{U:Fin (n-d) → Fin r → ℂ}
    {R:ℕ → ℕ → ℂ}{seed feat old a:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a):AtlasCellScene (n-d) T where
  cost:=atlasGeometryBill x T top (r*s)
  arena:=a.indices 192100+2*(a.indices 192101)^2
  touched:=atlasCoarseTouch (a.indices 192100) (a.indices 192101) (n-d) (r*s) T
  hit h j mem:=∀hl:h<T+1,∀ jl:j<n-d,∀yes:FirstCellRank x h ⟨j,jl⟩,∀g,h≤g → g≤T → 
    completeLevelMoment (s:=s) x U ((tailMatrix d n R)ᴴ*tailMatrix d n R) h g ⟨j,jl⟩ (bk.record h hl ⟨j,jl⟩ yes).rows
      (a.indices 192100) (a.indices 192101) (128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹) mem
  stable:=by
    intro h j m f keep done hl jl occupied g hg gt i first inside b v
    let P:=measuredPairAddress (a.indices 192100) (a.indices 192101) (n-d) (r*s) g i.val h j b.val v.val
    have equal:NLAPolynomialDegree.readComplex f P 0=NLAPolynomialDegree.readComplex m P 0:=by
      apply read_complex_words
      · exact keep _ ⟨g,hg,gt,i,b,v,Or.inl (by simp [P])⟩
      · exact keep _ ⟨g,hg,gt,i,b,v,Or.inr (by simp [P])⟩
    change ‖NLAPolynomialDegree.readComplex f P 0-_‖≤_;rw [equal];exact done hl jl occupied g hg gt i first inside b v
  separate:=by
    intro h hh i h' hh' j neq z w w'
    obtain ⟨g,_,_,one⟩:=w;obtain ⟨g',_,_,two⟩:=w'
    have diff:h*(n-d)+i.val≠h'*(n-d)+j.val:=by
      intro equal
      have band(a b:ℕ)(u v:Fin (n-d))(lt:a<b):a*(n-d)+u.val<b*(n-d)+v.val:=by
        have cap:=Nat.mul_le_mul_right (n-d) lt
        change (a+1)*(n-d)≤b*(n-d) at cap;rw [Nat.add_mul,Nat.one_mul] at cap;have:=u.isLt;omega
      have heights:h=h':=by
        rcases lt_trichotomy h h' with lo|eq|hi
        · have:=band _ _ i j lo;omega
        · exact eq
        · have:=band _ _ j i hi;omega
      subst h';have same:i=j:=Fin.ext (by omega);exact neq.elim (fun x=>x rfl) (fun x=>x same)
    exact distinct_coarse_fine_areas (atlas_coarse_fits (by omega) i.isLt ctx.capacity) (atlas_coarse_fits (by omega) j.isLt ctx.capacity)
      (Or.inr diff) one two
  live:=by
    intro h hh i z hit
    obtain ⟨g,_,gg,j,b,v,one⟩:=hit
    have row:=atlas_coarse_fits (T:=T) (h:=g) (by omega) j.isLt ctx.capacity
    have col:=atlas_coarse_fits (T:=T) (h:=h) (by omega) i.isLt ctx.capacity
    have hold:=measured_address_in_arena (A:=a.indices 192100) (D:=a.indices 192101) (k:=n-d) (q:=r*s)
      (g:=g) (j:=j.val) (l:=b.val) (h:=h) (i:=i.val) (b:=v.val) (by have:=b.isLt;omega) (by have:=v.isLt;omega)
    rcases one with e|e <;>omega
end NLARootBatch.MomentGeometry
end
