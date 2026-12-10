module

public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasFineSweepWork
public import SpectralRegularisation.Implementation.RootBatchReferenceConsumedRowTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
def completeLevelMoment {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(G:Matrix (Fin k) (Fin k) ℂ)(h g:ℕ)(i:Fin k)
    (xs:List (Fin k))(A D:ℕ)(err:ℝ)(mem:ℕ→ℝ):Prop:=∀j:Fin k,FirstCellRank x g j → spatialPermutation x g j∈xs → ∀ b v:Fin (r*s),
      ‖NLAPolynomialDegree.readComplex mem (measuredPairAddress A D k (r*s) g j.val h i.val b.val v.val) 0-trueTaylorPair x U G g h j i b v‖≤err
def fineAtlasScene {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(G:Matrix (Fin k) (Fin k) ℂ)(T h:ℕ)(i:Fin k)
    (xs:List (Fin k))(top ptr A D:ℕ)(err:ℝ)(valid:h≤T)(cap:(T+1)*k*(r*s)≤D):AtlasRowScene (T+1-h) where
  ptr:=ptr
  arena:=A+2*D^2
  fee _:=xs.length*ticketRowRate k top (r*s)+8
  touched j z:=coarsePairTouch A D k (r*s) (h+j) h i.val z
  hit j mem:=completeLevelMoment (s:=s) x U G h (h+j) i xs A D err mem
  stable:=by
    intro l before after frame done
    unfold completeLevelMoment at done ⊢
    intro j active inside b v
    let P:=measuredPairAddress A D k (r*s) (h+l) j.val h i.val b.val v.val
    have same:NLAPolynomialDegree.readComplex after P 0=NLAPolynomialDegree.readComplex before P 0:=by
      apply read_complex_words
      · exact frame _ ⟨j,b,v,Or.inl (by simp [P])⟩
      · exact frame _ ⟨j,b,v,Or.inr (by simp [P])⟩
    change ‖NLAPolynomialDegree.readComplex after P 0-_‖≤_;rw [same];exact done j active inside b v
  bounded:=by
    intro l lt z touched
    obtain ⟨j,b,v,eq⟩:=touched
    have cell(t:ℕ)(x:Fin k)(hh:t<T+1):t*k+x.val+1≤(T+1)*k:=by
      have row:=Nat.mul_le_mul_right k hh
      change (t+1)*k≤(T+1)*k at row;rw [Nat.add_mul,Nat.one_mul] at row;have:=x.isLt;omega
    have room(t:ℕ)(x:Fin k)(hh:t<T+1)(a:Fin (r*s)):(t*k+x.val)*(r*s)+a.val<D:=by
      have bound:=Nat.mul_le_mul_right (r*s) (cell t x hh)
      rw [Nat.add_mul,Nat.one_mul] at bound;have:=a.isLt;omega
    have hold:=measured_address_in_arena (A:=A) (room (h+l) j (by omega) b) (room h i (by omega) v)
    rcases eq with e|e <;>omega
  disjoint:=by
    intro u _ v _ ne z a b
    have col:(h*k+i.val)*(r*s)+r*s≤D:=by
      have hlevel:=Nat.mul_le_mul_right k (show h+1≤T+1 by omega)
      rw [Nat.add_mul,Nat.one_mul] at hlevel
      have i0:=i.isLt
      have more:=Nat.mul_le_mul_right (r*s) (show h*k+i.val+1≤(T+1)*k by omega)
      rw [Nat.add_mul,Nat.one_mul] at more;exact more.trans cap
    exact distinct_coarse_fine_areas col col (Or.inl (by omega)) a b
end NLARootBatch.MomentGeometry
end
