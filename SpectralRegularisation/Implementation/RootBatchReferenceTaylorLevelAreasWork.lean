module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeometricRowLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActiveTicketFirstRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
theorem first_ticket_on {k g B:ℕ}{x:Fin k→ℂ}{y:Fin k}{mem:ℕ→ℝ}(ticket:PairTicket x g y B mem)
    (first:FirstCellRank x g ((spatialPermutation x g).symm y)):mem B=1:=by
  classical
  obtain ⟨l,u,located,used,stored,bit⟩:=ticket
  have equal:sortedRankCell x g ((spatialPermutation x g).symm y)=sourceKey (cellWidth g) (x y):=by simp [sortedRankCell]
  have low:=first_rank_at_lower located ((spatialPermutation x g).symm y) equal first
  simpa only [if_pos low] using bit
def coarsePairTouch (A D k q g h i z:ℕ):Prop:=∃j:Fin k,∃alpha beta:Fin q,
   z=measuredPairAddress A D k q g j.val h i alpha.val beta.val ∨ z=measuredPairAddress A D k q g j.val h i alpha.val beta.val+1
theorem layout_touch_subset {N q:ℕ}(L:TaylorRowLayout N q)(j z:ℕ)(inRow:L.touched j z):
    coarsePairTouch L.base L.stride L.k q L.fineLevel L.coarseLevel L.coarseRank z:=by
  obtain ⟨small,b,v,alt⟩:=inRow;exact ⟨L.fine ⟨j,small⟩,b,v,alt⟩
theorem distinct_coarse_fine_areas {A D k q g h i g' h' i' z:ℕ}
    (c:(h*k+i)*q+q≤D)(c':(h'*k+i')*q+q≤D)(distinct:g≠g' ∨ h*k+i≠h'*k+i')
    (a:coarsePairTouch A D k q g h i z)(b:coarsePairTouch A D k q g' h' i' z):False:=by
  obtain ⟨j,aa,bb,one⟩:=a
  obtain ⟨j',aa',bb',two⟩:=b
  have dz:g*k+j.val≠g'*k+j'.val ∨ h*k+i≠h'*k+i':=by
    rcases distinct with neq|neq
    · left
      intro eq
      have less(u v:ℕ)(x y:Fin k)(lt:u<v):u*k+x.val<v*k+y.val:=by
        have m:=Nat.mul_le_mul_right k lt
        change (u+1)*k≤v*k at m
        rw [Nat.add_mul,Nat.one_mul] at m
        have:=x.isLt;omega
      rcases lt_or_gt_of_ne neq with small|big
      · have:=less g g' j j' small;omega
      · have:=less g' g j' j big;omega
    · exact Or.inr neq
  have sep(u v:ℕ)(small:u<2)(small':v<2):measuredPairAddress A D k q g j.val h i aa.val bb.val+u≠
      measuredPairAddress A D k q g' j'.val h' i' aa'.val bb'.val+v:=
    unequal_pair_word aa.isLt bb.isLt aa'.isLt bb'.isLt (by have:=bb.isLt;omega) (by have:=bb'.isLt;omega) dz small small'
  rcases one with ex|ex <;>rcases two with ey|ey
  · exact sep 0 0 (by decide) (by decide) (by omega)
  · exact sep 0 1 (by decide) (by decide) (by omega)
  · exact sep 1 0 (by decide) (by decide) (by omega)
  · exact sep 1 1 (by decide) (by decide) (by omega)
end NLARootBatch.MomentGeometry
end
