module

public import SpectralRegularisation.Implementation.RootBatchReferenceUniquePaidPairOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFirstDegreeMassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
theorem ticket_at_origin {k g B:ℕ}{x:Fin k→ℂ}{y:Fin k}{mem:ℕ→ℝ}(ticket:PairTicket x g y B mem):
  (mem B=0 ∨ mem B=1) ∧
  (mem B=1 → ∃ j:Fin k,FirstCellRank x g j ∧ sourceKey (cellWidth g) (x y)=sortedRankCell x g j ∧ mem (B+1)=(j.val:ℝ) ∧
    (spatialPermutation x g).symm y=j):=by
  classical
  obtain ⟨l,u,r,occ,word,flag⟩:=ticket
  let j:Fin k:=⟨l,occ.trans_le r.cap⟩
  have key:sortedRankCell x g j=sourceKey (cellWidth g) (x y):=(r.exactly j).mp ⟨le_rfl,occ⟩
  have first:FirstCellRank x g j:=by
    by_cases z:l=0
    · exact Or.inl z
    · right
      intro eq
      have old:=(r.exactly (rankEarlier j)).mpr (eq.trans key)
      have impossible:l≤l-1:=old.1
      omega
  refine ⟨?_,?_⟩
  · split at flag <;> simp_all
  · intro on
    have who:((spatialPermutation x g).symm y).val=l:=by
      by_contra bad;rw [if_neg bad,on] at flag;norm_num at flag
    exact ⟨j,first,key.symm,word,Fin.ext who⟩
end NLARootBatch.MomentGeometry
end
