module

public import SpectralRegularisation.Implementation.RootBatchReferenceActiveAtlasEntryWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalFeatureIndexWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedAxesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.LocalTarget DeterministicSpectralRegularisation
def featureGroup {T r s:ℕ} : FeatureIndex T r s→ℕ
  | .inl _=>(T+1)*1681
  | .inr (h,o,_,_)=>h.val*1681+(stencilPosition o).val
def featureInGroup {T r s:ℕ} : FeatureIndex T r s→ℕ
  | .inl _=>0
  | .inr (_,_,a,e)=>a.val*s+e.val
theorem feature_group_word {T r s:ℕ}(M:ℕ)(f:FeatureIndex T r s):
    featureAddress M f=featureGroup f*(M*s)+featureInGroup f:=by
  rcases f with _|⟨h,o,a,e⟩ <;>rfl
theorem physical_group_key {k:ℕ}(z:ℂ)(h:ℕ)(o:Offset 20):
    groupKey (k:=k) z (h*1681+(stencilPosition o).val)=offsetCell 20 (sourceKey (cellWidth h) z) o:=by
  have bound:=stencil_position_bound o
  have div:(h*1681+(stencilPosition o).val)/1681=h:=by omega
  have rem:(h*1681+(stencilPosition o).val)%1681=(stencilPosition o).val:=by omega
  unfold groupKey
  simp only [div]
  congr 1
  let pos:Fin (listStencil 20).length:=⟨(h*1681+(stencilPosition o).val)%1681,by rw [rem];exact (stencilPosition o).isLt⟩
  change (listStencil 20).get pos=o
  have eq:pos=stencilPosition o:=Fin.ext rem
  rw [eq];exact stencil_position_word o
theorem flatten_taylor {r s:ℕ}(a:Fin r)(e:Fin s):
    splitTaylor (⟨a.val*s+e.val,spatial_digit_bound a.isLt e.isLt⟩:Fin (r*s))=(a,e):=by
  let u:Fin (r*s):=⟨a.val*s+e.val,spatial_digit_bound a.isLt e.isLt⟩
  have id:(splitTaylor u).1.val*s+(splitTaylor u).2.val=a.val*s+e.val:=split_taylor_index u
  have digs:=word_digits (splitTaylor u).2.isLt e.isLt id
  exact Prod.ext (Fin.ext digs.1) (Fin.ext digs.2)
theorem located_initial_rank {k h l u:ℕ}{x:Fin k→ℂ}{I:GridKey}(range:LocatedRange x h I l u)(occupied:l<u):
    ∃i:Fin k,i.val=l ∧ FirstCellRank x h i ∧ sortedRankCell x h i=I:=by
  let i:Fin k:=⟨l,occupied.trans_le range.cap⟩
  have key:sortedRankCell x h i=I:=(range.exactly i).mp ⟨le_rfl,occupied⟩
  refine ⟨i,rfl,?_,key⟩
  by_cases z:l=0
  · exact Or.inl z
  · refine Or.inr (fun eq=>?_ )
    have earlier:=(range.exactly (rankEarlier i)).mpr (eq.trans key)
    change l≤l-1 ∧ l-1<u at earlier
    omega
end NLARootBatch.MomentGeometry
end
