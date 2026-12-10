module

public import SpectralRegularisation.Implementation.RootBatchStoredCoefficientValuesWork
public import SpectralRegularisation.Implementation.RootBatchGatherIdentityWork

@[expose] public section

/-! The source words selected for both coefficient panels have the
same original strictly flagged labels, even when the high saved
dimension differs from the low evaluator register at exit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

theorem coefficient_row_labels {n : ℕ} (a : MachineState) (dim : a.indices 131602=n) (score : Fin n→ℝ) (T : ℝ)
    (tp : 0≤T) (pos : ∀ j,0≤score j) (scale : a.registers 114001=4*T)
    (values : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=((score i^2:ℝ):ℂ))
    (enough : a.indices 107700≤(markedLabels score T).length) :
    ∃ (ids : Fin (a.indices 107700)→Fin n),Function.Injective ids ∧
      (coefficientLabels a).length=a.indices 107700 ∧
      ∀ i, (coefficientLabels a).getD i.val 0=(ids i).val ∧ 4*T<score (ids i) := by
  have obs:=flag_from_score a score T tp pos scale values
  have same : coefficientLabels a=((markedLabels score T).take (a.indices 107700)).map Fin.val:=by
    have ident : (List.finRange n).map Fin.val=List.range n:=by
      apply List.ext_getElem
      · simp
      · intro i hi hj;simp
    unfold coefficientLabels labels markedLabels
    rw [dim,←ident,List.filter_map,←List.map_take]
    congr 3
    funext i;exact obs i
  have len : (coefficientLabels a).length=a.indices 107700:=by rw [same];simp [enough]
  have valid (i : Fin (a.indices 107700)) : i.val<(coefficientLabels a).length:=len.symm ▸ i.isLt
  have mem (i : Fin (a.indices 107700)) : (coefficientLabels a).getD i.val 0∈coefficientLabels a:=by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (valid i),Option.getD_some]
    exact List.getElem_mem _
  let ids : Fin (a.indices 107700)→Fin n:=fun i=>⟨(coefficientLabels a).getD i.val 0,
    dim ▸ label_lt _ _ _ _ (mem i)⟩
  have nod : (coefficientLabels a).Nodup:=by
    apply List.Sublist.nodup (List.take_sublist ..)
    apply List.Sublist.nodup (List.filter_sublist ..)
    exact List.nodup_range
  refine ⟨ids,?_,len,?_⟩
  · intro i j eq
    have e:=congrArg Fin.val eq
    change (coefficientLabels a).getD i.val 0=(coefficientLabels a).getD j.val 0 at e
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (valid i),List.getElem?_eq_getElem (valid j),Option.getD_some] at e
    exact Fin.ext (nod.eq_of_getElem_eq (valid i) (valid j) e)
  · intro i
    exact ⟨rfl,of_decide_eq_true ((obs (ids i)).symm.trans (label_flag _ _ _ _ (mem i)))⟩

end NLARootBatch.Gather
end
