module

public import SpectralRegularisation.Implementation.RootBatchGatherIdentityWork

@[expose] public section

/-! No label receives duplicate credit in the true-overlap estimate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

theorem actual_label_injective (a : MachineState) (len : (selectedRows a).length=a.indices 107700) :
    Function.Injective (fun i=>actualLabel a i len) := by
  intro i j h
  have nod : (selectedRows a).Nodup:=by
    apply List.Sublist.nodup (List.take_sublist ..)
    apply List.Sublist.nodup (List.filter_sublist ..)
    exact List.nodup_range
  have ih : i.val<(selectedRows a).length:=by rw [len];exact i.isLt
  have jh : j.val<(selectedRows a).length:=by rw [len];exact j.isLt
  have e:=congrArg Fin.val h
  change (selectedRows a).getD i.val 0=(selectedRows a).getD j.val 0 at e
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ih,List.getElem?_eq_getElem jh,Option.getD_some] at e
  exact Fin.ext (nod.eq_of_getElem_eq ih jh e)

theorem marked_image_card {n m : ℕ} (ids : Fin m→Fin n) (inj : Function.Injective ids) (good : Fin m→Prop)
    [DecidablePred good] :
    let S:=(Finset.univ.filter good).image ids
    ((S.card:ℕ):ℝ)=∑ i : Fin m,if good i then (1:ℝ) else 0 := by
  intro S
  rw [show S.card=(Finset.univ.filter good).card from Finset.card_image_of_injective _ inj]
  simp

end NLARootBatch.Gather
end
