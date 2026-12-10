module

public import SpectralRegularisation.Implementation.RootBatchGatherExecutionWork

@[expose] public section

/-! Identify the actual lists in the scan with the mathematically
marked Fin labels, preserving order, uniqueness, and strict threshold. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

theorem selected_eq {n : ℕ} (a : MachineState) (dim : a.indices 0=n) (est : Fin n→ℝ) (T : ℝ)
    (flags : ∀ i : Fin n,appliedFlag a i.val=decide (4*T<est i)) :
    selectedRows a=((markedLabels est T).take (a.indices 107700)).map Fin.val := by
  have ident : (List.finRange n).map Fin.val=List.range n:=by
    apply List.ext_getElem
    · simp
    · intro i hi hj;simp
  unfold selectedRows labels markedLabels
  rw [dim,←ident,List.filter_map,←List.map_take]
  congr 3
  funext i
  exact flags i

theorem selected_get_mem (a : MachineState) (i : Fin (a.indices 107700))
    (len : (selectedRows a).length=a.indices 107700) :
    (selectedRows a).getD i.val 0∈selectedRows a := by
  have h : i.val < (selectedRows a).length:=by rw [len];exact i.isLt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

def actualLabel (a : MachineState) (i : Fin (a.indices 107700))
    (len : (selectedRows a).length=a.indices 107700) : Fin (a.indices 0) :=
  ⟨(selectedRows a).getD i.val 0,label_lt _ _ _ _ (selected_get_mem a i len)⟩

theorem flag_from_score {n : ℕ} (a : MachineState) (est : Fin n→ℝ) (T : ℝ) (pos : 0≤T)
    (nonneg : ∀ i,0≤est i) (threshold : a.registers 114001=4*T)
    (words : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=((est i^2:ℝ):ℂ)) :
    ∀ i : Fin n,appliedFlag a i.val=decide (4*T<est i) := by
  intro i
  have w:=congrArg Complex.re (words i)
  change a.memory (a.indices 114011+2*i.val)=est i^2 at w
  unfold appliedFlag
  rw [threshold,w]
  congr 1
  exact propext (sq_lt_sq₀ (by positivity) (nonneg i))

end NLARootBatch.Gather
end
