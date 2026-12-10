module

public import SpectralRegularisation.Implementation.RootReselectInstalledWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped BigOperators

theorem physical_weight_sum {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) :
    (∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i.val:ℝ))=∑ i : Fin p.n,f.memory (f.indices 114012+i.val) :=by
  apply Finset.sum_congr rfl
  intro i _
  rw [h.output.cache.stable.weight_pointer]
  exact (h.output.cache.words i.val (by rw [h.dimension];exact i.isLt)).symm
end NLARootIndividualReference
end
