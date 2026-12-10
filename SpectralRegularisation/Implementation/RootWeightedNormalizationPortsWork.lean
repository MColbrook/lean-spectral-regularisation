module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentPencilNormPortsWork
public import SpectralRegularisation.Implementation.RootRecurrentWeightedPhaseOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open DeterministicSpectralRegularisation NLARootRecurrentPhase NLARootLocalStagePotential
  NLAExternalUniformMatrixBackend
theorem NormalizationPorts.extend {n L : ℕ} {s a b : MachineState} (prior : NormalizationPorts n L s a)
    (dim : b.indices 0=n) (grows : a.indices 31≤b.indices 31)
    (idx : ∀ i, i∈[91010,110012,110013,110014,110015,118000,120001,120002,120003,120004,126020] → b.indices i=a.indices i)
    (memory : ∀ j,j<a.indices 31 → b.memory j=a.memory j) : NormalizationPorts n L s b := by
  refine ⟨dim,(idx _ (by decide)).trans prior.level,prior.grows.trans grows,?_,
    fun j hj=>(memory j (hj.trans_le prior.grows)).trans (prior.memory j hj),?_,?_⟩
  · intro i hi
    apply (idx i ?_).trans (prior.kept i hi)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    omega
  · rw [idx 126020 (by decide)]
    exact prior.conjugate_span.trans grows
  · intro j
    rw [idx 126020 (by decide)]
    have p:=NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ prior.conjugate_span memory
    exact (congrFun p j).trans (prior.conjugate j)

theorem weighted_normalization_ports {backend : UniformBackend} {n L t Fend Ab A j : ℕ}
    {p q : Polynomial ℂ} {r : ℝ} {w z : ℂ} {s a kernel : MachineState}
    (prior : NormalizationPorts n L s a)
    (h : WeightedKernel backend n p q r w a kernel t Fend Ab A j z) :
    NormalizationPorts n L s (NLARootFirstIndividualPhase.returned kernel) := by
  apply prior.extend (weighted_returned_values prior.dimension h).1 (weighted_returned_metadata h 31 (by decide) (by decide)).ge
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact weighted_returned_indices h i (by omega) (by omega)
  · exact fun j hj=>weighted_returned_memory h j (Or.inl hj)
end NLARootTerminalContinuation
end
