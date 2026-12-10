module


public import SpectralRegularisation.Implementation.RootAssemblyBasisPhysicalOperandsWork
public import SpectralRegularisation.Implementation.RootAssemblyGatherBothBasisWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLARootAssemblyShiftWrite NLAMatrixMemoryRefinement

theorem gather_operand_indices (s g:MachineState) (t:ℕ) (ex:execute gatherBoth t {s with pc:=0}=some g):
    ∀ i,needed i ∨ i=150136 ∨ i=150137 → g.indices i=s.indices i:=by
  intro i hi
  apply execute_keeps_index gatherBoth i _ {s with pc:=0} g _ ex
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> unfold programKeepsIndex <;> decide

theorem transport_operands {n m:ℕ} (par s g:MachineState) (o:Output (n-m)) (prior:PhysicalOperands par s o)
    (indices:∀ i,needed i ∨ i=150136 ∨ i=150137 → g.indices i=s.indices i)
    (low:∀ z,z<s.indices 150136 → g.memory z=s.memory z):
    PhysicalOperands par g o:=by
  have y:=indices 150136 (Or.inr (Or.inl rfl))
  have p:=indices 150100 (Or.inl (by simp [needed]))
  have original (i:ℕ) (hi:parentPointer i):g.indices i=s.indices i:=by
    rcases hi with rfl|rfl|rfl <;> apply indices <;> simp [needed]
  refine ⟨(indices _ (Or.inl (by simp [needed]))).trans prior.dimension,
    (indices _ (Or.inl (by simp [needed]))).trans prior.childOrder,?_,?_,?_,?_⟩
  · intro i hi
    rw [original _ hi]
    exact (NLARootSeedTriangularViews.readMatrix_prefix_eq n _ _ _ _ (prior.parentRoom i hi) low).trans (prior.parentRead i hi)
  · intro i hi
    rw [original _ hi,y]
    exact prior.parentRoom i hi
  · intro b
    rw [p]
    have room:=prior.childRoom b
    rw [Nat.mul_left_comm (n-m) 2 (n-m)] at room
    exact (NLARootSeedTriangularViews.readMatrix_prefix_eq (n-m) _ _ _ _ room low).trans (prior.childRead b)
  · intro b
    rw [p,y]
    exact prior.childRoom b

end NLARootAssemblyGridOrigin
end
