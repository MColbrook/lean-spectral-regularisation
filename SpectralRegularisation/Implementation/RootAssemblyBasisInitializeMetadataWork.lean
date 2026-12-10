module


public import SpectralRegularisation.Implementation.RootAssemblyGatheredOperandFramesWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisInputFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyShiftWrite NLAMatrixMemoryRefinement

/-- The persistent input metadata during the scratch-file calculations. -/
structure InputMetadata {n m:ℕ} (base:ℕ) (par s:MachineState) (o:Output (n-m)) (vals:Fin n→ℂ) :Prop where
  origin:PhysicalOperands par s o
  afterBases:s.indices 150137+2*(n*n)≤base
  pair:s.indices 150137=s.indices 150136+2*(n*n)
  eigenRoom:2*n≤s.indices 150136
  eigenWords:∀ i:Fin n,NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=vals i

theorem metadata_after {n m base:ℕ} (par s g:MachineState) {o:Output (n-m)} {vals:Fin n→ℂ}
    (source:InputMetadata base par s o vals)
    (indices:∀ i,60600≤ i → i<150144 ∨ 150149< i → g.indices i=s.indices i)
    (memory:∀ z,External n base z → g.memory z=s.memory z):InputMetadata base par g o vals:=by
  have known:∀ i,needed i ∨ i=150136 ∨ i=150137 → g.indices i=s.indices i:=by
    intro i hi
    rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> apply indices <;> decide
  have y:=known 150136 (Or.inr (Or.inl rfl))
  have z:=known 150137 (Or.inr (Or.inr rfl))
  have past:s.indices 150136≤base:=by have a:=source.afterBases;have b:=source.pair;omega
  have low:∀ k,k<s.indices 150136 → g.memory k=s.memory k:=fun k hk=>memory _ (Or.inl (hk.trans_le past))
  refine ⟨transport_operands par s g o source.origin known low,?_,?_,?_,?_⟩
  · rw [z];exact source.afterBases
  · rw [z,y];exact source.pair
  · rw [y];exact source.eigenRoom
  · intro i
    rw [y,←source.eigenWords i]
    have hi:=i.isLt
    have rr:=source.eigenRoom
    apply congrArg₂ Complex.mk <;> apply low <;> omega

end NLARootAssemblyGridOrigin
end
